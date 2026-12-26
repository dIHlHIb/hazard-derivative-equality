import Realize

/-! From budgets to equality of attained minima. Author dIHlHIb.
AI-assisted, without human review. -/
namespace Hazard

def LeastCost (P : Nat → Prop) (k : Nat) := P k ∧ ∀ j, P j → k ≤ j

private theorem threshold {P : Nat → Prop} (ok : ∃ k, P k)
    (up : ∀ i j, i ≤ j → P i → P j) :
    ∃ k, LeastCost P k ∧ ∀ j, P j ↔ k ≤ j := by
  obtain ⟨i,h⟩ := ok
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases less : ∃ j, j < i ∧ P j
    · obtain ⟨j,lt,g⟩ := less
      exact ih j lt g
    have lb : ∀ j, P j → i ≤ j := fun j g => Nat.le_of_not_gt fun lt => less ⟨j,lt,g⟩
    exact ⟨i,⟨h,lb⟩,fun j => ⟨lb j,fun le => up i j le h⟩⟩

private theorem same_cost {P Q : Nat → Prop}
    (ok : ∃ k, P k) (low : ∀ k, P k → Q k)
    (pu : ∀ i j, i ≤ j → P i → P j) (qu : ∀ i j, i ≤ j → Q i → Q j) :
    ∃ a b, LeastCost P a ∧ LeastCost Q b ∧ b ≤ a ∧ (a = b ↔ ∀ k, P k ↔ Q k) := by
  obtain ⟨a,hp,h⟩ := threshold ok pu
  obtain ⟨b,hq,g⟩ := threshold ⟨a,low a hp.1⟩ qu
  have le := hq.2 _ (low a hp.1)
  refine ⟨a,b,hp,hq,le,?_,?_⟩
  · intro e k
    rw [h,g,e]
  · intro eq
    exact Nat.le_antisymm (hp.2 _ ((eq b).mpr hq.1)) le

variable {n : Nat}

/-- Theorem 1 with explicit least costs. -/
theorem fixed_minima (c : Cost) {f : Fn n} (v : Varies f) (x : Word n) :
    ∃ a b, LeastCost (H c f) a ∧ LeastCost (M c (deriv f x)) b ∧ b ≤ a ∧
      (a = b ↔ deriv f x = Recode (phase c x (f x)) (f x) f) := by
  rw [← fixed_base c v x]
  apply same_cost (realize c v) (fun _ h => lower x h)
  · rintro i j le ⟨k,S,h,rest⟩
    exact ⟨k,S,Nat.le_trans h le,rest⟩
  · rintro i j le ⟨k,S,h,rest⟩
    exact ⟨k,S,Nat.le_trans h le,rest⟩

/-- Theorem 3 with explicit least shared costs. -/
theorem bank_minima (c : Cost) (fs : List (Fn n)) (v : ∀ f ∈ fs, Varies f)
    (x : Word n) (free : c.unary = 0) :
    ∃ a b, LeastCost (sharedH c fs) a ∧ LeastCost (sharedM c fs x) b ∧ b ≤ a ∧
      (a = b ↔ ∀ f ∈ fs, Mono (Normal f x)) := by
  rw [← bank_base c fs v x free]
  apply same_cost (realize_bank c fs v) (fun _ h => joint_lower x h)
  · rintro i j le ⟨k,S,h,rest⟩
    exact ⟨k,S,Nat.le_trans h le,rest⟩
  · rintro i j le ⟨k,S,h,rest⟩
    exact ⟨k,S,Nat.le_trans h le,rest⟩

#print axioms fixed_minima
#print axioms bank_minima
end Hazard
