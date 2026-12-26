import Signs

/-! Counting all tight bases and solving the shared polarity equations.
Author dIHlHIb. AI-assisted, without human review. -/
namespace Hazard
open Signs
variable {n : Nat} {f : Fn n} {c : Cost}

private theorem fin_range (n : Nat) :
    (List.finRange n).Nodup ∧ ∀ i, i ∈ List.finRange n := by
  induction n with
  | zero => exact ⟨.nil,fun i => i.elim0⟩
  | succ n ih =>
    rw [List.finRange_succ]
    constructor
    · apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨j,_,eq⟩ := List.mem_map.mp h
        exact j.succ_ne_zero eq
      · exact List.pairwise_map.mpr (ih.1.imp (fun ne eq => ne (Fin.succ_inj.mp eq)))
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,ih.2 i,rfl⟩)

/-- A subcube whose free positions are exactly l. -/
private def Cube (l : List (Fin n)) (s x : Word n) := ∀ i, i ∉ l → x i = s i

private theorem cube_count (l : List (Fin n)) (nd : l.Nodup) (s : Word n) :
    ∃ W : List (Word n), W.Nodup ∧ W.length = 2^l.length ∧
      ∀ x, x ∈ W ↔ Cube l s x := by
  induction l generalizing s with
  | nil =>
    refine ⟨[s],by simp,rfl,fun x => ?_⟩
    rw [List.mem_singleton]
    exact ⟨fun e i _ => congrFun e i,fun g => funext fun i => g i (by simp)⟩
  | cons i l ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨A,na,la,ma⟩ := ih rest (put s i false)
    obtain ⟨B,nb,lb,mb⟩ := ih rest (put s i true)
    have split (x : Word n) (b : Bool) :
        Cube l (put s i b) x ↔ Cube (i::l) s x ∧ x i = b := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_,by simpa [put] using h i out⟩
        simp only [List.mem_cons,not_or] at hj
        simpa [put,hj.1] using h j hj.2
      · rintro ⟨h,e⟩ j hj
        by_cases ji : j = i
        · simp [ji,put,e]
        · simpa [put,ji] using h j (by simp [ji,hj])
    refine ⟨A++B,List.pairwise_append.mpr ⟨na,nb,?_⟩,?_,?_⟩
    · intro x hx y hy eq
      subst y
      have a := ((split x false).mp ((ma x).mp hx)).2
      have b := ((split x true).mp ((mb x).mp hy)).2
      exact Bool.false_ne_true (a.symm.trans b)
    · rw [List.length_append,la,lb,List.length_cons,Nat.pow_succ,Nat.mul_two]
    · intro x
      rw [List.mem_append,ma,mb,split,split]
      cases x i <;> simp

open Classical in
noncomputable def essentialCount (f : Fn n) :=
  ((List.finRange n).filter fun i => decide (Dep f i)).length

private theorem pattern_count (f : Fn n) (s : Word n) (t : Bool) :
    ∃ W : List (Word n), W.Nodup ∧ W.length = 2^(n-essentialCount f) ∧
      ∀ x, x ∈ W ↔ Pattern f s x t := by
  classical
  let inactive := fun i => decide (¬Dep f i)
  let active := fun i => decide (Dep f i)
  have sum (l : List (Fin n)) :
      (l.filter inactive).length + (l.filter active).length = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases d : Dep f i
      · simp only [List.filter_cons,show inactive i = false by simp [inactive,d],
          show active i = true by simp [active,d],Bool.false_eq_true,if_false,if_true,List.length_cons]
        omega
      · simp only [List.filter_cons,show inactive i = true by simp [inactive,d],
          show active i = false by simp [active,d],Bool.false_eq_true,if_false,if_true,List.length_cons]
        omega
  let l := (List.finRange n).filter inactive
  have nd : l.Nodup := (fin_range n).1.sublist List.filter_sublist
  have len : l.length = n - essentialCount f := by
    have h := sum (List.finRange n)
    rw [List.length_finRange] at h
    change l.length + essentialCount f = n at h
    omega
  obtain ⟨W,ok,eq,mem⟩ := cube_count l nd (fun i => flip (s i) t)
  rw [len] at eq
  refine ⟨W,ok,eq,fun x => ?_⟩
  rw [mem]
  simp [Cube,l,inactive,(fin_range n).2,Pattern]

/-- Corollary 2. A duplicate-free enumeration counts distinct full bases,
including every choice on the inessential coordinates. -/
theorem tight_count (c : Cost) (v : Varies f)
    (ok : if c.unary = 0 then Unate f else Mono f) :
    ∃ W : List (Word n), W.Nodup ∧ W.length = 2^(n-essentialCount f+1) ∧
      ∀ x, x ∈ W ↔ Tight c f x := by
  have ex : ∃ s, Orientation f s ∧ (c.unary ≠ 0 → s = constW false) := by
    split at ok
    · next h =>
      obtain ⟨s,o⟩ := ok
      exact ⟨s,o,fun ne => (ne h).elim⟩
    · exact ⟨_,zero_orientation ok,fun _ => rfl⟩
  obtain ⟨s,o,paid⟩ := ex
  obtain ⟨A,na,la,ma⟩ := pattern_count f s false
  obtain ⟨B,nb,lb,mb⟩ := pattern_count f s true
  refine ⟨A++B,List.pairwise_append.mpr ⟨na,nb,?_⟩,?_,?_⟩
  · intro x hx y hy eq
    subst y
    have a := (from_pattern v o ((ma x).mp hx)).1
    have b := (from_pattern v o ((mb x).mp hy)).1
    exact Bool.false_ne_true (a.symm.trans b)
  · rw [List.length_append,la,lb,Nat.pow_succ,Nat.mul_two]
  · intro x
    rw [List.mem_append,ma,mb,bases c v o paid]
    constructor
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨t,h⟩
      cases t
      · exact .inl h
      · exact .inr h

/-- When an orientation is given for each output, common tightness
is equivalent to the input-output parity equations. -/
theorem bank_equations (c : Cost) (free : c.unary = 0)
    (fs : List (Fn n)) (v : ∀ f ∈ fs, Varies f)
    (sign : Fn n → Word n) (o : ∀ f ∈ fs, Orientation f (sign f)) (x : Word n) :
    common c fs x ↔ ∃ t : Fn n → Bool, ∀ f ∈ fs, ∀ i, Dep f i →
        flip (x i) (t f) = sign f i := by
  rw [bank_base c fs v x free]
  constructor
  · intro g
    refine ⟨fun f => f x,fun f hf i di => ?_⟩
    obtain ⟨_,net⟩ := realize c (v f hf)
    have pat := essential (v f hf) (o f hf) ((free_iff x net free).mpr (g f hf))
    rw [pat i di]
    exact (show ∀ a b, flip (flip a b) b = a by decide) _ _
  · rintro ⟨t,eq⟩ f hf
    have pat : Pattern f (sign f) x (t f) := by
      intro i di
      rw [← eq f hf i di]
      exact (show ∀ a b, a = flip (flip a b) b by decide) _ _
    exact (anchored f x).mp (from_pattern (v f hf) (o f hf) pat).2

#print axioms tight_count
#print axioms bank_equations
end Hazard
