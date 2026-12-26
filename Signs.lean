import Realize
/-! Essential-coordinate characterization of every tight base.
Author dIHlHIb. AI-assisted, without human review. -/
namespace Hazard
namespace Signs
variable {n : Nat} {f : Fn n} {c : Cost} {x s : Word n}

/-- Agreement on essential coordinates suffices. Replace the other
coordinates one at a time, preserving the function value. -/
theorem agree (u v : Word n) (a : ∀ i, Dep f i → u i = v i) : f u = f v := by
  have go (l : List (Fin n)) :
      ∀ z : Word n, (∀ i, i ∉ l → z i = v i) →
      (∀ i, Dep f i → z i = v i) → f z = f v := by
    induction l with
    | nil =>
      intro z eq _
      exact congrArg f (funext fun i => eq i (by simp))
    | cons i l ih =>
      intro z eq dep
      by_cases zi : z i = v i
      · exact ih z (fun j hj => by
          by_cases ji : j = i
          · exact ji.symm ▸ zi
          · exact eq j (by simp [ji,hj])) dep
      have same : f (put z i (v i)) = f z := by
        apply Decidable.byContradiction
        exact fun ne => zi (dep i ⟨z,v i,ne⟩)
      rw [← same]
      apply ih
      · intro j hj
        by_cases ji : j = i
        · simp [put,ji]
        · simpa [put,ji] using eq j (by simp [ji,hj])
      · intro j hj
        by_cases ji : j = i
        · simp [put,ji]
        · simpa [put,ji] using dep j hj
  obtain ⟨l,full⟩ := all_inputs n
  exact go l u (fun i h => (h (full i)).elim) a

/-- A sensitive edge fixes the input polarity of a monotone recoding. -/
theorem edge {a : Bool} (h : Mono (Recode s a f)) {u : Word n} {i : Fin n} {b : Bool}
    (e : f (put u i b) ≠ f u) : flip (s i) (u i) = flip a (f u) := by
  let v := put u i b
  have off (j) (ne : j ≠ i) : shift s v j = shift s u j := by simp [shift,v,put,ne]
  have diff : b ≠ u i := by
    intro eq
    apply e
    apply congrArg f
    funext j
    by_cases ji : j = i <;> simp [put,ji,eq]
  have val (w : Word n) : Recode s a f (shift s w) = flip a (f w) := by
    unfold Recode; rw [cancel]
  have ne : flip a (f v) ≠ flip a (f u) :=
    (show ∀ r p q, p ≠ q → flip r p ≠ flip r q by decide) _ _ _ e
  cases hi : flip (s i) (u i)
  · have le : Below (shift s u) (shift s v) := by
      intro j hj
      by_cases ji : j = i
      · subst j
        exact (Bool.false_ne_true (hi.symm.trans hj)).elim
      · rwa [off _ ji]
    have inc := h _ _ le
    rw [val,val] at inc
    cases g : flip a (f u)
    · rfl
    · exact (ne ((inc g).trans g.symm)).elim
  · have vi : flip (s i) (v i) = false := by
      have vi : v i = b := by simp [v,put]
      rw [vi]
      exact (show ∀ a r t, t ≠ r → flip a r = true → flip a t = false by decide)
        _ _ _ diff hi
    have le : Below (shift s v) (shift s u) := by
      intro j hj
      by_cases ji : j = i
      · subst j
        exact (Bool.false_ne_true (vi.symm.trans hj)).elim
      · rwa [off _ ji] at hj
    have inc := h _ _ le
    rw [val,val] at inc
    cases g : flip a (f u)
    · have ev : flip a (f v) = true := by
        rw [g] at ne
        cases hv : flip a (f v) <;> simp_all only [Bool.false_eq_true, not_true_eq_false]
      exact (Bool.false_ne_true (g.symm.trans (inc ev))).elim
    · rfl

/-- A tight identity with any phase also equals the ordinary anchored
recoding. The reverse inequality follows by swapping the two masks. -/
theorem normal_of_eq {p : Word n}
    (h : deriv f x = Recode p (f x) f) : deriv f x = Normal f x := by
  have lower (m : Word n) : Normal f x m = true → deriv f x m = true := by
    intro g
    refine (deriv_iff ..).mpr ⟨shift x m,?_,(flip_true ..).mp g⟩
    intro i hi
    simp [shift,hi,flip]
  funext m
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,lower m⟩
  rw [h]
  intro g
  let r := shift x (shift p m)
  have t : Normal f x r = true := by
    unfold Normal Recode r
    rw [cancel]
    exact g
  have e : shift p r = shift x m := by
    funext i
    exact (show ∀ a b v, flip a (flip b (flip a v)) = flip b v by decide) _ _ _
  have u := lower r t
  rw [h] at u
  unfold Recode at u
  rw [e] at u
  exact u

def Orientation (f : Fn n) (s : Word n) := Mono (fun y => f (shift s y))
def Pattern (f : Fn n) (s x : Word n) (t : Bool) :=
  ∀ i, Dep f i → x i = flip (s i) t

theorem orient_code (o : Orientation f s) : Mono (Recode s false f) := by
  have e : Recode s false f = fun y => f (shift s y) := by
    funext y
    unfold Recode
    cases f (shift s y) <;> rfl
  rw [e]
  exact o

theorem essential (v : Varies f) (o : Orientation f s) (h : Tight c f x) :
    Pattern f s x (f x) := by
  have mono := (anchored f x).mp (normal_of_eq ((fixed_base c v x).mp h))
  intro i hi
  obtain ⟨y,b,e⟩ := hi
  have a := edge (orient_code o) e
  have d := edge (s:=x) (a:=f x) mono e
  exact (show ∀ r t u v w, flip r u = flip false v → flip w u = flip t v →
      w = flip r t by decide) _ _ _ _ _ a d

theorem from_pattern (v : Varies f) (o : Orientation f s) {t : Bool}
    (pat : Pattern f s x t) : f x = t ∧ deriv f x = Normal f x := by
  have eq : Recode x t f = Recode (constW t) t (fun y => f (shift s y)) := by
    funext m
    apply congrArg (flip t)
    apply agree
    intro i hi
    simp only [shift,pat i hi,constW]
    exact (show ∀ a b c, flip (flip a b) c = flip a (flip b c) by decide) _ _ _
  have mono : Mono (Recode x t f) := by rw [eq]; exact dual_mono t o
  have fx : f x = t := by
    apply Decidable.byContradiction
    intro ne
    obtain ⟨u,w,uw⟩ := v
    have val (y : Word n) : f y ≠ t := by
      apply (flip_true ..).mp
      have h := mono (constW false) (shift x y) (by intro i; simp [constW])
      have init : shift x (constW false) = x := by funext i; simp [shift,constW,flip]
      unfold Recode at h
      rw [init,cancel] at h
      exact h ((flip_true ..).mpr ne)
    exact uw ((show ∀ a b d : Bool, a ≠ d → b ≠ d → a = b by decide) _ _ _ (val u) (val w))
  exact ⟨fx,(anchored f x).mpr (by unfold Normal; rw [fx]; exact mono)⟩

theorem zero_orientation (h : Mono f) : Orientation f (constW false) := by
  have eq (y : Word n) : shift (constW false) y = y := by
    funext i
    simp [shift,constW,flip]
  unfold Orientation
  simp only [eq]
  exact h

/-- Free and paid inversion in one statement. In the paid case use
the all-zero orientation, which is equivalent to monotonicity. -/
theorem bases (c : Cost) (v : Varies f) (o : Orientation f s)
    (paid : c.unary ≠ 0 → s = constW false) (x : Word n) :
    Tight c f x ↔ ∃ t, Pattern f s x t := by
  refine ⟨fun h => ⟨_,essential v o h⟩,?_⟩
  rintro ⟨t,pat⟩
  obtain ⟨fx,e⟩ := from_pattern v o pat
  rw [fixed_base c v x,e]
  funext m
  apply congrArg (flip (f x))
  apply agree
  intro i hi
  by_cases z : c.unary = 0
  · simp [phase,z]
  · have := pat i hi
    rw [paid z] at this
    simp [shift,phase,z,constW,fx,this,flip]

#print axioms bases
end Signs
end Hazard
