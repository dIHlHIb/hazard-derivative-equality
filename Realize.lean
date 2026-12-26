import Equality
/-! Hazard-free realizability from all nonempty implicants.
Author dIHlHIb. AI-assisted, without human review. -/
namespace Hazard
namespace Cover
variable {n : Nat}

/-- Syntactic closure under the available gates, with no constants. -/
inductive Formula : Wire n → Prop
  | src (i) : Formula (source i)
  | neg {s} : Formula s → Formula (inv s)
  | bin {s t} (a) : Formula s → Formula t → Formula (join a s t)

theorem extend {s : Wire n} (h : Formula s) {c : Cost} {k : Nat}
    {S : Wire n → Prop} (net : Net c k S) (src : ∀ i, S (source i)) :
    ∃ j T, Net c j T ∧ (∀ u, S u → T u) ∧ T s := by
  induction h generalizing k S with
  | src i => exact ⟨_,_,net,fun _ h => h,src i⟩
  | neg _ ih =>
    obtain ⟨j,T,t,sub,a⟩ := ih net src
    exact ⟨_,_,.neg t a,fun u hu => .inr (sub u hu),.inl rfl⟩
  | bin a _ _ ih ig =>
    obtain ⟨j,T,t,sub,b⟩ := ih net src
    obtain ⟨l,U,u,inc,d⟩ := ig t (fun i => sub _ (src i))
    exact ⟨_,_,.bin a u (inc _ b) d,fun x hx => .inr (inc _ (sub x hx)),.inl rfl⟩

def Represents (P : Word n → Word n → Bool → Prop) :=
  ∃ s : Wire n, Formula s ∧ ∀ x m h, endpoint (s.v x) (s.d x m) h = true ↔ P x m h

variable {P Q : Word n → Word n → Bool → Prop}

theorem changePred (a : Represents P) (e : ∀ x m h, P x m h ↔ Q x m h) :
    Represents Q := by
  obtain ⟨s,f,r⟩ := a
  exact ⟨s,f,fun x m h => (r x m h).trans (e x m h)⟩

theorem negate (a : Represents P) : Represents (fun x m h => ¬ P x m (!h)) := by
  obtain ⟨s,f,r⟩ := a
  refine ⟨inv s,.neg f,fun x m h => ?_⟩
  change endpoint (!(s.v x)) (s.d x m) h = true ↔ _
  dsimp only
  rw [kleene_inv,← r]
  cases endpoint (s.v x) (s.d x m) (!h) <;> decide

theorem disjoin (a : Represents P) (b : Represents Q) :
    Represents (fun x m h => P x m h ∨ Q x m h) := by
  obtain ⟨s,f,r⟩ := a
  obtain ⟨t,g,u⟩ := b
  refine ⟨join true s t,.bin true f g,fun x m h => ?_⟩
  change endpoint (gate true (s.v x) (t.v x))
    (delta true (s.v x) (t.v x) (s.d x m) (t.d x m)) h = true ↔ _
  dsimp only
  rw [kleene,← r,← u]
  simp [gate]

variable {α : Type}

private theorem fold_or (l : List α) (p : α → Word n → Word n → Bool → Prop)
    (ne : l ≠ []) (ok : ∀ i ∈ l, Represents (p i)) :
    Represents (fun x m h => ∃ i ∈ l, p i x m h) := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    have a := ok i (by simp)
    by_cases e : l = []
    · subst l
      exact changePred a (by simp)
    · have b := ih e (fun j hj => ok _ (List.mem_cons_of_mem _ hj))
      exact changePred (disjoin a b) (by simp)

theorem any_of (l : List α) (full : ∀ i, i ∈ l) (C : α → Prop)
    (p : α → Word n → Word n → Bool → Prop)
    (ne : ∃ i, C i) (ok : ∀ i, C i → Represents (p i)) :
    Represents (fun x m h => ∃ i, C i ∧ p i x m h) := by
  classical
  let L := l.filter (fun i => decide (C i))
  have mem (i) : i ∈ L ↔ C i := by simp [L,full i]
  obtain ⟨i,hi⟩ := ne
  have nz : L ≠ [] := by intro e; have := (mem i).mpr hi; simp [e] at this
  exact changePred (fold_or L p nz (fun j hj => ok j ((mem j).mp hj))) (by simp [mem])

theorem all_of (l : List α) (full : ∀ i, i ∈ l) (C : α → Prop)
    (p : α → Word n → Word n → Bool → Prop)
    (ne : ∃ i, C i) (ok : ∀ i, C i → Represents (p i)) :
    Represents (fun x m h => ∀ i, C i → p i x m h) := by
  have b := any_of l full C (fun i x m h => ¬ p i x m (!h)) ne
    (fun i hi => negate (ok _ hi))
  exact changePred (negate b) (by simp)

def agrees (v : Word n) (i : Fin n) (x m : Word n) (h : Bool) :=
  if m i then h = true else x i = v i

theorem literal_rep (v : Word n) (i : Fin n) : Represents (agrees v i) := by
  cases e : v i
  · refine ⟨inv (source i),.neg (.src i),fun x m h => ?_⟩
    change endpoint (!(x i)) (m i) h = true ↔ _
    unfold agrees
    rw [e]
    cases m i <;> cases x i <;> cases h <;> decide
  · refine ⟨source i,.src i,fun x m h => ?_⟩
    change endpoint (x i) (m i) h = true ↔ _
    unfold agrees
    rw [e]
    cases m i <;> cases x i <;> cases h <;> decide

def Forces (f : Fn n) (t : Word n × Word n) :=
  ∀ y, Fits t.1 t.2 y → f y = true

def compatible (t : Word n × Word n) (x m : Word n) (h : Bool) :=
  ∀ i, t.2 i = false → agrees t.1 i x m h

theorem both_values {f : Fn n} (v : Varies f) :
    (∃ x, f x = true) ∧ ∃ y, f y = false := by
  obtain ⟨x,y,e⟩ := v
  cases a : f x <;> cases b : f y
  · exact (e (a.trans b.symm)).elim
  · exact ⟨⟨_,b⟩,_,a⟩
  · exact ⟨⟨_,a⟩,_,b⟩
  · exact (e (a.trans b.symm)).elim

theorem term_rep {f : Fn n} (v : Varies f) (t : Word n × Word n)
    (ht : Forces f t) : Represents (compatible t) := by
  obtain ⟨l,full⟩ := all_inputs n
  apply all_of l full (fun i => t.2 i = false) (agrees t.1) _ (fun i _ => literal_rep _ i)
  obtain ⟨y,hy⟩ := (both_values v).2
  apply Classical.byContradiction
  intro empty
  have := ht y (fun i hi => (empty ⟨i,hi⟩).elim)
  rw [hy] at this
  contradiction

private theorem words : ∀ n, ∃ l : List (Word n), ∀ x, x ∈ l
  | 0 => ⟨[fun i => i.elim0],fun x => List.mem_singleton.mpr
      (funext fun i => i.elim0)⟩
  | n+1 => by
    obtain ⟨l,h⟩ := words n
    let cons := fun b (x : Word n) (i : Fin (n+1)) => Fin.cases (motive:=fun _ => Bool) b x i
    refine ⟨[false,true].flatMap (fun b => l.map (cons b)),fun x => ?_⟩
    refine List.mem_flatMap.mpr ⟨x 0,by cases x 0 <;> simp,List.mem_map.mpr
      ⟨fun i => x i.succ,h _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem point {f : Fn n} {x : Word n} (hx : f x = true) :
    Forces f (x,constW false) := by
  intro y hy
  have eq : y = x := funext fun i => hy i rfl
  rwa [eq]

def covered (f : Fn n) (x m : Word n) (h : Bool) :=
  ∃ t, Forces f t ∧ compatible t x m h

theorem cover_rep {f : Fn n} (v : Varies f) : Represents (covered f) := by
  obtain ⟨l,h⟩ := words n
  obtain ⟨x,hx⟩ := (both_values v).1
  apply any_of (l.flatMap fun a => l.map (fun b => (a,b))) _ (Forces f)
    compatible ⟨_,point hx⟩ (term_rep v)
  exact fun ⟨a,b⟩ => List.mem_flatMap.mpr ⟨a,h _,List.mem_map.mpr ⟨b,h _,rfl⟩⟩


theorem low (f : Fn n) (x m : Word n) :
    covered f x m false ↔ ∀ y, Fits x m y → f y = true := by
  constructor
  · rintro ⟨t,good,comp⟩ y hy
    apply good
    intro i hi
    have e := comp i hi
    unfold agrees at e
    cases b : m i
    · rw [hy i b]
      simpa [b] using e
    · simp [b] at e
  · intro h
    refine ⟨(x,m),h,?_⟩
    intro i hi
    change m i = false at hi
    simp [agrees,hi]

theorem high (f : Fn n) (x m : Word n) :
    covered f x m true ↔ ∃ y, Fits x m y ∧ f y = true := by
  constructor
  · rintro ⟨t,good,comp⟩
    let y : Word n := fun i => if t.2 i then x i else t.1 i
    refine ⟨y,?_,good y (by intro i hi; simp [y,hi])⟩
    intro i hi
    cases b : t.2 i
    · have e := comp i b
      simp [agrees,hi] at e
      simp [y,b,e]
    · simp [y,b]
  · rintro ⟨y,hy,fy⟩
    refine ⟨_,point fy,?_⟩
    intro i _
    cases b : m i
    · simp [agrees,b,hy i b]
    · simp [agrees,b]

theorem exact_cover (f : Fn n) (x m : Word n) (b : Bool) :
    covered f x m b ↔ endpoint (f x) (deriv f x m) b = true := by
  have self : Fits x m x := fun _ _ => rfl
  cases d : deriv f x m with
  | false =>
    have same (y) (hy : Fits x m y) : f y = f x := by
      apply Decidable.byContradiction
      intro ne
      have := (deriv_iff ..).mpr ⟨y,hy,ne⟩
      rw [d] at this
      contradiction
    cases b
    · rw [low]
      exact ⟨fun h => h x self,fun h y hy => (same y hy).trans h⟩
    · rw [high]
      exact ⟨fun ⟨y,hy,h⟩ => (same y hy).symm.trans h,fun h => ⟨x,self,h⟩⟩
  | true =>
    obtain ⟨y,hy,ne⟩ := (deriv_iff ..).mp d
    cases b
    · rw [low]
      exact ⟨fun h => (ne ((h y hy).trans (h x self).symm)).elim,fun h => by contradiction⟩
    · rw [high]
      refine ⟨fun _ => rfl,fun _ => ?_⟩
      cases e : f x
      · exact ⟨y,hy,by cases v : f y; exact (ne (v.trans e.symm)).elim; rfl⟩
      · exact ⟨x,self,e⟩

private theorem endpoints : ∀ a b c d : Bool,
    (∀ h, endpoint a b h = endpoint c d h) → b = d := by decide

theorem realize_formula {f : Fn n} (v : Varies f) :
    ∃ s, Formula s ∧ s.v = f ∧ s.d = deriv f := by
  obtain ⟨s,hs,r⟩ := cover_rep v
  have eq (x m : Word n) (h : Bool) :
      endpoint (s.v x) (s.d x m) h = endpoint (f x) (deriv f x m) h :=
    Bool.eq_iff_iff.mpr ((r x m h).trans (exact_cover f x m h))
  have ed : s.d = deriv f := funext fun x => funext fun m => endpoints _ _ _ _ (eq x m)
  refine ⟨s,hs,?_,ed⟩
  funext x
  have stable : deriv f x (constW false) = false := by
    cases b : deriv f x (constW false)
    · rfl
    obtain ⟨y,hy,ne⟩ := (deriv_iff ..).mp b
    exact (ne (congrArg f (show y = x from funext fun i => hy i rfl))).elim
  have := eq x (constW false) false
  rw [ed,stable] at this
  exact this

end Cover

variable {n : Nat}

/-- One shared network for the entire list, even with positive inversion
cost. Every extension preserves all previously built outputs. -/
theorem realize_bank (c : Cost) (fs : List (Fn n)) (v : ∀ f ∈ fs, Varies f) :
    ∃ k, sharedH c fs k := by
  suffices ∃ k S, Net c k S ∧ (∀ i, S (source i)) ∧
      ∀ f ∈ fs, ∃ s, S s ∧ s.v = f ∧ s.d = deriv f by
    obtain ⟨k,S,net,_,out⟩ := this
    exact ⟨k,k,S,Nat.le_refl _,net,out⟩
  induction fs with
  | nil =>
    obtain ⟨l,hl⟩ := all_inputs n
    exact ⟨_,_,.start l,fun i => ⟨i,hl i,rfl⟩,by simp⟩
  | cons f fs ih =>
    obtain ⟨k,S,net,src,avail⟩ := ih (fun g hg => v _ (List.mem_cons_of_mem _ hg))
    obtain ⟨s,form,sv,sd⟩ := Cover.realize_formula (v f (by simp))
    obtain ⟨j,T,t,sub,ok⟩ := Cover.extend form net src
    refine ⟨j,T,t,fun i => sub _ (src i),?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|h
    · exact ⟨s,ok,sv,sd⟩
    obtain ⟨u,hu,uv,ud⟩ := avail g h
    exact ⟨u,sub _ hu,uv,ud⟩

theorem realize (c : Cost) {f : Fn n} (v : Varies f) : ∃ k, H c f k := by
  obtain ⟨k,j,S,le,net,ok⟩ := realize_bank c [f] (by simpa)
  exact ⟨k,j,S,le,net,ok f (by simp)⟩

theorem fixed_base (c : Cost) {f : Fn n} (v : Varies f) (x : Word n) :
    Tight c f x ↔ deriv f x = Recode (phase c x (f x)) (f x) f := by
  obtain ⟨_,h⟩ := realize c v
  exact tight_iff x h

theorem some_base (c : Cost) {f : Fn n} (v : Varies f) :
    (∃ x, Tight c f x) ↔ if c.unary = 0 then Unate f else Mono f := by
  obtain ⟨_,h⟩ := realize c v
  split
  · next z => exact free_answer v h z
  · next z => exact paid_answer v h z

theorem bank_base (c : Cost) (fs : List (Fn n)) (v : ∀ f ∈ fs, Varies f)
    (x : Word n) (free : c.unary = 0) :
    common c fs x ↔ ∀ f ∈ fs, Mono (Normal f x) := by
  obtain ⟨_,h⟩ := realize_bank c fs v
  exact joint_free x h free

#print axioms Cover.realize_formula
#print axioms realize_bank
#print axioms realize
#print axioms fixed_base
#print axioms some_base
#print axioms bank_base
end Hazard
