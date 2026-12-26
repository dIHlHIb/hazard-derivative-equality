import Std

/- A straight-line model of derivative equality. All functions are total.
   A wire carries the stable value and the Kleene uncertainty bit. -/
namespace Hazard

abbrev Word (n : Nat) := Fin n → Bool
abbrev Fn (n : Nat) := Word n → Bool

variable {n : Nat}
def flip (a b : Bool) : Bool := a ^^ b
def shift (x y : Word n) : Word n := fun i => flip (x i) (y i)
def constW (t : Bool) : Word n := fun _ => t
def gate (a x y : Bool) := if a then x || y else x && y
def pair (a : Bool) (f g : Fn n) : Fn n := fun z => gate a (f z) (g z)
def proj (i : Fin n) : Fn n := fun z => z i
def Below (x y : Word n) := ∀ i, x i = true → y i = true
def Mono (f : Fn n) := ∀ x y, Below x y → f x = true → f y = true
def Recode (p : Word n) (t : Bool) (f : Fn n) : Fn n :=
  fun y => flip t (f (shift p y))
def Normal (f : Fn n) (x : Word n) := Recode x (f x) f
def Fits (x m y : Word n) := ∀ i, m i = false → y i = x i

open Classical in
noncomputable def deriv (f : Fn n) (x m : Word n) : Bool :=
  decide (∃ y, Fits x m y ∧ f y ≠ f x)

theorem deriv_iff (f : Fn n) (x m : Word n) :
    deriv f x m = true ↔ ∃ y, Fits x m y ∧ f y ≠ f x := by
  classical
  simp [deriv]

theorem deriv_mono (f : Fn n) (x : Word n) : Mono (deriv f x) := by
  intro m l h e
  obtain ⟨y, hy, ne⟩ := (deriv_iff ..).mp e
  refine (deriv_iff ..).mpr ⟨y, ?_, ne⟩
  intro i hi
  apply hy
  cases he : m i
  · rfl
  · rw [h i he] at hi
    contradiction

theorem cancel (p y : Word n) : shift p (shift p y) = y := by
  funext i
  change flip (p i) (flip (p i) (y i)) = _
  cases p i <;> cases y i <;> rfl

theorem cancelR (p : Word n) (t : Bool) (f : Fn n) :
    Recode p t (Recode p t f) = f := by
  funext y
  simp only [Recode, cancel]
  cases t <;> cases f y <;> rfl

theorem flip_true : ∀ a b, flip a b = true ↔ b ≠ a := by decide

theorem anchored (f : Fn n) (x : Word n) :
    deriv f x = Normal f x ↔ Mono (Normal f x) := by
  constructor
  · intro e
    rw [← e]
    exact deriv_mono f x
  intro h
  funext m
  apply Bool.eq_iff_iff.mpr
  rw [deriv_iff]
  constructor
  · rintro ⟨y, fits, hne⟩
    apply h (shift x y) m
    · intro i hi
      cases he : m i with
      | true => rfl
      | false =>
        have hz := fits i he
        change flip (x i) (y i) = true at hi
        exact ((flip_true ..).mp hi hz).elim
    · unfold Normal Recode
      rw [cancel, flip_true]
      exact hne
  · intro ht
    refine ⟨shift x m, ?_, (flip_true ..).mp ht⟩
    intro i hi
    change flip (x i) (m i) = _
    rw [hi]
    cases x i <;> rfl

-- At unequal base values only the controlling input can be unstable
-- in a way that affects the output.
def delta (a x y i j : Bool) :=
  if x = y then gate (flip a x) i j else if x = a then i else j

structure Wire (n : Nat) where
  v : Fn n
  d : Word n → Fn n

def source (i : Fin n) : Wire n := ⟨proj i, fun _ => proj i⟩
def inv (s : Wire n) : Wire n := ⟨fun y => !(s.v y), s.d⟩
def join (a : Bool) (s t : Wire n) : Wire n :=
  ⟨pair a s.v t.v, fun x m => delta a (s.v x) (t.v x) (s.d x m) (t.d x m)⟩

-- Check the recurrence directly against both endpoints of the Kleene interval.
def endpoint (v d high : Bool) := if d then high else v
theorem kleene : ∀ a x y i j h,
    endpoint (gate a x y) (delta a x y i j) h =
      gate a (endpoint x i h) (endpoint y j h) := by decide
theorem kleene_inv : ∀ x i h, endpoint (!x) i h = !(endpoint x i (!h)) := by decide

structure Cost where
  input : Nat
  binary : Nat
  unary : Nat
  pos : 0 < binary

def add {α : Type} (S : α → Prop) (a : α) : α → Prop := fun b => b = a ∨ S b

-- Prefixes are charged even for dead or duplicate instructions.
inductive Net (c : Cost) : Nat → (Wire n → Prop) → Prop where
  | start (l : List (Fin n)) :
    Net c (l.length * c.input) (fun s => ∃ i ∈ l, s = source i)
  | neg {k S s} : Net c k S → S s → Net c (k + c.unary) (add S (inv s))
  | bin {k S s t} (a : Bool) : Net c k S → S s → S t →
    Net c (k + c.binary) (add S (join a s t))

inductive Pos (c : Cost) : Nat → (Fn n → Prop) → Prop where
  | start (l : List (Fin n)) :
    Pos c (l.length * c.input) (fun f => ∃ i ∈ l, f = proj i)
  | bin {k S f g} (a : Bool) : Pos c k S → S f → S g →
    Pos c (k + c.binary) (add S (pair a f g))

def H (c : Cost) (f : Fn n) (k : Nat) :=
  ∃ j S, j ≤ k ∧ Net c j S ∧ ∃ s, S s ∧ s.v = f ∧ s.d = deriv f
def M (c : Cost) (f : Fn n) (k : Nat) :=
  ∃ j S, j ≤ k ∧ Pos c j S ∧ S f
def Tight (c : Cost) (f : Fn n) (x : Word n) :=
  ∀ k, H c f k ↔ M c (deriv f x) k

variable {c : Cost} {k : Nat}
def phase (c : Cost) (x : Word n) (t : Bool) :=
  if c.unary = 0 then x else constW t

def Aligned (c : Cost) (x : Word n) (s : Wire n) :=
  s.d x = Recode (phase c x (s.v x)) (s.v x) s.v

theorem flip_gate : ∀ a b u v, flip b (gate a u v) =
    gate (flip a b) (flip b u) (flip b v) := by decide
theorem idem : ∀ a b, gate a b b = b := by decide
theorem align_source (i : Fin n) (x : Word n) :
    Aligned c x (source i) := by
  funext m
  change m i = flip (x i) (flip (phase c x (x i) i) (m i))
  have h : phase c x (x i) i = x i := by unfold phase; split <;> rfl
  rw [h]
  cases x i <;> cases m i <;> rfl

theorem align_inv {s : Wire n} {x : Word n} (z : c.unary = 0)
    (h : Aligned c x s) : Aligned c x (inv s) := by
  unfold Aligned at *
  simp only [inv, phase, z, if_true] at *
  rw [h]
  funext m
  exact (show ∀ a b, flip a b = flip (!a) (!b) by decide) _ _

theorem align_join {s t : Wire n} {x : Word n} (a : Bool)
    (e : s.v x = t.v x) (hs : Aligned c x s) (ht : Aligned c x t) :
    Aligned c x (join a s t) := by
  unfold Aligned at *
  funext y
  simp only [join, delta, e, if_true, pair, hs, ht, Recode, idem, flip_gate]

-- A translation of the entire prefix, including wires used more than once.
theorem translate {S : Wire n → Prop} (x : Word n) (h : Net c k S) :
    ∃ j T, j ≤ k ∧ Pos c j T ∧ (∀ s, S s → T (s.d x)) ∧
      (j = k → ∀ s, S s → Aligned c x s) := by
  induction h with
  | start l =>
    refine ⟨_, _, Nat.le_refl _, .start l, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro _ _ ⟨i, _, rfl⟩
      exact align_source i x
  | @neg k S s _ hs ih =>
    obtain ⟨j, T, le, net, avail, eq⟩ := ih
    refine ⟨j, T, by omega, net, ?_, ?_⟩
    · rintro _ (rfl | hu)
      · exact avail s hs
      · exact avail _ hu
    · intro cost
      have prev := eq (by omega)
      rintro _ (rfl | hu)
      · exact align_inv (by omega) (prev s hs)
      · exact prev _ hu
  | @bin k S s t a _ hs ht ih =>
    obtain ⟨j, T, le, net, avail, eq⟩ := ih
    by_cases e : s.v x = t.v x
    · refine ⟨_, _, Nat.add_le_add_right le c.binary,
        .bin (flip a (s.v x)) net (avail s hs) (avail t ht), ?_, ?_⟩
      · rintro _ (rfl | hu)
        · left
          funext m
          simp only [join, delta, e, if_true, pair]
        · exact Or.inr (avail _ hu)
      · intro cost
        have prev := eq (by omega)
        rintro _ (rfl | hu)
        · exact align_join a e (prev _ hs) (prev _ ht)
        · exact prev _ hu
    · have := c.pos
      refine ⟨j, T, by omega, net, ?_, by omega⟩
      rintro _ (rfl | hu)
      · by_cases hsa : s.v x = a
        · have z : (join a s t).d x = s.d x := by
            funext m
            simp only [join, delta, if_neg e, if_pos hsa]
          rw [z]
          exact avail s hs
        · have z : (join a s t).d x = t.d x := by
            funext m
            simp only [join, delta, if_neg e, if_neg hsa]
          rw [z]
          exact avail t ht
      · exact avail _ hu

theorem lower {f : Fn n} (x : Word n) (h : H c f k) : M c (deriv f x) k := by
  obtain ⟨j, S, le, net, s, hs, rfl, d⟩ := h
  obtain ⟨i, T, ij, p, av, _⟩ := translate x net
  exact ⟨i, T, Nat.le_trans ij le, p, d ▸ av s hs⟩

theorem necessary {f : Fn n} {x : Word n} (tight : Tight c f x)
    (h : H c f k) : deriv f x = Recode (phase c x (f x)) (f x) f := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨j, S, le, net, s, hs, rfl, d⟩ := h
    obtain ⟨i, T, ij, p, av, eq⟩ := translate x net
    by_cases e : i = j
    · rw [← d]
      exact eq e s hs
    · exact ih i (by omega) ((tight i).mpr ⟨i, T, Nat.le_refl _, p, d ▸ av s hs⟩)

-- A common input phase makes each subcube attain its two extrema
-- at the same two corners for every intermediate monotone function.
def fill (y m : Word n) (b : Bool) : Word n :=
  fun i => if m i then b else y i

def liftWire (p : Word n) (t : Bool) (g : Fn n) : Wire n :=
  ⟨Recode p t g, fun x m =>
     flip (g (fill (shift p x) m false)) (g (fill (shift p x) m true))⟩

theorem bounds {p x m y : Word n} (h : Fits x m y) :
    Below (fill (shift p x) m false) (shift p y) ∧
    Below (shift p y) (fill (shift p x) m true) := by
  constructor <;> intro i <;> cases e : m i <;> simp [fill, e, shift, h i]

theorem fits_fill (p x m : Word n) (b : Bool) :
    Fits x m (shift p (fill (shift p x) m b)) := by
  intro i hi
  simp only [shift, fill, hi, Bool.false_eq_true, if_false]
  cases p i <;> cases x i <;> rfl

theorem lift_correct (p : Word n) (t : Bool) {g : Fn n} (hg : Mono g) :
    (liftWire p t g).d = deriv (Recode p t g) := by
  funext x m
  apply Bool.eq_iff_iff.mpr
  simp only [liftWire, deriv_iff, flip_true]
  constructor
  · intro ne
    apply Classical.byContradiction
    intro h
    have he (b : Bool) : flip t (g (fill (shift p x) m b)) = flip t (g (shift p x)) := by
      apply Classical.byContradiction
      intro he
      apply h
      refine ⟨_, fits_fill p x m b, ?_⟩
      unfold Recode
      rw [cancel]
      exact he
    have eq := (he true).trans (he false).symm
    exact ne ((show ∀ a b c, flip a b = flip a c → b = c by decide) _ _ _ eq)
  · rintro ⟨y, hy, hne⟩ eq
    apply hne
    have same (z : Word n) (hz : Fits x m z) :
        g (shift p z) = g (fill (shift p x) m false) := by
      obtain ⟨h1, h2⟩ := bounds (p := p) hz
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => eq ▸ hg _ _ h2 h, hg _ _ h1⟩
    unfold Recode
    exact congrArg (flip t) ((same y hy).trans (same x (fun _ _ => rfl)).symm)

theorem mono_pair (a : Bool) {f g : Fn n} (hf : Mono f) (hg : Mono g) :
    Mono (pair a f g) := by
  intro x y h
  exact (show ∀ a r s u v, (r = true → u = true) → (s = true → v = true) →
      gate a r s = true → gate a u v = true by decide)
    a _ _ _ _ (hf x y h) (hg x y h)

def Between (l x u : Bool) := (l = true → x = true) ∧ (x = true → u = true)
theorem interval_gate : ∀ a t l x u r y v,
    Between l x u → Between r y v →
    flip (gate a l r) (gate a u v) =
      delta (flip a t) (flip t x) (flip t y) (flip l u) (flip r v) := by
  unfold Between
  decide

theorem lift_pair (a t : Bool) (p : Word n) {f g : Fn n}
    (hf : Mono f) (hg : Mono g) :
    liftWire p t (pair a f g) =
      join (flip a t) (liftWire p t f) (liftWire p t g) := by
  unfold liftWire join
  congr 1
  · funext y
    exact flip_gate a t _ _
  · funext x m
    obtain ⟨h1,h2⟩ := bounds (p := p) (x := x) (m := m) (y := x) (fun _ _ => rfl)
    exact interval_gate a t _ _ _ _ _ _ ⟨hf _ _ h1, hf _ _ h2⟩ ⟨hg _ _ h1, hg _ _ h2⟩

theorem lift_input (p : Word n) (t : Bool) (i : Fin n) :
    liftWire p t (proj i) = if p i = t then source i else inv (source i) := by
  unfold liftWire
  split <;> rename_i e <;> simp only [inv, source] <;> congr 1
  · funext y
    change flip t (flip (p i) (y i)) = y i
    rw [e]
    cases t <;> cases y i <;> rfl
  · funext x m
    simp only [proj, fill]
    cases m i <;> cases shift p x i <;> rfl
  · funext y
    change flip t (flip (p i) (y i)) = !(y i)
    exact (show ∀ a b v, a ≠ b → flip b (flip a v) = !v by decide) _ _ _ e
  · funext x m
    simp only [proj, fill]
    cases m i <;> cases shift p x i <;> rfl

theorem prepare (x : Word n) (t : Bool) (l : List (Fin n))
    {S : Wire n → Prop} (net : Net c k S) (av : ∀ i ∈ l, S (source i)) :
    ∃ U, Net c k U ∧ (∀ s, S s → U s) ∧
      ∀ i ∈ l, U (liftWire (phase c x t) t (proj i)) := by
  induction l with
  | nil => exact ⟨S, net, fun _ h => h, by simp⟩
  | cons i l ih =>
    obtain ⟨U, nu, inc, avail⟩ := ih (fun j hj => av j (List.mem_cons_of_mem _ hj))
    have src := inc _ (av i (by simp))
    by_cases e : phase c x t i = t
    · refine ⟨U, nu, inc, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [lift_input, if_pos e]
        exact src
      · exact avail _ hj
    · have z : c.unary = 0 := by
        apply Classical.byContradiction
        intro nz
        exact e (by simp [phase, nz, constW])
      have nn := Net.neg nu src
      rw [z, Nat.add_zero] at nn
      refine ⟨_, nn, fun s h => Or.inr (inc s h), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [lift_input, if_neg e]
        exact Or.inl rfl
      · exact Or.inr (avail _ hj)

theorem compilePos (x : Word n) (t : Bool) {T : Fn n → Prop} (net : Pos c k T) :
    ∃ S, Net c k S ∧ ∀ g, T g → Mono g ∧ S (liftWire (phase c x t) t g) := by
  induction net with
  | start l =>
    obtain ⟨U, nu, _, av⟩ := prepare x t l (Net.start (c := c) l)
      (fun i hi => ⟨i, hi, rfl⟩)
    refine ⟨U, nu, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨fun _ _ h => h i, av i hi⟩
  | @bin k T f g a _ hf hg ih =>
    obtain ⟨S, prev, av⟩ := ih
    obtain ⟨mf, sf⟩ := av f hf
    obtain ⟨mg, sg⟩ := av g hg
    refine ⟨_, .bin (flip a t) prev sf sg, ?_⟩
    rintro _ (rfl | hu)
    · exact ⟨mono_pair a mf mg, Or.inl (lift_pair a t _ mf mg)⟩
    · exact ⟨(av _ hu).1, Or.inr (av _ hu).2⟩

theorem sufficient {f : Fn n} {x : Word n}
    (e : deriv f x = Recode (phase c x (f x)) (f x) f) : Tight c f x := by
  intro k
  refine ⟨lower x, ?_⟩
  rintro ⟨j, T, le, net, ht⟩
  obtain ⟨S, ns, av⟩ := compilePos x (f x) net
  obtain ⟨hg, hs⟩ := av _ ht
  have hv : Recode (phase c x (f x)) (f x) (deriv f x) = f := by
    rw [e, cancelR]
  refine ⟨j, S, le, ns, _, hs, hv, ?_⟩
  rw [lift_correct _ _ hg, hv]

theorem tight_iff {f : Fn n} (x : Word n) (h : H c f k) :
    Tight c f x ↔ deriv f x = Recode (phase c x (f x)) (f x) f :=
  ⟨fun ht => necessary ht h, sufficient⟩

theorem free_iff {f : Fn n} (x : Word n) (h : H c f k) (z : c.unary = 0) :
    Tight c f x ↔ Mono (Normal f x) := by
  rw [tight_iff x h, ← anchored]
  simp [Normal, phase, z]

-- With a positive price for inversion, the recoding is identity or duality.
theorem dual_mono (b : Bool) {g : Fn n} (h : Mono g) :
    Mono (Recode (constW b) b g) := by
  intro x y le
  cases b with
  | false =>
    have e (w : Word n) : shift (constW false) w = w := by
      funext i
      change flip false (w i) = w i
      cases w i <;> rfl
    simp only [Recode, e]
    exact (show ∀ u v, (u = true → v = true) →
        flip false u = true → flip false v = true by decide) _ _ (h x y le)
  | true =>
    have hl : Below (shift (constW true) y) (shift (constW true) x) := by
      intro i
      exact (show ∀ u v, (u = true → v = true) →
        flip true v = true → flip true u = true by decide) _ _ (le i)
    exact (show ∀ u v, (v = true → u = true) →
      flip true u = true → flip true v = true by decide) _ _ (h _ _ hl)

theorem paid_mono {f : Fn n} {x : Word n} (h : H c f k)
    (z : c.unary ≠ 0) (tight : Tight c f x) : Mono f := by
  have e := necessary tight h
  simp only [phase, if_neg z] at e
  have hd := dual_mono (f x) (deriv_mono f x)
  rw [e, cancelR] at hd
  exact hd

def Varies (f : Fn n) := ∃ u v, f u ≠ f v
def Unate (f : Fn n) := ∃ p, Mono (fun y => f (shift p y))

theorem origin {p : Word n} {f : Fn n} (v : Varies f)
    (h : Mono (fun y => f (shift p y))) : f p = false := by
  cases e : f p with
  | false => rfl
  | true =>
    have eq : shift p (constW false) = p := by
      funext i
      change flip (p i) false = _
      cases p i <;> rfl
    have all (y : Word n) : f y = true := by
      have hh := h (constW false) (shift p y) (by intro i; simp [constW])
      change f (shift p (constW false)) = true → f (shift p (shift p y)) = true at hh
      rw [eq, cancel] at hh
      exact hh e
    obtain ⟨u, w, ne⟩ := v
    exact (ne ((all u).trans (all w).symm)).elim

theorem normal_unate {p : Word n} {f : Fn n} (h : Mono (Normal f p)) : Unate f := by
  let b := f p
  refine ⟨shift p (constW b), ?_⟩
  have hd := dual_mono b h
  have e : Recode (constW b) b (Normal f p) =
      (fun y => f (shift (shift p (constW b)) y)) := by
    funext y
    have h1 : shift p (shift (constW b) y) = shift (shift p (constW b)) y := by
      funext i
      exact (show ∀ a r s, flip a (flip r s) = flip (flip a r) s by decide) _ _ _
    unfold Normal Recode
    rw [h1]
    exact (show ∀ a r, flip a (flip a r) = r by decide) _ _
  rw [e] at hd
  exact hd

theorem free_answer {f : Fn n} (v : Varies f) (h : H c f k) (z : c.unary = 0) :
    (∃ x, Tight c f x) ↔ Unate f := by
  constructor
  · rintro ⟨p, hp⟩
    exact normal_unate ((free_iff p h z).mp hp)
  · rintro ⟨p, hp⟩
    refine ⟨p, (free_iff p h z).mpr ?_⟩
    have e : Normal f p = (fun y => f (shift p y)) := by
      funext y
      unfold Normal Recode
      rw [origin v hp]
      cases f (shift p y) <;> rfl
    rw [e]
    exact hp

theorem paid_answer {f : Fn n} (v : Varies f) (h : H c f k) (z : c.unary ≠ 0) :
    (∃ x, Tight c f x) ↔ Mono f := by
  constructor
  · rintro ⟨p, hp⟩
    exact paid_mono h z hp
  · intro mf
    let p : Word n := constW false
    have ep : (fun y => f (shift p y)) = f := by
      funext y
      have e : shift p y = y := by
        funext i
        change flip false (y i) = _
        cases y i <;> rfl
      rw [e]
    have h0 := origin (p := p) v (by rw [ep]; exact mf)
    have mn : Mono (Normal f p) := by
      unfold Normal
      rw [h0]
      exact dual_mono false mf
    refine ⟨p, sufficient ?_⟩
    rw [(anchored f p).mpr mn]
    simp only [Normal, phase, if_neg z, h0]
    rfl

-- Vertices plus edges. A concrete nonconstant unate witness.
def graph : Cost := ⟨1, 3, 2, by decide⟩
def literal : Fn 1 := fun y => !(y 0)

theorem literal_varies : Varies literal :=
  ⟨constW false, constW true, by decide⟩

theorem literal_unate : Unate literal := by
  refine ⟨constW true, ?_⟩
  intro x y h
  exact (show ∀ a b, (a = true → b = true) →
    (!flip true a) = true → (!flip true b) = true by decide) _ _ (h 0)

theorem literal_exact : deriv literal = (inv (source 0 : Wire 1)).d := by
  have h := lift_correct (constW (n := 1) true) false
    (g := proj 0) (fun _ _ le => le 0)
  rw [lift_input, if_neg (by decide : constW (n := 1) true 0 ≠ false)] at h
  have e : Recode (constW (n := 1) true) false (proj 0) = literal := by
    funext y
    change flip false (flip true (y 0)) = !(y 0)
    cases y 0 <;> rfl
  rw [e] at h
  exact h.symm

theorem cheap {S : Wire 1 → Prop} (net : Net graph k S) :
    ∀ s, S s → 1 ≤ k ∧ (k < 3 → ∃ i, s = source i) := by
  induction net with
  | start l =>
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨?_, fun _ => ⟨i, rfl⟩⟩
    cases l <;> simp_all [graph]
  | @neg j S s _ hs ih =>
    have hh := (ih _ hs).1
    intro u _
    change 1 ≤ j + 2 ∧ (j + 2 < 3 → _)
    constructor
    · omega
    · intro h; omega
  | @bin j S s t a _ _ _ _ =>
    intro u _
    change 1 ≤ j + 3 ∧ (j + 3 < 3 → _)
    constructor
    · omega
    · intro h; omega

theorem literal_cost (k : Nat) : H graph literal k ↔ 3 ≤ k := by
  constructor
  · rintro ⟨j, S, le, net, s, hs, hv, _⟩
    by_cases h : j < 3
    · obtain ⟨i, rfl⟩ := (cheap net s hs).2 h
      have bad := congrFun hv (constW false)
      change false = true at bad
      contradiction
    · omega
  · intro h
    have a := Net.start (c := graph) [(0 : Fin 1)]
    have b := Net.neg a (s := source 0) ⟨0, by simp, rfl⟩
    refine ⟨_, _, ?_, b, inv (source 0), Or.inl rfl, rfl, literal_exact.symm⟩
    exact h

theorem min_pos {S : Fn 1 → Prop} (net : Pos graph k S) : ∀ f, S f → 1 ≤ k := by
  induction net with
  | start l =>
    rintro _ ⟨i, hi, rfl⟩
    cases l <;> simp_all [graph]
  | @bin j _ _ _ _ _ _ _ _ =>
    intro _ _
    change 1 ≤ j + 3
    omega

theorem derivative_cost (x : Word 1) (k : Nat) :
    M graph (deriv literal x) k ↔ 1 ≤ k := by
  constructor
  · rintro ⟨j, S, le, net, hs⟩
    exact Nat.le_trans (min_pos net _ hs) le
  · intro h
    rw [literal_exact]
    refine ⟨_, _, ?_, Pos.start (c := graph) [(0 : Fin 1)], ?_⟩
    · exact h
    · exact ⟨0, by simp, rfl⟩

theorem counterexample : Varies literal ∧ Unate literal ∧ H graph literal 3 ∧
    ¬ ∃ x, Tight graph literal x := by
  refine ⟨literal_varies, literal_unate, (literal_cost 3).mpr (by decide), ?_⟩
  rintro ⟨x, h⟩
  have bad := (literal_cost 1).mp ((h 1).mpr ((derivative_cost x 1).mpr (by decide)))
  omega

-- Joint complexity uses a single available set for the entire list.
def sharedH (c : Cost) (fs : List (Fn n)) (k : Nat) :=
  ∃ j S, j ≤ k ∧ Net c j S ∧ ∀ f ∈ fs, ∃ s, S s ∧ s.v = f ∧ s.d = deriv f

def sharedM (c : Cost) (fs : List (Fn n)) (x : Word n) (k : Nat) :=
  ∃ j T, j ≤ k ∧ Pos c j T ∧ ∀ f ∈ fs, T (deriv f x)

def common (c : Cost) (fs : List (Fn n)) (x : Word n) :=
  ∀ k, sharedH c fs k ↔ sharedM c fs x k

theorem joint_lower {fs : List (Fn n)} (x : Word n)
    (h : sharedH c fs k) : sharedM c fs x k := by
  obtain ⟨j, S, le, net, out⟩ := h
  obtain ⟨i, T, ij, p, av, _⟩ := translate x net
  refine ⟨i, T, Nat.le_trans ij le, p, ?_⟩
  intro f hf
  obtain ⟨s, hs, _, d⟩ := out f hf
  rw [← d]
  exact av _ hs

theorem joint_necessary {fs : List (Fn n)} {x : Word n}
    (free : c.unary = 0) (h : sharedH c fs k) (ht : common c fs x) :
    ∀ f ∈ fs, Mono (Normal f x) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨j, S, le, net, out⟩ := h
    obtain ⟨i, T, ij, p, av, eq⟩ := translate x net
    by_cases e : i = j
    · intro f hf
      obtain ⟨s, hs, rfl, d⟩ := out f hf
      apply (anchored _ _).mp
      have al := eq e s hs
      unfold Aligned at al
      rw [d] at al
      simpa only [phase, free, if_true, Normal] using al
    · apply ih i (by omega)
      apply (ht i).mpr
      refine ⟨i, T, Nat.le_refl _, p, ?_⟩
      intro f hf
      obtain ⟨s, hs, _, d⟩ := out f hf
      rw [← d]
      exact av _ hs

-- Simultaneously expose complements of any finite list of output wires.
theorem expose (free : c.unary = 0) {S : Wire n → Prop} (net : Net c k S)
    (fs : List (Fn n)) (w : Fn n → Wire n) (av : ∀ f ∈ fs, S (w f)) :
    ∃ U, Net c k U ∧ (∀ s, S s → U s) ∧ ∀ f ∈ fs, U (inv (w f)) := by
  induction fs with
  | nil => exact ⟨S, net, fun _ hs => hs, by simp⟩
  | cons f fs ih =>
    obtain ⟨U, nu, inc, avail⟩ := ih (fun g hg => av g (List.mem_cons_of_mem _ hg))
    have nn := Net.neg nu (inc _ (av f (by simp)))
    rw [free, Nat.add_zero] at nn
    refine ⟨_, nn, fun s hs => Or.inr (inc s hs), ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl rfl
    · exact Or.inr (avail _ hg)

theorem joint_free {fs : List (Fn n)} (x : Word n) (h : sharedH c fs k)
    (free : c.unary = 0) :
    common c fs x ↔ ∀ f ∈ fs, Mono (Normal f x) := by
  refine ⟨joint_necessary free h, ?_⟩
  intro aligned budget
  refine ⟨joint_lower x, ?_⟩
  rintro ⟨j, T, le, net, out⟩
  obtain ⟨S, ns, av⟩ := compilePos x false net
  simp only [phase, free, if_true] at av
  let w := fun f : Fn n => liftWire x false (deriv f x)
  obtain ⟨U, nu, inc, avail⟩ := expose free ns fs w (fun f hf => (av _ (out f hf)).2)
  refine ⟨_, _, le, nu, ?_⟩
  intro f hf
  have hw : U (liftWire x (f x) (deriv f x)) := by
    cases e : f x with
    | false => exact inc _ (av _ (out f hf)).2
    | true =>
      have ew : liftWire x true (deriv f x) = inv (w f) := by
        unfold w liftWire inv
        congr 1
        funext y
        exact (show ∀ v, flip true v = !(flip false v) by decide) _
      rw [ew]
      exact avail f hf
  have e : Recode x (f x) (deriv f x) = f := by
    rw [(anchored _ _).mpr (aligned f hf)]
    exact cancelR x (f x) f
  refine ⟨_, hw, e, ?_⟩
  rw [lift_correct _ _ (deriv_mono f x), e]

-- A witness at arbitrary prices, including free inversion.
theorem projection_example (c : Cost) :
    Varies (proj (0 : Fin 1)) ∧ H c (proj (0 : Fin 1)) c.input := by
  have aux := lift_correct (constW (n := 1) false) false
    (g := proj 0) (fun _ _ le => le 0)
  have e : Recode (constW (n := 1) false) false (proj 0) = proj 0 := by
    funext y
    change flip false (flip false (y 0)) = y 0
    cases y 0 <;> rfl
  rw [lift_input, if_pos (by rfl : constW (n := 1) false 0 = false), e] at aux
  refine ⟨⟨constW false, constW true, by decide⟩, _, _, ?_,
    Net.start (c := c) [(0 : Fin 1)], source 0, ⟨0, by simp, rfl⟩, rfl, aux⟩
  simp

-- Theorem 4. One output `z i && !(z j)` for each listed arc `(i, j)`,
-- at zero price for sources and NOT and price one for a binary gate.
def unitFree : Cost := ⟨0, 1, 0, by decide⟩
def edgeOut (e : Fin n × Fin n) : Fn n := fun z => z e.1 && !(z e.2)
def bank (l : List (Fin n × Fin n)) : List (Fn n) := l.map edgeOut
-- No loops, and no edge listed twice in either direction.
def Simple (l : List (Fin n × Fin n)) :=
  (∀ e ∈ l, e.1 ≠ e.2) ∧ l.Pairwise (fun e e' => e ≠ e' ∧ e ≠ (e'.2, e'.1))
def crossing (x : Word n) (e : Fin n × Fin n) : Bool := x e.1 != x e.2
def cut (l : List (Fin n × Fin n)) (x : Word n) : Nat := (l.filter (crossing x)).length

-- `Dep g i`: changing coordinate i alone can change g.
def put (y : Word n) (i : Fin n) (b : Bool) : Word n := fun k => if k = i then b else y k
def Dep (g : Fn n) (i : Fin n) := ∃ y b, g (put y i b) ≠ g y
def Ends (e : Fin n × Fin n) (g : Fn n) := ∀ i, Dep g i ↔ (i = e.1 ∨ i = e.2)

theorem ends_apart {e e' : Fin n × Fin n} {g : Fn n} (h : e ≠ e' ∧ e ≠ (e'.2, e'.1))
    (he : Ends e g) (he' : Ends e' g) (ne : e.1 ≠ e.2) : False := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := e'
  have ha := (he' a).mp ((he a).mpr (Or.inl rfl))
  have hb := (he' b).mp ((he b).mpr (Or.inr rfl))
  simp only [ne_eq, Prod.mk.injEq] at h ha hb ne
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem ends_not_proj {e : Fin n × Fin n} (ne : e.1 ≠ e.2) (k : Fin n) :
    ¬ Ends e (proj k) := by
  intro h
  have only (i : Fin n) (hi : Dep (proj k) i) : i = k := by
    obtain ⟨y, b, hb⟩ := hi
    apply Classical.byContradiction
    intro hk
    exact hb (by simp [proj, put, Ne.symm hk])
  exact ne ((only _ ((h _).mpr (Or.inl rfl))).trans (only _ ((h _).mpr (Or.inr rfl))).symm)

theorem dep_not (g : Fn n) (i : Fin n) : Dep (fun y => !(g y)) i ↔ Dep g i := by
  simp [Dep]

theorem ends_not {e : Fin n × Fin n} {g : Fn n} : Ends e (fun y => !(g y)) ↔ Ends e g := by
  simp only [Ends, dep_not]

-- A function of the two endpoint bits alone that uses both of them.
theorem ends_two {e : Fin n × Fin n} (ne : e.1 ≠ e.2) (h : Bool → Bool → Bool)
    (h1 : ∃ a b c, h a c ≠ h b c) (h2 : ∃ a b c, h c a ≠ h c b) :
    Ends e (fun z => h (z e.1) (z e.2)) := by
  intro i
  constructor
  · rintro ⟨y, b, hb⟩
    apply Classical.byContradiction
    intro hi
    have hi := not_or.mp hi
    exact hb (by simp [put, Ne.symm hi.1, Ne.symm hi.2])
  · rintro (rfl | rfl)
    · obtain ⟨a, b, c, hh⟩ := h1
      exact ⟨fun k => if k = e.1 then b else c, a, by simpa [put, Ne.symm ne] using hh⟩
    · obtain ⟨a, b, c, hh⟩ := h2
      exact ⟨fun k => if k = e.2 then b else c, a, by simpa [put, ne] using hh⟩

theorem pigeon {α β : Type} (R : α → β → Prop) (A : List α) :
    ∀ B : List β, (∀ a ∈ A, ∃ b ∈ B, R a b) →
    A.Pairwise (fun a a' => ∀ b, R a b → R a' b → False) → A.length ≤ B.length := by
  induction A with
  | nil => intros; simp
  | cons a A ih =>
    intro B h p
    obtain ⟨b, hb, r⟩ := h a (by simp)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp p
    have := ih (s ++ t) (by
      intro a' ha'
      obtain ⟨b', hb', r'⟩ := h a' (by simp [ha'])
      refine ⟨b', ?_, r'⟩
      simp only [List.mem_append, List.mem_cons] at hb' ⊢
      rcases hb' with h | rfl | h
      · exact Or.inl h
      · exact (p1 a' ha' _ r r').elim
      · exact Or.inr h) p2
    simp only [List.length_append, List.length_cons] at *
    omega

-- With k binary gates at most k functions, up to complement, are not literals.
theorem net_values {S : Wire n → Prop} (net : Net unitFree k S) :
    ∃ L : List (Fn n), L.length = k ∧ ∀ s, S s → ∃ g, (s.v = g ∨ s.v = fun y => !(g y)) ∧
      ((∃ i, g = proj i) ∨ g ∈ L) := by
  induction net with
  | start l =>
    refine ⟨[], by simp [unitFree], ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact ⟨proj i, Or.inl rfl, Or.inl ⟨i, rfl⟩⟩
  | @neg k S s _ hs ih =>
    obtain ⟨L, len, h⟩ := ih
    refine ⟨L, by simp [unitFree, len], ?_⟩
    rintro _ (rfl | hu)
    · obtain ⟨g, e, hg⟩ := h s hs
      refine ⟨g, ?_, hg⟩
      rcases e with e | e
      · exact Or.inr (by simp [inv, e])
      · exact Or.inl (by simp [inv, e])
    · exact h _ hu
  | @bin k S s t a _ _ _ ih =>
    obtain ⟨L, len, h⟩ := ih
    refine ⟨(join a s t).v :: L, by simp [unitFree, len], ?_⟩
    rintro _ (rfl | hu)
    · exact ⟨_, Or.inl rfl, Or.inr (by simp)⟩
    · obtain ⟨g, e, hg⟩ := h _ hu
      exact ⟨g, e, hg.imp id (List.mem_cons_of_mem _)⟩

theorem pos_values {T : Fn n → Prop} (net : Pos unitFree k T) :
    ∃ L : List (Fn n), L.length = k ∧ ∀ g, T g → (∃ i, g = proj i) ∨ g ∈ L := by
  induction net with
  | start l =>
    refine ⟨[], by simp [unitFree], ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  | @bin k T f g a _ _ _ ih =>
    obtain ⟨L, len, h⟩ := ih
    refine ⟨pair a f g :: L, by simp [unitFree, len], ?_⟩
    rintro _ (rfl | hu)
    · exact Or.inr (by simp)
    · exact (h _ hu).imp id (List.mem_cons_of_mem _)

-- One AND per arc is hazard-free, and its indicator is the table of Section 5.
def edgeWire (e : Fin n × Fin n) : Wire n := join false (source e.1) (inv (source e.2))

theorem edge_deriv {e : Fin n × Fin n} (ne : e.1 ≠ e.2) :
    (edgeWire e).d = deriv (edgeOut e) := by
  funext x m
  apply Bool.eq_iff_iff.mpr
  rw [deriv_iff]
  have table : ∀ a b p q : Bool, delta false a (!b) p q = true ↔
      ∃ u v, (p = false → u = a) ∧ (q = false → v = b) ∧ (u && !v) ≠ (a && !b) := by decide
  refine (table (x e.1) (x e.2) (m e.1) (m e.2)).trans ?_
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨put (put x e.2 v) e.1 u, ?_, ?_⟩
    · intro i hi
      unfold put
      split
      · next h1 => subst h1; exact hu hi
      · split
        · next h2 => subst h2; exact hv hi
        · rfl
    · simpa [edgeOut, put, Ne.symm ne] using h
  · rintro ⟨y, hy, h⟩
    exact ⟨y e.1, y e.2, hy _, hy _, h⟩

theorem edge_table {e : Fin n × Fin n} (ne : e.1 ≠ e.2) (x m : Word n) :
    deriv (edgeOut e) x m =
      if x e.1 = x e.2 then (if x e.1 then m e.2 else m e.1)
      else (if x e.1 then m e.1 || m e.2 else m e.1 && m e.2) := by
  rw [← edge_deriv ne]
  exact (show ∀ a b p q : Bool, delta false a (!b) p q =
    if a = b then (if a then q else p) else (if a then p || q else p && q) by decide) _ _ _ _

theorem build_net {S : Wire n → Prop} (net : Net unitFree k S) (src : ∀ i, S (source i))
    (l : List (Fin n × Fin n)) : ∃ U, Net unitFree (k + l.length) U ∧ (∀ s, S s → U s) ∧
      ∀ e ∈ l, U (edgeWire e) := by
  induction l with
  | nil => exact ⟨S, net, fun _ h => h, by simp⟩
  | cons e l ih =>
    obtain ⟨U, nu, inc, av⟩ := ih
    have n1 := Net.neg nu (inc _ (src e.2))
    have n2 := Net.bin false n1 (Or.inr (inc _ (src e.1))) (Or.inl rfl)
    refine ⟨_, n2, fun s h => Or.inr (Or.inr (inc s h)), ?_⟩
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (av _ he'))

theorem build_pos (x : Word n) {T : Fn n → Prop} (net : Pos unitFree k T)
    (src : ∀ i, T (proj i)) (l : List (Fin n × Fin n)) (ne : ∀ e ∈ l, e.1 ≠ e.2) :
    ∃ U, Pos unitFree (k + cut l x) U ∧ (∀ g, T g → U g) ∧
      ∀ e ∈ l, U (deriv (edgeOut e) x) := by
  induction l with
  | nil => exact ⟨T, net, fun _ h => h, by simp⟩
  | cons e l ih =>
    obtain ⟨U, nu, inc, av⟩ := ih (fun e he => ne e (List.mem_cons_of_mem _ he))
    have tab := edge_table (ne e (by simp)) x
    by_cases h : x e.1 = x e.2
    · refine ⟨U, by simpa [cut, crossing, h] using nu, inc, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases hx : x e'.1 with
        | false =>
          have : deriv (edgeOut e') x = proj e'.1 := by
            funext m; rw [tab]; simp [← h, hx, proj]
          rw [this]; exact inc _ (src _)
        | true =>
          have : deriv (edgeOut e') x = proj e'.2 := by
            funext m; rw [tab]; simp [← h, hx, proj]
          rw [this]; exact inc _ (src _)
      · exact av _ he'
    · have n1 := Pos.bin (x e.1) nu (inc _ (src e.1)) (inc _ (src e.2))
      have len : cut (e :: l) x = cut l x + 1 := by simp [cut, crossing, h]
      refine ⟨_, by rw [len]; exact n1, fun g hg => Or.inr (inc g hg), ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · left
        funext m
        rw [tab]
        simp [h, pair, gate, proj]
      · exact Or.inr (av _ he')

theorem edge_ends {e : Fin n × Fin n} (ne : e.1 ≠ e.2) : Ends e (edgeOut e) :=
  ends_two ne (fun a b => a && !b) (by decide) (by decide)

theorem deriv_ends {e : Fin n × Fin n} (ne : e.1 ≠ e.2) {x : Word n}
    (h : crossing x e = true) : Ends e (deriv (edgeOut e) x) := by
  have h' : x e.1 ≠ x e.2 := by simpa [crossing] using h
  cases hx : x e.1 with
  | false =>
    have : deriv (edgeOut e) x = fun z => z e.1 && z e.2 := by
      funext m; rw [edge_table ne, if_neg h', hx]; rfl
    rw [this]
    exact ends_two ne (fun a b => a && b) (by decide) (by decide)
  | true =>
    have : deriv (edgeOut e) x = fun z => z e.1 || z e.2 := by
      funext m; rw [edge_table ne, if_neg h', hx]; rfl
    rw [this]
    exact ends_two ne (fun a b => a || b) (by decide) (by decide)

theorem simple_apart {l : List (Fin n × Fin n)} (s : Simple l) :
    l.Pairwise (fun e e' => ∀ g, Ends e g → Ends e' g → False) :=
  s.2.imp_of_mem (fun ha _ h _ h1 h2 => ends_apart h h1 h2 (s.1 _ ha))

theorem all_inputs : ∀ n, ∃ l : List (Fin n), ∀ i, i ∈ l
  | 0 => ⟨[], fun i => i.elim0⟩
  | n + 1 => by
    obtain ⟨l, h⟩ := all_inputs n
    refine ⟨0 :: l.map Fin.succ, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, h i, rfl⟩)

theorem bank_cost {l : List (Fin n × Fin n)} (s : Simple l) (k : Nat) :
    sharedH unitFree (bank l) k ↔ l.length ≤ k := by
  constructor
  · rintro ⟨j, S, le, net, out⟩
    obtain ⟨L, len, h⟩ := net_values net
    refine Nat.le_trans ?_ (len ▸ le)
    apply pigeon Ends l L _ (simple_apart s)
    intro e he
    obtain ⟨w, hw, hv, _⟩ := out (edgeOut e) (List.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨g, eq, hg⟩ := h w hw
    have eg : Ends e g := by
      have := edge_ends (s.1 e he)
      rw [← hv] at this
      rcases eq with eq | eq
      · rwa [eq] at this
      · rw [eq] at this; exact ends_not.mp this
    rcases hg with ⟨i, rfl⟩ | hg
    · exact (ends_not_proj (s.1 e he) i eg).elim
    · exact ⟨g, hg, eg⟩
  · intro le
    obtain ⟨all, mem⟩ := all_inputs n
    obtain ⟨U, nu, _, av⟩ := build_net (Net.start (c := unitFree) all)
      (fun i => ⟨i, mem i, rfl⟩) l
    refine ⟨_, U, ?_, nu, ?_⟩
    · simpa [unitFree] using le
    · intro f hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact ⟨_, av e he, rfl, edge_deriv (s.1 e he)⟩

theorem bank_derivative {l : List (Fin n × Fin n)} (s : Simple l) (x : Word n) (k : Nat) :
    sharedM unitFree (bank l) x k ↔ cut l x ≤ k := by
  constructor
  · rintro ⟨j, T, le, net, out⟩
    obtain ⟨L, len, h⟩ := pos_values net
    refine Nat.le_trans ?_ (len ▸ le)
    apply pigeon Ends _ L _ ((simple_apart s).sublist List.filter_sublist)
    intro e he
    obtain ⟨he, hc⟩ := List.mem_filter.mp he
    have eg := deriv_ends (s.1 e he) hc
    rcases h _ (out (edgeOut e) (List.mem_map.mpr ⟨e, he, rfl⟩)) with ⟨i, hi⟩ | hg
    · rw [hi] at eg
      exact (ends_not_proj (s.1 e he) i eg).elim
    · exact ⟨_, hg, eg⟩
  · intro le
    obtain ⟨all, mem⟩ := all_inputs n
    obtain ⟨U, nu, _, av⟩ := build_pos x (Pos.start (c := unitFree) all)
      (fun i => ⟨i, mem i, rfl⟩) l s.1
    refine ⟨_, U, ?_, nu, ?_⟩
    · simpa [unitFree] using le
    · intro f hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact av e he

-- Some base has derivative cost at least K exactly when some cut has K edges.
theorem bank_maxcut {l : List (Fin n × Fin n)} (s : Simple l) (K : Nat) :
    (∃ x, ∀ k, sharedM unitFree (bank l) x k → K ≤ k) ↔ ∃ x, K ≤ cut l x := by
  simp only [bank_derivative s]
  exact exists_congr fun x => ⟨fun h => h _ (Nat.le_refl _), fun h k hk => Nat.le_trans h hk⟩

-- Full equality at x means that x is a proper two-colouring.
theorem bank_tight {l : List (Fin n × Fin n)} (s : Simple l) (x : Word n) :
    common unitFree (bank l) x ↔ ∀ e ∈ l, x e.1 ≠ x e.2 := by
  have le : cut l x ≤ l.length := List.length_filter_le ..
  have full : cut l x = l.length ↔ ∀ e ∈ l, x e.1 ≠ x e.2 := by
    simp [cut, List.length_filter_eq_length_iff, crossing]
  rw [← full]
  simp only [common, bank_cost s, bank_derivative s]
  exact ⟨fun h => Nat.le_antisymm le ((h _).mpr (Nat.le_refl _)), fun h k => by rw [h]⟩

-- The hypothesis is satisfiable: a triangle costs 3 and its best cut is 2.
theorem triangle_example :
    Simple [((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)] ∧
    (∃ x, cut [((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)] x = 2) ∧
    ∀ x, cut [((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)] x ≤ 2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨fun i => decide (i = 1), by decide⟩, ?_⟩
  intro x
  simp only [cut, crossing, List.filter]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

#print axioms projection_example
#print axioms joint_lower
#print axioms joint_free
#print axioms kleene
#print axioms kleene_inv
#print axioms lower
#print axioms tight_iff
#print axioms free_iff
#print axioms free_answer
#print axioms paid_answer
#print axioms literal_cost
#print axioms derivative_cost
#print axioms counterexample
#print axioms edge_table
#print axioms bank_cost
#print axioms bank_derivative
#print axioms bank_maxcut
#print axioms bank_tight
#print axioms triangle_example
end Hazard
