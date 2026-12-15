import Mathlib.Algebra.Group.Basic
import Mathlib.GroupTheory.PresentedGroup

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4010

universe u

/-- A second group structure on a type, given by explicit operations and rules. -/
structure CircGroup (A : Type u) where
  omul : A → A → A
  oone : A
  oinv : A → A
  omul_assoc : ∀ a b c : A, omul (omul a b) c = omul a (omul b c)
  oone_omul : ∀ a : A, omul oone a = a
  omul_oone : ∀ a : A, omul a oone = a
  oinv_omul : ∀ a : A, omul (oinv a) a = oone
  omul_oinv : ∀ a : A, omul a (oinv a) = oone

/-- The brace condition (1) of the paper: a ∘ (bc) = (a ∘ b) a⁻¹ (a ∘ c). -/
def IsBrace {A : Type u} [Group A] (C : CircGroup A) : Prop :=
  ∀ a b c : A, C.omul a (b * c) = C.omul a b * a⁻¹ * (C.omul a c)

/-- A skew left brace: a group (A, ·) with a second group structure (A, ∘)
satisfying the brace condition. -/
structure SkewLeftBrace (A : Type u) [Group A] extends CircGroup A where
  compat : IsBrace toCircGroup

variable {A : Type u} [Group A]

/-- The map lambda_a(b) = a⁻¹ (a ∘ b) of the paper. -/
def lamG (C : CircGroup A) (a : A) : A → A := fun b => a⁻¹ * C.omul a b

/-- An explicit preimage candidate for lambda_a. -/
def lamInv (C : CircGroup A) (a : A) : A → A := fun y => C.omul (C.oinv a) (a * y)

theorem lamInv_lam (C : CircGroup A) (a y : A) : lamG C a (lamInv C a y) = y := by
  unfold lamG lamInv
  rw [← C.omul_assoc, C.omul_oinv, C.oone_omul]
  simp

theorem lam_lamInv (C : CircGroup A) (a y : A) : lamInv C a (lamG C a y) = y := by
  unfold lamG lamInv
  have h : a * (a⁻¹ * C.omul a y) = C.omul a y := by simp
  rw [h, ← C.omul_assoc, C.oinv_omul, C.oone_omul]

theorem lamG_inj (C : CircGroup A) (a : A) : Function.Injective (lamG C a) := by
  intro b c h
  unfold lamG at h
  have h2 : C.omul a b = C.omul a c := mul_left_cancel h
  have h3 : C.omul (C.oinv a) (C.omul a b) = C.omul (C.oinv a) (C.omul a c) := by rw [h2]
  rw [← C.omul_assoc, ← C.omul_assoc, C.oinv_omul, C.oone_omul, C.oone_omul] at h3
  exact h3

theorem lamG_surj (C : CircGroup A) (a : A) : Function.Surjective (lamG C a) :=
  fun y => ⟨lamInv C a y, lamInv_lam C a y⟩

theorem circ_left_cancel (C : CircGroup A) (a b c : A)
    (h : C.omul a b = C.omul a c) : b = c := by
  have h2 : C.omul (C.oinv a) (C.omul a b) = C.omul (C.oinv a) (C.omul a c) := by rw [h]
  rw [← C.omul_assoc, C.oinv_omul, C.oone_omul, ← C.omul_assoc, C.oinv_omul,
    C.oone_omul] at h2
  exact h2

theorem oone_eq_one_of_brace (C : CircGroup A) (hbr : IsBrace C) : C.oone = (1 : A) := by
  have hmain : ∀ a : A, C.omul a (C.oone * C.oone) = a := by
    intro a
    rw [hbr a C.oone C.oone, C.omul_oone]
    simp
  have hxx : C.oone * C.oone = C.oone := by
    refine circ_left_cancel C C.oone (C.oone * C.oone) C.oone ?_
    rw [hmain C.oone, C.omul_oone]
  have h1 : C.oone * C.oone = C.oone * 1 := by rw [hxx, mul_one]
  exact mul_left_cancel h1

theorem omul_one_of_brace (C : CircGroup A) (hbr : IsBrace C) (a : A) :
    C.omul a (1 : A) = a := by
  rw [← oone_eq_one_of_brace C hbr, C.omul_oone]

theorem omul_inv_of_brace (C : CircGroup A) (hbr : IsBrace C) (a c : A) :
    C.omul a c⁻¹ = a * (C.omul a c)⁻¹ * a := by
  have h : C.omul a c * a⁻¹ * C.omul a c⁻¹ = a := by
    rw [← hbr a c c⁻¹, mul_inv_cancel, omul_one_of_brace C hbr]
  have h3 := congrArg (fun t => (C.omul a c * a⁻¹)⁻¹ * t) h
  rw [← mul_assoc, inv_mul_cancel, one_mul] at h3
  calc C.omul a c⁻¹ = (C.omul a c * a⁻¹)⁻¹ * a := h3
    _ = a * (C.omul a c)⁻¹ * a := by rw [mul_inv_rev, inv_inv]

theorem omul_aux_of_brace (C : CircGroup A) (hbr : IsBrace C) (a b c : A) :
    C.omul a c = a * (C.omul a b)⁻¹ * C.omul a (b * c) := by
  have h := hbr a b⁻¹ (b * c)
  rw [inv_mul_cancel_left] at h
  rw [h, omul_inv_of_brace C hbr a b]
  simp

def sub_1 : Prop := ∀ (A : Type u) [Group A] (B : SkewLeftBrace A), B.oone = (1 : A)

def sub_2 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (a b c : A),
    B.omul a (b⁻¹ * c) = a * (B.omul a b)⁻¹ * (B.omul a c)

def sub_3 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (a b c : A),
    B.omul a (b * c⁻¹) = B.omul a b * (B.omul a c)⁻¹ * a

theorem prove_sub_1 : sub_1 := by
  intro A _ B
  exact oone_eq_one_of_brace B.toCircGroup B.compat

theorem prove_sub_2 : sub_2 := by
  intro A _ B a b c
  rw [omul_aux_of_brace B.toCircGroup B.compat a b (b⁻¹ * c)]
  have h2 : b * (b⁻¹ * c) = c := by simp
  rw [h2]

theorem prove_sub_3 : sub_3 := by
  intro A _ B a b c
  rw [B.compat a b c⁻¹, omul_inv_of_brace B.toCircGroup B.compat a c]
  simp [mul_assoc]

def sub_4 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (a : A),
    Function.Bijective (lamG B.toCircGroup a) ∧
      ∀ b c : A, lamG B.toCircGroup a (b * c) = lamG B.toCircGroup a b * lamG B.toCircGroup a c

def sub_5 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (a b : A),
    lamG B.toCircGroup (B.omul a b) = fun c => lamG B.toCircGroup a (lamG B.toCircGroup b c)

def sub_6 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (c : A), lamG B.toCircGroup B.oone c = c

theorem lamG_mul_of_brace (B : SkewLeftBrace A) (a b c : A) :
    lamG B.toCircGroup a (b * c) = lamG B.toCircGroup a b * lamG B.toCircGroup a c := by
  unfold lamG
  rw [B.compat a b c]
  simp [mul_assoc]

theorem lamG_comp_of_brace (B : SkewLeftBrace A) (a b c : A) :
    lamG B.toCircGroup (B.omul a b) c = lamG B.toCircGroup a (lamG B.toCircGroup b c) := by
  unfold lamG
  rw [B.omul_assoc, B.compat a b⁻¹ (B.omul b c), omul_inv_of_brace B.toCircGroup B.compat a b]
  simp [mul_assoc]

theorem prove_sub_4 : sub_4 := by
  intro A _ B a
  exact ⟨⟨lamG_inj B.toCircGroup a, lamG_surj B.toCircGroup a⟩, lamG_mul_of_brace B a⟩

theorem prove_sub_5 : sub_5 := by
  intro A _ B a b
  funext c
  exact lamG_comp_of_brace B a b c

theorem prove_sub_6 : sub_6 := by
  intro A _ B c
  unfold lamG
  rw [B.oone_omul, oone_eq_one_of_brace B.toCircGroup B.compat]
  simp

/-! ### Proposition 1.9: the three equivalent conditions -/

def Cond2 (C : CircGroup A) : Prop :=
  ∀ a b c : A, lamG C (C.omul a b) c = lamG C a (lamG C b c)

def Cond3 (C : CircGroup A) : Prop :=
  ∀ a b c : A, lamG C a (b * c) = lamG C a b * lamG C a c

def sub_7 : Prop :=
  ∀ (A : Type u) [Group A] (C : CircGroup A), IsBrace C → Cond2 C

def sub_8 : Prop :=
  ∀ (A : Type u) [Group A] (C : CircGroup A), Cond2 C → Cond3 C

def sub_9 : Prop :=
  ∀ (A : Type u) [Group A] (C : CircGroup A), Cond3 C → IsBrace C

theorem cond2_of_brace (C : CircGroup A) (hbr : IsBrace C) : Cond2 C := by
  intro a b c
  unfold lamG
  rw [C.omul_assoc, hbr a b⁻¹ (C.omul b c), omul_inv_of_brace C hbr a b]
  simp [mul_assoc]

theorem cond3_of_cond2 (C : CircGroup A) (h2 : Cond2 C) : Cond3 C := by
  intro a b c
  have hbc : C.omul b (lamInv C b c) = b * c := by
    unfold lamInv
    rw [← C.omul_assoc, C.omul_oinv, C.oone_omul]
  have hX : lamG C a (C.omul b (lamInv C b c)) =
      lamG C a b * lamG C (C.omul a b) (lamInv C b c) := by
    unfold lamG
    rw [← C.omul_assoc]
    simp [mul_assoc]
  calc lamG C a (b * c) = lamG C a (C.omul b (lamInv C b c)) := by rw [hbc]
    _ = lamG C a b * lamG C (C.omul a b) (lamInv C b c) := hX
    _ = lamG C a b * lamG C a (lamG C b (lamInv C b c)) := by rw [h2 a b (lamInv C b c)]
    _ = lamG C a b * lamG C a c := by rw [lamInv_lam]

theorem brace_of_cond3 (C : CircGroup A) (h3 : Cond3 C) : IsBrace C := by
  intro a b c
  have h := h3 a b c
  unfold lamG at h
  have h2 : C.omul a (b * c) = a * ((a⁻¹ * C.omul a b) * (a⁻¹ * C.omul a c)) := by
    rw [← h]
    simp
  rw [h2]
  simp [mul_assoc]

theorem prove_sub_7 : sub_7 := by
  intro A _ C hbr
  exact cond2_of_brace C hbr

theorem prove_sub_8 : sub_8 := by
  intro A _ C h2
  exact cond3_of_cond2 C h2

theorem prove_sub_9 : sub_9 := by
  intro A _ C h3
  exact brace_of_cond3 C h3

/-! ### Proposition 1.11: bijective 1-cocycles versus skew left brace structures -/

/-- A group action of G on A by automorphisms of (A, ·), with explicit inverse maps. -/
structure AutAction (G : Type u) (A : Type u) [Group G] [Group A] where
  act : G → A → A
  act_inv : G → A → A
  act_one : ∀ a : A, act 1 a = a
  act_comp : ∀ g h : G, ∀ a : A, act (g * h) a = act g (act h a)
  act_map : ∀ g : G, ∀ a b : A, act g (a * b) = act g a * act g b
  act_left : ∀ g : G, ∀ a : A, act g (act_inv g a) = a
  act_right : ∀ g : G, ∀ a : A, act_inv g (act g a) = a

/-- A bijective 1-cocycle π : G → A for an action of G on A by automorphisms. -/
structure OneCocycle (G : Type u) (A : Type u) [Group G] [Group A] where
  act : AutAction G A
  pi : G → A
  piInv : A → G
  pi_left : ∀ a : A, pi (piInv a) = a
  pi_right : ∀ g : G, piInv (pi g) = g
  cocycle : ∀ g h : G, pi (g * h) = pi g * act.act g (pi h)

variable {G : Type u} [Group G]

/-- The second group structure a∘b = π(π⁻¹(a) π⁻¹(b)) associated with a 1-cocycle. -/
def braceOfCocycle (K : OneCocycle G A) : CircGroup A where
  omul a b := K.pi (K.piInv a * K.piInv b)
  oone := K.pi 1
  oinv a := K.pi (K.piInv a)⁻¹
  omul_assoc a b c := by
    show K.pi (K.piInv (K.pi (K.piInv a * K.piInv b)) * K.piInv c)
      = K.pi (K.piInv a * K.piInv (K.pi (K.piInv b * K.piInv c)))
    rw [K.pi_right, K.pi_right, mul_assoc]
  oone_omul a := by
    show K.pi (K.piInv (K.pi 1) * K.piInv a) = a
    rw [K.pi_right, one_mul, K.pi_left]
  omul_oone a := by
    show K.pi (K.piInv a * K.piInv (K.pi 1)) = a
    rw [K.pi_right, mul_one, K.pi_left]
  oinv_omul a := by
    show K.pi (K.piInv (K.pi (K.piInv a)⁻¹) * K.piInv a) = K.pi 1
    rw [K.pi_right, inv_mul_cancel]
  omul_oinv a := by
    show K.pi (K.piInv a * K.piInv (K.pi (K.piInv a)⁻¹)) = K.pi 1
    rw [K.pi_right, mul_inv_cancel]

theorem cocycle_act_eq (K : OneCocycle G A) (g h : G) :
    K.act.act g (K.pi h) = (K.pi g)⁻¹ * K.pi (g * h) := by
  rw [K.cocycle g h]
  simp

theorem cocycle_piInv_mul (K : OneCocycle G A) (g : G) (x : A) :
    K.piInv (K.pi g * x) = g * K.piInv (K.act.act_inv g x) := by
  have h1 : K.pi (g * K.piInv (K.act.act_inv g x)) = K.pi g * x := by
    rw [K.cocycle, K.pi_left, K.act.act_left]
  rw [← h1, K.pi_right]

theorem braceOfCocycle_isBrace (K : OneCocycle G A) : IsBrace (braceOfCocycle K) := by
  intro a b c
  have hbc : K.piInv (b * c) = K.piInv b * K.piInv (K.act.act_inv (K.piInv b) c) := by
    have h := cocycle_piInv_mul K (K.piInv b) c
    rwa [K.pi_left] at h
  have hact : K.act.act (K.piInv a) c = a⁻¹ * K.pi (K.piInv a * K.piInv c) := by
    have h2 : K.act.act (K.piInv a) (K.pi (K.piInv c))
        = a⁻¹ * K.pi (K.piInv a * K.piInv c) := by
      rw [cocycle_act_eq K (K.piInv a) (K.piInv c), K.pi_left]
    rwa [K.pi_left] at h2
  show K.pi (K.piInv a * K.piInv (b * c))
    = K.pi (K.piInv a * K.piInv b) * a⁻¹ * K.pi (K.piInv a * K.piInv c)
  rw [hbc, ← mul_assoc, K.cocycle, K.pi_left, K.act.act_comp, K.act.act_left, hact]
  simp [mul_assoc]

def sub_10 : Prop :=
  ∀ (G : Type u) [Group G] (A : Type u) [Group A] (K : OneCocycle G A),
    ∃ C : CircGroup A, IsBrace C

def sub_11 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    (∀ a b : A, B.omul a b = a * lamG B.toCircGroup a b) ∧
    (∀ a : A, Function.Bijective (lamG B.toCircGroup a)) ∧
    (∀ a b c : A,
      lamG B.toCircGroup (B.omul a b) c = lamG B.toCircGroup a (lamG B.toCircGroup b c))

theorem prove_sub_10 : sub_10 := by
  intro G _ A _ K
  exact ⟨braceOfCocycle K, braceOfCocycle_isBrace K⟩

theorem prove_sub_11 : sub_11 := by
  intro A _ B
  refine ⟨?_, fun a => ⟨lamG_inj B.toCircGroup a, lamG_surj B.toCircGroup a⟩,
    fun a b c => lamG_comp_of_brace B a b c⟩
  intro a b
  unfold lamG
  simp [mul_assoc]

/-! ### The holomorph Hol(A) = Aut(A) ⋉ A -/

/-- An automorphism of the group (A, ·), with explicit inverse data. -/
structure GAut (A : Type u) [Group A] where
  toFun : A → A
  invFun : A → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ a : A, toFun (invFun a) = a
  map_mul : ∀ a b : A, toFun (a * b) = toFun a * toFun b


variable {A : Type u} [Group A]

theorem gautExt {f g : GAut A} (ht : f.toFun = g.toFun) (hi : f.invFun = g.invFun) : f = g := by
  obtain ⟨tf, iv, li, ri, mm⟩ := f
  obtain ⟨tg, iv2, li2, ri2, mm2⟩ := g
  simp only at ht hi
  subst ht
  subst hi
  rfl

theorem gautToFunInj (f : GAut A) : Function.Injective f.toFun := by
  intro x y h
  rw [← f.left_inv x, ← f.left_inv y, h]

theorem gautMapOne (f : GAut A) : f.toFun 1 = 1 := by
  have h : f.toFun 1 * f.toFun 1 = f.toFun 1 * 1 := by
    rw [← f.map_mul, mul_one, mul_one]
  exact mul_left_cancel h

theorem gautInvFunOne (f : GAut A) : f.invFun 1 = 1 := by
  have h := f.left_inv 1
  rwa [gautMapOne f] at h

theorem gautInvFunMul (f : GAut A) (a b : A) : f.invFun (a * b) = f.invFun a * f.invFun b := by
  apply gautToFunInj f
  rw [f.right_inv, f.map_mul, f.right_inv, f.right_inv]

def gautId : GAut A where
  toFun := fun a => a
  invFun := fun a => a
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul := fun _ _ => rfl

def gautComp (f g : GAut A) : GAut A where
  toFun := fun a => f.toFun (g.toFun a)
  invFun := fun a => g.invFun (f.invFun a)
  left_inv := fun a => by simp only [g.left_inv, f.left_inv]
  right_inv := fun a => by simp only [g.right_inv, f.right_inv]
  map_mul := fun a b => by simp only [g.map_mul, f.map_mul]

def gautInv (f : GAut A) : GAut A where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_mul := gautInvFunMul f

theorem gautToFunInvEq (f g : GAut A) (h : gautInv f = gautInv g) : f.toFun = g.toFun := by
  have h2 : f.invFun = g.invFun := congrArg GAut.toFun h
  funext y
  calc f.toFun y = f.toFun (g.invFun (g.toFun y)) := by rw [g.left_inv]
    _ = f.toFun (f.invFun (g.toFun y)) := by rw [h2]
    _ = g.toFun y := f.right_inv _

theorem gautEqOfInvEq {f g : GAut A} (h : gautInv f = gautInv g) : f = g :=
  gautExt (gautToFunInvEq f g h) (congrArg GAut.toFun h)


/-- The holomorph Hol(A) = Aut(A) ⋉ A, with product (f,a)(g,b) = (fg, a f(b)). -/
structure Hol (A : Type u) [Group A] where
  f : GAut A
  a : A


variable {A : Type u} [Group A]

theorem holExt {p q : Hol A} (hf : p.f = q.f) (ha : p.a = q.a) : p = q := by
  obtain ⟨f, a⟩ := p
  obtain ⟨g, b⟩ := q
  simp only at hf ha
  subst hf
  subst ha
  rfl

/-- The product of the holomorph: (f,a)(g,b) = (f ∘ g, a f(b)). -/
def holMul (p q : Hol A) : Hol A := ⟨gautComp p.f q.f, p.a * p.f.toFun q.a⟩

def holOne : Hol A := ⟨gautId, 1⟩

/-- The inverse (f,a)⁻¹ = (f⁻¹, f⁻¹(a⁻¹)). -/
def holInv (p : Hol A) : Hol A := ⟨gautInv p.f, p.f.invFun p.a⁻¹⟩

theorem holMulInv (p : Hol A) : holMul p (holInv p) = holOne := by
  obtain ⟨f, a⟩ := p
  apply holExt
  · apply gautExt
    · funext x
      exact f.right_inv x
    · funext x
      show f.toFun (f.invFun x) = x
      exact f.right_inv x
  · show a * f.toFun (f.invFun a⁻¹) = 1
    rw [f.right_inv, mul_inv_cancel]


/-- A regular subgroup of the holomorph Hol(A): a subgroup with the property that
for each a there is a unique (f,x) in it with x f(a) = 1. -/
structure HolSubgroup (A : Type u) [Group A] where
  carrier : Set (Hol A)
  one_mem : holOne ∈ carrier
  mul_mem : ∀ p q : Hol A, p ∈ carrier → q ∈ carrier → holMul p q ∈ carrier
  inv_mem : ∀ p : Hol A, p ∈ carrier → holInv p ∈ carrier
  regular : ∀ a : A, ∃! p : Hol A, p ∈ carrier ∧ p.a * p.f.toFun a = 1

def sub_12 : Prop :=
  ∀ (A : Type u) [Group A] (H : HolSubgroup A),
    Function.Bijective (fun p : {p : Hol A // p ∈ H.carrier} => p.1.a)

theorem pi2_injective (H : HolSubgroup A) :
    Function.Injective (fun p : {p : Hol A // p ∈ H.carrier} => p.1.a) := by
  intro p q hpq
  change p.1.a = q.1.a at hpq
  have hpv : (holInv p.1).a * (holInv p.1).f.toFun (p.1.a) = 1 := by
    show p.1.f.invFun p.1.a⁻¹ * p.1.f.invFun p.1.a = 1
    rw [← gautInvFunMul p.1.f, inv_mul_cancel, gautInvFunOne p.1.f]
  have hqv : (holInv q.1).a * (holInv q.1).f.toFun (p.1.a) = 1 := by
    show q.1.f.invFun q.1.a⁻¹ * q.1.f.invFun (p.1.a) = 1
    rw [hpq, ← gautInvFunMul q.1.f, inv_mul_cancel, gautInvFunOne q.1.f]
  have huniq := H.regular p.1.a
  have heq : holInv p.1 = holInv q.1 :=
    huniq.unique ⟨H.inv_mem p.1 p.2, hpv⟩ ⟨H.inv_mem q.1 q.2, hqv⟩
  have hf : p.1.f = q.1.f := gautEqOfInvEq (congrArg Hol.f heq)
  exact Subtype.ext (holExt hf hpq)

theorem pi2_surjective (H : HolSubgroup A) :
    Function.Surjective (fun p : {p : Hol A // p ∈ H.carrier} => p.1.a) := by
  intro a
  obtain ⟨p, ⟨hp_mem, hp_val⟩, _huniq⟩ := H.regular a
  have ha : p.a = (p.f.toFun a)⁻¹ := by
    have h := congrArg (fun t => t * (p.f.toFun a)⁻¹) hp_val
    simpa [mul_assoc] using h
  refine ⟨⟨holInv p, H.inv_mem p hp_mem⟩, ?_⟩
  show p.f.invFun p.a⁻¹ = a
  rw [ha, inv_inv]
  exact p.f.left_inv a

theorem prove_sub_12 : sub_12 := by
  intro A _ H
  exact ⟨pi2_injective H, pi2_surjective H⟩

/-- λ_a as an automorphism of (A, ·). -/
def lamAut (B : SkewLeftBrace A) (a : A) : GAut A where
  toFun := lamG B.toCircGroup a
  invFun := lamInv B.toCircGroup a
  left_inv := lam_lamInv B.toCircGroup a
  right_inv := lamInv_lam B.toCircGroup a
  map_mul := lamG_mul_of_brace B a

theorem circ_right_cancel (C : CircGroup A) (a b c : A)
    (h : C.omul a c = C.omul b c) : a = b := by
  have h2 : C.omul (C.omul a c) (C.oinv c) = C.omul (C.omul b c) (C.oinv c) := by rw [h]
  rw [C.omul_assoc, C.omul_assoc, C.omul_oinv, C.omul_oone, C.omul_oone] at h2
  exact h2

theorem oinv_oone (C : CircGroup A) : C.oinv C.oone = C.oone := by
  refine circ_right_cancel C (C.oinv C.oone) C.oone C.oone ?_
  rw [C.oinv_omul, C.oone_omul]

theorem lamInv_comp (B : SkewLeftBrace A) (a b c : A) :
    lamInv B.toCircGroup b (lamInv B.toCircGroup a c)
      = lamInv B.toCircGroup (B.omul a b) c := by
  have h1 : lamG B.toCircGroup (B.omul a b) (lamInv B.toCircGroup b (lamInv B.toCircGroup a c))
      = c := by
    rw [lamG_comp_of_brace, lamInv_lam, lamInv_lam]
  have h2 : lamG B.toCircGroup (B.omul a b) (lamInv B.toCircGroup (B.omul a b) c) = c :=
    lamInv_lam B.toCircGroup (B.omul a b) c
  exact lamG_inj B.toCircGroup (B.omul a b) (h1.trans h2.symm)

theorem sb_oone_lamG (B : SkewLeftBrace A) (c : A) :
    lamG B.toCircGroup B.oone c = c := by
  unfold lamG
  rw [B.oone_omul, oone_eq_one_of_brace B.toCircGroup B.compat]
  simp

theorem lamG_oinv_eq_lamInv (B : SkewLeftBrace A) (a c : A) :
    lamG B.toCircGroup (B.oinv a) c = lamInv B.toCircGroup a c := by
  have h1 : lamG B.toCircGroup a (lamG B.toCircGroup (B.oinv a) c) = c := by
    rw [← lamG_comp_of_brace, B.omul_oinv, sb_oone_lamG]
  have h2 : lamG B.toCircGroup a (lamInv B.toCircGroup a c) = c := lamInv_lam B.toCircGroup a c
  exact lamG_inj B.toCircGroup a (h1.trans h2.symm)

/-- The pair (λ_a, a) in the holomorph. -/
def lamHol (B : SkewLeftBrace A) (a : A) : Hol A := ⟨lamAut B a, a⟩

theorem lamHol_mul (B : SkewLeftBrace A) (a b : A) :
    holMul (lamHol B a) (lamHol B b) = lamHol B (B.omul a b) := by
  apply holExt
  · apply gautExt
    · funext c
      show lamG B.toCircGroup a (lamG B.toCircGroup b c) = lamG B.toCircGroup (B.omul a b) c
      rw [lamG_comp_of_brace]
    · funext c
      show lamInv B.toCircGroup b (lamInv B.toCircGroup a c) = lamInv B.toCircGroup (B.omul a b) c
      exact lamInv_comp B a b c
  · show a * lamG B.toCircGroup a b = B.omul a b
    unfold lamG
    rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem mul_lamG_eq (B : SkewLeftBrace A) (c x : A) :
    c * lamG B.toCircGroup c x = B.omul c x := by
  unfold lamG
  rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem lamInv_oone (B : SkewLeftBrace A) (c : A) : lamInv B.toCircGroup B.oone c = c := by
  unfold lamInv
  rw [oinv_oone, B.oone_omul, oone_eq_one_of_brace B.toCircGroup B.compat]
  simp

theorem oinv_oinv (C : CircGroup A) (a : A) : C.oinv (C.oinv a) = a := by
  refine circ_right_cancel C (C.oinv (C.oinv a)) a (C.oinv a) ?_
  rw [C.oinv_omul, C.omul_oinv]

theorem eq_oinv_of_omul_eq_oone (C : CircGroup A) (c x : A) (h : C.omul c x = C.oone) :
    c = C.oinv x := by
  calc c = C.omul c C.oone := (C.omul_oone c).symm
    _ = C.omul c (C.omul x (C.oinv x)) := by rw [C.omul_oinv]
    _ = C.omul (C.omul c x) (C.oinv x) := by rw [C.omul_assoc]
    _ = C.omul C.oone (C.oinv x) := by rw [h]
    _ = C.oinv x := C.oone_omul _

/-- The set {(λ_a, a) : a ∈ A} inside the holomorph. -/
def lamSet (B : SkewLeftBrace A) : Set (Hol A) := {p | ∃ a : A, p = lamHol B a}

theorem lamSet_one (B : SkewLeftBrace A) : holOne ∈ lamSet B := by
  refine ⟨B.oone, ?_⟩
  apply holExt
  · apply gautExt
    · funext c
      show c = lamG B.toCircGroup B.oone c
      exact (sb_oone_lamG B c).symm
    · funext c
      show c = lamInv B.toCircGroup B.oone c
      exact (lamInv_oone B c).symm
  · show (1 : A) = B.oone
    exact (oone_eq_one_of_brace B.toCircGroup B.compat).symm

theorem lamSet_mul (B : SkewLeftBrace A) {p q : Hol A} (hp : p ∈ lamSet B)
    (hq : q ∈ lamSet B) : holMul p q ∈ lamSet B := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨B.omul a b, lamHol_mul B a b⟩

theorem lamHol_inv (B : SkewLeftBrace A) (a : A) :
    holInv (lamHol B a) = lamHol B (B.oinv a) := by
  apply holExt
  · apply gautExt
    · funext c
      show lamInv B.toCircGroup a c = lamG B.toCircGroup (B.oinv a) c
      exact (lamG_oinv_eq_lamInv B a c).symm
    · funext c
      show lamG B.toCircGroup a c = lamInv B.toCircGroup (B.oinv a) c
      rw [← lamG_oinv_eq_lamInv B (B.oinv a) c, oinv_oinv]
  · show lamInv B.toCircGroup a a⁻¹ = B.oinv a
    unfold lamInv
    rw [mul_inv_cancel, omul_one_of_brace B.toCircGroup B.compat]

theorem lamSet_inv (B : SkewLeftBrace A) {p : Hol A} (hp : p ∈ lamSet B) :
    holInv p ∈ lamSet B := by
  obtain ⟨a, rfl⟩ := hp
  exact ⟨B.oinv a, lamHol_inv B a⟩

theorem lamSet_regular (B : SkewLeftBrace A) (x : A) :
    ∃! p : Hol A, p ∈ lamSet B ∧ p.a * p.f.toFun x = 1 := by
  refine ⟨lamHol B (B.oinv x), ⟨⟨B.oinv x, rfl⟩, ?_⟩, ?_⟩
  · show B.oinv x * lamG B.toCircGroup (B.oinv x) x = 1
    rw [mul_lamG_eq, B.oinv_omul, oone_eq_one_of_brace B.toCircGroup B.compat]
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨c, rfl⟩ := hp1
    have hc : c * lamG B.toCircGroup c x = 1 := hp2
    have hcx : B.omul c x = B.oone := by
      rw [← mul_lamG_eq, hc, oone_eq_one_of_brace B.toCircGroup B.compat]
    rw [eq_oinv_of_omul_eq_oone B.toCircGroup c x hcx]

def sub_13 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    ∃ H : HolSubgroup A, H.carrier = lamSet B

theorem prove_sub_13 : sub_13 := by
  intro A _ B
  refine ⟨⟨lamSet B, lamSet_one B, ?_, ?_, lamSet_regular B⟩, rfl⟩
  · intro p q hp hq
    exact lamSet_mul B hp hq
  · intro p hp
    exact lamSet_inv B hp

/-! ## The fifteen numbered results of the paper -/

/-- **Lemma 1.7** (lem:basic). -/
def claim_1 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    B.oone = (1 : A) ∧
    (∀ a b c : A, B.omul a (b⁻¹ * c) = a * (B.omul a b)⁻¹ * (B.omul a c)) ∧
    (∀ a b c : A, B.omul a (b * c⁻¹) = (B.omul a b) * (B.omul a c)⁻¹ * a)

/-- **Proposition 1.9** (pro:GI): the three conditions are equivalent. -/
def claim_2 : Prop :=
  ∀ (A : Type u) [Group A] (C : CircGroup A),
    (IsBrace C → Cond2 C) ∧ (Cond2 C → Cond3 C) ∧ (Cond3 C → IsBrace C)

/-- **Corollary 1.10** (cor:lambda): lambda : (A, o) -> Aut(A, .) is a group homomorphism. -/
def claim_3 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    (∀ a : A, Function.Bijective (lamG B.toCircGroup a) ∧
      ∀ b c : A, lamG B.toCircGroup a (b * c) = lamG B.toCircGroup a b * lamG B.toCircGroup a c) ∧
    (∀ a b c : A, lamG B.toCircGroup (B.omul a b) c
      = lamG B.toCircGroup a (lamG B.toCircGroup b c))

/-- The underlying carrier of the group structure (A, ∘) attached to a
`CircGroup` on `A`, kept as a separate type so that it can carry a second
group instance distinct from (A, ·). -/
structure OpCarrier (A : Type u) where
  val : A

/-- The group (A, ∘) as a group structure on `OpCarrier A`. -/
def opGroup (C : CircGroup A) : Group (OpCarrier A) where
  mul x y := ⟨C.omul x.val y.val⟩
  one := ⟨C.oone⟩
  inv x := ⟨C.oinv x.val⟩
  div x y := ⟨C.omul x.val (C.oinv y.val)⟩
  mul_assoc x y z := congrArg OpCarrier.mk (C.omul_assoc x.val y.val z.val)
  one_mul x := congrArg OpCarrier.mk (C.oone_omul x.val)
  mul_one x := congrArg OpCarrier.mk (C.omul_oone x.val)
  npow n x := ⟨Nat.rec C.oone (fun _ r => C.omul r x.val) n⟩
  npow_zero x := rfl
  npow_succ n x := rfl
  div_eq_mul_inv x y := rfl
  zpow z x :=
    match z with
    | Int.ofNat n => ⟨Nat.rec C.oone (fun _ r => C.omul r x.val) n⟩
    | Int.negSucc n => ⟨C.oinv (Nat.rec C.oone (fun _ r => C.omul r x.val) (n + 1))⟩
  zpow_zero' x := rfl
  zpow_succ' n x := rfl
  zpow_neg' n x := rfl
  inv_mul_cancel x := congrArg OpCarrier.mk (C.oinv_omul x.val)

/-- The group (A, ∘) of a skew left brace acts on (A, ·) by the maps `λ_a`. -/
def braceAutAction (B : SkewLeftBrace A) :
    @AutAction (OpCarrier A) A (opGroup B.toCircGroup) (inferInstance : Group A) :=
  letI : Group (OpCarrier A) := opGroup B.toCircGroup
  { act := fun g x => lamG B.toCircGroup g.val x
    act_inv := fun g x => lamInv B.toCircGroup g.val x
    act_one := fun a => sb_oone_lamG B a
    act_comp := fun g h a => lamG_comp_of_brace B g.val h.val a
    act_map := fun g a b => lamG_mul_of_brace B g.val a b
    act_left := fun g a => lamInv_lam B.toCircGroup g.val a
    act_right := fun g a => lam_lamInv B.toCircGroup g.val a }

/-- The bijective 1-cocycle `π = id : (A, ∘) → (A, ·)` associated with a skew left brace. -/
def braceOneCocycle (B : SkewLeftBrace A) :
    @OneCocycle (OpCarrier A) A (opGroup B.toCircGroup) (inferInstance : Group A) :=
  letI : Group (OpCarrier A) := opGroup B.toCircGroup
  { act := braceAutAction B
    pi := fun g => g.val
    piInv := fun a => ⟨a⟩
    pi_left := fun a => rfl
    pi_right := fun g => by cases g with | mk a => rfl
    cocycle := fun g h => (mul_lamG_eq B g.val h.val).symm }

/-- **Proposition 1.11** (pro:1cocycle): bijective 1-cocycles and skew left brace structures
are equivalent data. -/
def claim_4 : Prop :=
  (∀ (G : Type u) [Group G] (A : Type u) [Group A] (K : OneCocycle G A),
      ∃ C : CircGroup A, IsBrace C ∧
        ∀ a b : A, C.omul a b = K.pi (K.piInv a * K.piInv b)) ∧
  (∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
      letI : Group (OpCarrier A) := opGroup B.toCircGroup
      ∃ K : OneCocycle (OpCarrier A) A,
        K.pi = (fun g => g.val) ∧ K.piInv = (fun a => (⟨a⟩ : OpCarrier A)) ∧
        ∀ (g : OpCarrier A) (x : A),
          K.act.act g x = lamG B.toCircGroup g.val x)

/-- **Lemma 4.1** (lem:pi_2|_H). -/
def claim_12 : Prop :=
  ∀ (A : Type u) [Group A] (H : HolSubgroup A),
    Function.Bijective (fun p : {p : Hol A // p ∈ H.carrier} => p.1.a)

/-! ### Theorem 4.2 (thm:Bachiller), converse: regular subgroups give skew left braces -/

instance gautCoeFun : CoeFun (GAut A) (fun _ => A → A) := ⟨GAut.toFun⟩


open Classical

/-- A choice of preimage for pi_2 restricted to a regular subgroup. -/
noncomputable def secFn (H : HolSubgroup A) (a : A) : Hol A :=
  (pi2_surjective H a).choose.1

theorem secFn_mem (H : HolSubgroup A) (a : A) : secFn H a ∈ H.carrier :=
  (pi2_surjective H a).choose.2

theorem secFn_pi (H : HolSubgroup A) (a : A) : (secFn H a).a = a :=
  (pi2_surjective H a).choose_spec

/-- The automorphism part of (pi_2|_H)^{-1}(a). -/
noncomputable def sig (H : HolSubgroup A) (a : A) : GAut A := (secFn H a).f

theorem secFn_unique (H : HolSubgroup A) (a : A) {p : Hol A} (hm : p ∈ H.carrier)
    (hp : p.a = a) : p = secFn H a := by
  have h2 : (⟨p, hm⟩ : {q : Hol A // q ∈ H.carrier}).1.a
      = (⟨secFn H a, secFn_mem H a⟩ : {q : Hol A // q ∈ H.carrier}).1.a := by
    show p.a = (secFn H a).a
    rw [hp, secFn_pi]
  exact congrArg Subtype.val (pi2_injective H h2)

theorem secFn_hom (H : HolSubgroup A) (a b : A) :
    secFn H (a * sig H a b) = holMul (secFn H a) (secFn H b) := by
  exact (secFn_unique H _ (H.mul_mem _ _ (secFn_mem H a) (secFn_mem H b)) (by
    show (holMul (secFn H a) (secFn H b)).a = a * sig H a b
    simp only [holMul]
    rw [secFn_pi, secFn_pi]
    rfl)).symm

theorem secFn_one (H : HolSubgroup A) : secFn H 1 = holOne := by
  exact (secFn_unique H 1 H.one_mem (by rfl)).symm

theorem sig_one (H : HolSubgroup A) : sig H 1 = gautId := by
  have h := congrArg Hol.f (secFn_one H)
  simpa [sig, holOne] using h

theorem sig_hom (H : HolSubgroup A) (a b : A) :
    sig H (a * sig H a b) = gautComp (sig H a) (sig H b) := by
  have h := congrArg Hol.f (secFn_hom H a b)
  simpa [sig, holMul] using h

theorem secFn_inv (H : HolSubgroup A) (a : A) :
    secFn H ((sig H a).invFun a⁻¹) = holInv (secFn H a) := by
  exact (secFn_unique H _ (H.inv_mem _ (secFn_mem H a)) (by
    show (sig H a).invFun (secFn H a).a⁻¹ = (sig H a).invFun a⁻¹
    rw [secFn_pi])).symm

theorem sig_inv (H : HolSubgroup A) (a : A) :
    sig H ((sig H a).invFun a⁻¹) = gautInv (sig H a) := by
  have h := congrArg Hol.f (secFn_inv H a)
  simpa [sig, holInv] using h

/-- The skew left brace structure on A induced by a regular subgroup of Hol(A). -/
noncomputable def cc (H : HolSubgroup A) : CircGroup A where
  omul a b := a * sig H a b
  oone := 1
  oinv a := (sig H a).invFun a⁻¹
  omul_assoc a b c := by
    show a * sig H a b * sig H (a * sig H a b) c = a * sig H a (b * sig H b c)
    rw [sig_hom]
    show a * sig H a b * (gautComp (sig H a) (sig H b)) c = a * sig H a (b * sig H b c)
    simp [gautComp, GAut.map_mul, mul_assoc]
  oone_omul a := by
    show (1 : A) * (sig H 1).toFun a = a
    rw [sig_one]
    simp [gautId]
  omul_oone a := by
    show a * sig H a 1 = a
    rw [gautMapOne, mul_one]
  oinv_omul a := by
    show (sig H a).invFun a⁻¹ * sig H ((sig H a).invFun a⁻¹) a = 1
    rw [sig_inv]
    show (sig H a).invFun a⁻¹ * (sig H a).invFun a = 1
    rw [← gautInvFunMul (sig H a), inv_mul_cancel, gautInvFunOne (sig H a)]
  omul_oinv a := by
    show a * sig H a ((sig H a).invFun a⁻¹) = 1
    rw [(sig H a).right_inv, mul_inv_cancel]

theorem cc_isBrace (H : HolSubgroup A) : IsBrace (cc H) := by
  intro a b c
  show a * sig H a (b * c) = a * sig H a b * a⁻¹ * (a * sig H a c)
  rw [GAut.map_mul]
  simp [mul_assoc]

/-- **Theorem 4.2** (thm:Bachiller). -/
def claim_13 : Prop :=
  (∀ (A : Type u) [Group A] (B : SkewLeftBrace A), ∃ H : HolSubgroup A, H.carrier = lamSet B) ∧
  (∀ (A : Type u) [Group A] (H : HolSubgroup A),
      ∃ B : SkewLeftBrace A, ∀ a b : A, B.omul a b = a * sig H a b)

/-! ## Proposition 4.3: brace structures vs regular subgroups -/

/-- The regular subgroup attached to a brace: {(λ_a, a) : a in A}. -/
def lamH (B : SkewLeftBrace A) : HolSubgroup A where
  carrier := lamSet B
  one_mem := lamSet_one B
  mul_mem := fun p q hp hq => lamSet_mul B hp hq
  inv_mem := fun p hp => lamSet_inv B hp
  regular := lamSet_regular B

/-- A brace structure presented as a skew left brace from a CircGroup plus the brace rule. -/
noncomputable def sbOfHol (H : HolSubgroup A) : SkewLeftBrace A where
  toCircGroup := cc H
  compat := cc_isBrace H

theorem lamHol_mem (B : SkewLeftBrace A) (a : A) : lamHol B a ∈ (lamH B).carrier :=
  ⟨a, rfl⟩

theorem secFn_lamH (B : SkewLeftBrace A) (a : A) : secFn (lamH B) a = lamHol B a :=
  (secFn_unique (lamH B) a (lamHol_mem B a) rfl).symm

theorem sig_lamH (B : SkewLeftBrace A) (a : A) : sig (lamH B) a = lamAut B a :=
  congrArg Hol.f (secFn_lamH B a)

theorem lamG_cc (H : HolSubgroup A) (a b : A) : lamG (cc H) a b = (sig H a).toFun b := by
  show a⁻¹ * (a * (sig H a).toFun b) = (sig H a).toFun b
  rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem lamInv_cc (H : HolSubgroup A) (a y : A) : lamInv (cc H) a y = (sig H a).invFun y := by
  show (sig H a).invFun a⁻¹ * (sig H ((sig H a).invFun a⁻¹)).toFun (a * y)
      = (sig H a).invFun y
  rw [sig_inv]
  show (sig H a).invFun a⁻¹ * (sig H a).invFun (a * y) = (sig H a).invFun y
  rw [gautInvFunMul, ← mul_assoc, ← gautInvFunMul, inv_mul_cancel, gautInvFunOne, one_mul]

theorem lamAut_sbOfHol (H : HolSubgroup A) (a : A) : lamAut (sbOfHol H) a = sig H a := by
  apply gautExt
  · funext b
    exact lamG_cc H a b
  · funext y
    exact lamInv_cc H a y

theorem lamHol_sbOfHol (H : HolSubgroup A) (a : A) : lamHol (sbOfHol H) a = secFn H a := by
  apply holExt
  · exact lamAut_sbOfHol H a
  · show a = (secFn H a).a
    exact (secFn_pi H a).symm

/-- A CircGroup together with the brace rule, as a skew left brace. -/
def mkBrace (C : CircGroup A) (hC : IsBrace C) : SkewLeftBrace A where
  toCircGroup := C
  compat := hC

theorem gautMapInv (φ : GAut A) (a : A) : φ.toFun a⁻¹ = (φ.toFun a)⁻¹ := by
  apply mul_left_cancel (a := φ.toFun a)
  rw [← φ.map_mul, mul_inv_cancel, gautMapOne, mul_inv_cancel]

theorem lamSet_sbOfHol (H : HolSubgroup A) : lamSet (sbOfHol H) = H.carrier := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    rw [lamHol_sbOfHol]
    exact secFn_mem H a
  · intro hp
    refine ⟨p.a, ?_⟩
    rw [lamHol_sbOfHol]
    exact secFn_unique H p.a hp rfl

theorem cc_lamH_omul (B : SkewLeftBrace A) (a b : A) :
    (cc (lamH B)).omul a b = B.omul a b := by
  show a * (sig (lamH B) a).toFun b = B.omul a b
  rw [sig_lamH]
  exact mul_lamG_eq B a b

/-- Conjugation of a holomorph element by an automorphism: φ (f,x) φ⁻¹. -/
def conjHol (φ : GAut A) (p : Hol A) : Hol A :=
  holMul (holMul ⟨φ, 1⟩ p) ⟨gautInv φ, 1⟩

theorem conjHol_toFun (φ : GAut A) (f : GAut A) (x y : A) :
    (conjHol φ ⟨f, x⟩).f.toFun y = φ.toFun (f.toFun (φ.invFun y)) := by
  simp only [conjHol, holMul, gautComp, gautInv]

theorem conjHol_second (φ : GAut A) (p : Hol A) :
    (conjHol φ p).a = φ.toFun p.a := by
  cases p with
  | mk f x =>
    simp only [conjHol, holMul, gautComp, gautInv, gautMapOne]
    simp

theorem conjHol_lamHol {C C' : CircGroup A} (hC : IsBrace C) (hC' : IsBrace C')
    (φ : GAut A) (hiso : ∀ a b : A, φ.toFun (C.omul a b) = C'.omul (φ.toFun a) (φ.toFun b))
    (a : A) :
    conjHol φ (lamHol (mkBrace C hC) a) = lamHol (mkBrace C' hC') (φ.toFun a) := by
  have hooneC : C.oone = (1 : A) := oone_eq_one_of_brace C hC
  have hooneC' : C'.oone = (1 : A) := oone_eq_one_of_brace C' hC'
  have hphi_inv : φ.toFun (C.oinv a) = C'.oinv (φ.toFun a) := by
    apply eq_oinv_of_omul_eq_oone C' (φ.toFun (C.oinv a)) (φ.toFun a)
    rw [← hiso, C.oinv_omul, hooneC, gautMapOne, hooneC']
  apply holExt
  · apply gautExt
    · funext y
      rw [conjHol_toFun]
      show φ.toFun (a⁻¹ * C.omul a (φ.invFun y))
          = (φ.toFun a)⁻¹ * C'.omul (φ.toFun a) y
      rw [φ.map_mul, gautMapInv, hiso, φ.right_inv]
    · funext y
      show φ.toFun (C.omul (C.oinv a) (a * φ.invFun y))
          = C'.omul (C'.oinv (φ.toFun a)) (φ.toFun a * y)
      rw [hiso, hphi_inv, φ.map_mul, φ.right_inv]
  · rw [conjHol_second]
    rfl

/-- **Proposition 4.3** (pro:correspondence): brace structures over A correspond
bijectively to regular subgroups of Hol(A), and isomorphic brace structures
correspond to conjugate subgroups. -/
def claim_14 : Prop :=
  (∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (a b : A),
      (cc (lamH B)).omul a b = B.omul a b) ∧
  (∀ (A : Type u) [Group A] (H : HolSubgroup A), lamSet (sbOfHol H) = H.carrier) ∧
  (∀ (A : Type u) [Group A] (C C' : CircGroup A) (hC : IsBrace C) (hC' : IsBrace C')
      (φ : GAut A),
      (∀ a b : A, φ.toFun (C.omul a b) = C'.omul (φ.toFun a) (φ.toFun b)) →
      ∀ a : A, conjHol φ (lamHol (mkBrace C hC) a) = lamHol (mkBrace C' hC') (φ.toFun a)) ∧
  (∀ (A : Type u) [Group A] (C C' : CircGroup A) (hC : IsBrace C) (hC' : IsBrace C')
      (φ : GAut A),
      (∀ a : A, conjHol φ (lamHol (mkBrace C hC) a) = lamHol (mkBrace C' hC') (φ.toFun a)) →
      ∀ a b : A, φ.toFun (C.omul a b) = C'.omul (φ.toFun a) (φ.toFun b))

/-! ## Statements of the remaining numbered results -/

/-- The socle of a brace: a ∘ b = a b and b (b ∘ a) = (b ∘ a) b for all b. -/
def Soc (B : SkewLeftBrace A) : Set A :=
  {a | (∀ b : A, B.omul a b = a * b) ∧ (∀ b : A, b * B.omul b a = B.omul b a * b)}

/-- The map r_A of Theorem 3.1 in the form displayed in the paper:
r_A(a,b) = (λ_a(b), λ⁻¹_{λ_a(b)}((a∘b)⁻¹ a (a∘b))). -/
def rhoPaper (B : SkewLeftBrace A) (p : A × A) : A × A :=
  (lamG B.toCircGroup p.1 p.2,
   lamInv B.toCircGroup (lamG B.toCircGroup p.1 p.2)
     ((B.omul p.1 p.2)⁻¹ * p.1 * (B.omul p.1 p.2)))

/-- The first component λ_a(b) of r_A. -/
def rho1 (B : SkewLeftBrace A) (a b : A) : A := lamG B.toCircGroup a b

/-- The second component of r_A in the simplified form used in the paper's proof:
the inverse of λ_a(b) with respect to ∘, followed by a∘b. -/
def rho2 (B : SkewLeftBrace A) (a b : A) : A :=
  B.omul (B.oinv (rho1 B a b)) (B.omul a b)

/-- The map r_A of Theorem 3.1. -/
def rho (B : SkewLeftBrace A) (p : A × A) : A × A := (rho1 B p.1 p.2, rho2 B p.1 p.2)

/-- The two forms of r_A displayed in the paper coincide, as shown at the
beginning of the proof of Theorem 3.1. -/
theorem rhoPaper_eq (B : SkewLeftBrace A) (p : A × A) : rhoPaper B p = rho B p := by
  obtain ⟨a, b⟩ := p
  have h1 : B.omul a b * ((B.omul a b)⁻¹ * (a * B.omul a b)) = a * B.omul a b := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have h : lamG B.toCircGroup a b * ((B.omul a b)⁻¹ * a * (B.omul a b)) = B.omul a b := by
    show a⁻¹ * B.omul a b * ((B.omul a b)⁻¹ * a * B.omul a b) = B.omul a b
    rw [mul_assoc (B.omul a b)⁻¹ a (B.omul a b),
      mul_assoc a⁻¹ (B.omul a b) ((B.omul a b)⁻¹ * (a * B.omul a b)), h1,
      ← mul_assoc a⁻¹ a (B.omul a b), inv_mul_cancel, one_mul]
  show (lamG B.toCircGroup a b,
      B.omul (B.oinv (lamG B.toCircGroup a b))
        (lamG B.toCircGroup a b * ((B.omul a b)⁻¹ * a * (B.omul a b))))
    = (rho1 B a b, rho2 B a b)
  rw [h]
  rfl

/-- r acting on the first two coordinates of a triple. -/
def r12map (B : SkewLeftBrace A) (t : A × A × A) : A × A × A :=
  ((rho B (t.1, t.2.1)).1, (rho B (t.1, t.2.1)).2, t.2.2)

/-- r acting on the last two coordinates of a triple. -/
def r23map (B : SkewLeftBrace A) (t : A × A × A) : A × A × A :=
  (t.1, (rho B (t.2.1, t.2.2)).1, (rho B (t.2.1, t.2.2)).2)

/-- **Theorem 3.1** (thm:YB): r_A is a non-degenerate solution of the
Yang-Baxter equation, involutive exactly when the group is abelian. -/
def claim_7 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    Function.Bijective (rho B) ∧
    (∀ a : A, Function.Bijective (fun b : A => (rho B (a, b)).1)) ∧
    (∀ b : A, Function.Bijective (fun a : A => (rho B (a, b)).2)) ∧
    (∀ t : A × A × A, r12map B (r23map B (r12map B t)) = r23map B (r12map B (r23map B t))) ∧
    ((∀ a b : A, a * b = b * a) ↔ (∀ p : A × A, rho B (rho B p) = p))

/-- r acting on the first two coordinates of a triple, for an abstract r. -/
def lift12 {X : Type u} (r : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((r (t.1, t.2.1)).1, (r (t.1, t.2.1)).2, t.2.2)

/-- r acting on the last two coordinates of a triple, for an abstract r. -/
def lift23 {X : Type u} (r : X × X → X × X) (t : X × X × X) : X × X × X :=
  (t.1, (r (t.2.1, t.2.2)).1, (r (t.2.1, t.2.2)).2)

/-- Non-degenerate solution of the Yang-Baxter equation on a set.
Writing `r x y = (sigma x y, tau y x)`, non-degeneracy means that every
`sigma x` and every `tau y` is bijective. -/
def IsNDSolution {X : Type u} (r : X × X → X × X) : Prop :=
  Function.Bijective r ∧
  (∀ x : X, Function.Bijective (fun y : X => (r (x, y)).1)) ∧
  (∀ y : X, Function.Bijective (fun x : X => (r (x, y)).2)) ∧
  (∀ t : X × X × X, lift12 r (lift23 r (lift12 r t)) = lift23 r (lift12 r (lift23 r t)))

/-- **Corollary 3.3** (cor:YB): the restriction of r_A to a subset X stable under
the maps `x ↦ b lambda_a(x) b⁻¹` is a non-degenerate solution. -/
def claim_8 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (X : Set A),
    (∀ x : A, x ∈ X → ∀ a b : A, b * lamG B.toCircGroup a x * b⁻¹ ∈ X) →
    ∃ r' : {x : A // x ∈ X} × {x : A // x ∈ X} → {x : A // x ∈ X} × {x : A // x ∈ X},
      IsNDSolution r' ∧
      (∀ p : {x : A // x ∈ X} × {x : A // x ∈ X},
        (r' p).1.val = (rho B (p.1.val, p.2.val)).1 ∧
        (r' p).2.val = (rho B (p.1.val, p.2.val)).2)

/-- Left-nested ∘-product of the first `k` entries of a tuple. -/
def oprod (B : SkewLeftBrace A) {n : ℕ} (x : Fin n → A) : ℕ → A
  | 0 => B.oone
  | (k + 1) => if h : k < n then B.omul (oprod B x k) (x ⟨k, h⟩) else oprod B x k

/-- The map `T_n` of Proposition 3.7 (the guitar map):
`T_n(x)_i = lambda_{x_1∘…∘x_{i-1}}(x_i)`. -/
def guitar (B : SkewLeftBrace A) (n : ℕ) (x : Fin n → A) : Fin n → A :=
  fun i => lamG B.toCircGroup (oprod B x i.val) (x i)

/-- The action of the `i`-th generator `r_{i,i+1}` of the braid group on `A^n`. -/
def rAct (B : SkewLeftBrace A) {n : ℕ} (i : Fin n) (h : i.val + 1 < n)
    (x : Fin n → A) : Fin n → A :=
  fun j =>
    if j.val = i.val then (rho B (x i, x ⟨i.val + 1, h⟩)).1
    else if j.val = i.val + 1 then (rho B (x i, x ⟨i.val + 1, h⟩)).2
    else x j

/-- The action of the `i`-th generator `s_{i,i+1}` of the braid group on `A^n`,
where `s(a,b) = (b, b⁻¹ab)` is the Venkov solution. -/
def sAct (B : SkewLeftBrace A) {n : ℕ} (i : Fin n) (h : i.val + 1 < n)
    (x : Fin n → A) : Fin n → A :=
  fun j =>
    if j.val = i.val then x ⟨i.val + 1, h⟩
    else if j.val = i.val + 1 then
      (x ⟨i.val + 1, h⟩)⁻¹ * (x i) * (x ⟨i.val + 1, h⟩)
    else x j

/-- **Proposition 3.7** (pro:guitar): for every `n ∈ ℕ` the guitar map `T_n` is
invertible, and for `n ≥ 2` it intertwines the generators `r_{i,i+1}` with
the generators `s_{i,i+1}` of the Venkov solution. -/
def claim_9 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (n : ℕ),
    Function.Bijective (guitar B n) ∧
    (2 ≤ n →
      ∀ (i : Fin n) (h : i.val + 1 < n) (x : Fin n → A),
        guitar B n (rAct B i h x) = sAct B i h (guitar B n x))

/-- A map between groups which is a group homomorphism, written out explicitly. -/
def IsHomMap {G C : Type u} [Group G] [Group C] (phi : G → C) : Prop :=
  phi 1 = 1 ∧ ∀ a b : G, phi (a * b) = phi a * phi b

/-- A type is finite if it is a quotient of `Fin n` for some `n`. -/
def IsFiniteType (α : Type u) : Prop :=
  ∃ n : ℕ, ∃ g : Fin n → α, ∀ a : α, ∃ i : Fin n, g i = a

/-- The group `G` together with `iota : X → G` is the enveloping group of the
solution `r`: `r` becomes the solution associated with the brace structure of
`G`, and `G` is universal with this property. -/
def IsStructGroup {X : Type u} (r : X × X → X × X) (G : Type u) [Group G]
    (Br : SkewLeftBrace G) (iota : X → G) : Prop :=
  (∀ x y : X, rho Br (iota x, iota y)
    = (iota (r (x, y)).1, iota (r (x, y)).2)) ∧
  (∀ (C : Type u) [Group C] (BrC : SkewLeftBrace C) (f : X → C),
    (∀ x y : X, rho BrC (f x, f y) = (f (r (x, y)).1, f (r (x, y)).2)) →
    ∃! phi : G → C, IsHomMap phi ∧ ∀ x : X, phi (iota x) = f x)

/-- The relations of the enveloping group `G(X, r)`: `x y = σ_x(y) τ_y(x)`. -/
def envRel {X : Type u} (r : X × X → X × X) : Set (FreeGroup X) :=
  {w | ∃ x y : X, w = FreeGroup.of x * FreeGroup.of y *
    (FreeGroup.of (r (x, y)).1 * FreeGroup.of (r (x, y)).2)⁻¹}

/-- The enveloping (structure) group `G(X, r)`: generators `X` and relations
`x y = σ_x(y) τ_y(x)`. -/
abbrev EnvelopingGroup {X : Type u} (r : X × X → X × X) : Type u :=
  PresentedGroup (envRel r)

/-- The canonical map `ι : X → G(X, r)`. -/
def envIota {X : Type u} (r : X × X → X × X) : X → EnvelopingGroup r :=
  fun x => PresentedGroup.of x

/-- The associated solution of a brace on `G` agrees with `r` through `ι`. -/
def rhoCompatible {X : Type u} (r : X × X → X × X) (G : Type u) [Group G]
    (Br : SkewLeftBrace G) (iota : X → G) : Prop :=
  ∀ x y : X, rho Br (iota x, iota y) = (iota (r (x, y)).1, iota (r (x, y)).2)

/-- **Theorem 3.9** (thm:LYZ): on the enveloping group `G(X, r)` of a
non-degenerate solution there is a unique skew left brace structure whose
associated solution extends `r` through `ι`, and it is universal among maps
from `X` to skew left braces compatible with the solutions. -/
def claim_10 : Prop :=
  ∀ (X : Type u) (r : X × X → X × X), IsNDSolution r →
    (∃! Br : SkewLeftBrace (EnvelopingGroup r),
        rhoCompatible r (EnvelopingGroup r) Br (envIota r)) ∧
    (∀ Br : SkewLeftBrace (EnvelopingGroup r),
      rhoCompatible r (EnvelopingGroup r) Br (envIota r) →
      ∀ (C : Type u) [Group C] (BrC : SkewLeftBrace C) (f : X → C),
        (∀ x y : X, rho BrC (f x, f y) = (f (r (x, y)).1, f (r (x, y)).2)) →
        ∃! phi : EnvelopingGroup r → C,
          IsHomMap phi ∧ (∀ x : X, phi (envIota r x) = f x) ∧
          (∀ a b : EnvelopingGroup r,
            (phi (rho Br (a, b)).1, phi (rho Br (a, b)).2)
              = rho BrC (phi a, phi b)))

/-- Two-sided brace condition (a + b) c + c = a c + b c, written multiplicatively. -/
def IsTwoSided (B : SkewLeftBrace A) : Prop :=
  ∀ a b c : A, (a * b) * c * c = (a * c) * (b * c)

/-- **Lemma 5.4** (lem:GI, Gateva-Ivanova): criterion for a left brace to be two-sided. -/
def claim_15 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    (∀ a b : A, a * b = b * a) →
    (IsTwoSided B ↔
      ∀ a b c : A,
        b * c * lamInv B.toCircGroup (a * b * c) c
          = c * lamInv B.toCircGroup (a * c) (lamG B.toCircGroup a b * c))

theorem soc_lamG_id (B : SkewLeftBrace A) {a : A} (ha : a ∈ Soc B) (b : A) :
    lamG B.toCircGroup a b = b := by
  have h := ha.1 b
  unfold lamG
  rw [h, ← mul_assoc, inv_mul_cancel, one_mul]

theorem lamAut_eq_of_lamG (B : SkewLeftBrace A) {a a' : A}
    (h : lamG B.toCircGroup a = lamG B.toCircGroup a') : lamAut B a = lamAut B a' := by
  apply gautExt
  · exact h
  · funext y
    show lamInv B.toCircGroup a y = lamInv B.toCircGroup a' y
    apply lamG_inj B.toCircGroup a
    show lamG B.toCircGroup a (lamInv B.toCircGroup a y)
        = lamG B.toCircGroup a (lamInv B.toCircGroup a' y)
    rw [lamInv_lam, h, lamInv_lam]

theorem lamAut_omul (B : SkewLeftBrace A) (a b : A) :
    lamAut B (B.omul a b) = gautComp (lamAut B a) (lamAut B b) := by
  apply gautExt
  · funext c
    exact lamG_comp_of_brace B a b c
  · funext y
    exact (lamInv_comp B a b y).symm

theorem lamG_oinv_self (B : SkewLeftBrace A) (b : A) :
    lamG B.toCircGroup b (B.oinv b) = b⁻¹ := by
  have h : b * lamG B.toCircGroup b (B.oinv b) = 1 := by
    rw [mul_lamG_eq, B.omul_oinv, oone_eq_one_of_brace B.toCircGroup B.compat]
  calc lamG B.toCircGroup b (B.oinv b)
      = b⁻¹ * (b * lamG B.toCircGroup b (B.oinv b)) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = b⁻¹ * 1 := by rw [h]
    _ = b⁻¹ := mul_one _

/-- The direct calculation of the paper: λ_b(a) = b ∘ a ∘ b̄ for a in the socle. -/
theorem soc_lam_eq_conj (B : SkewLeftBrace A) {a : A} (ha : a ∈ Soc B) (b : A) :
    lamG B.toCircGroup b a = B.omul (B.omul b a) (B.oinv b) := by
  have hcomp : lamG B.toCircGroup (B.omul b a) (B.oinv b) = b⁻¹ := by
    rw [lamG_comp_of_brace, soc_lamG_id B ha, lamG_oinv_self]
  have h1 : b * lamG B.toCircGroup b a = B.omul b a := mul_lamG_eq B b a
  have h2 : b * B.omul (B.omul b a) (B.oinv b) = B.omul b a := by
    rw [← mul_lamG_eq B (B.omul b a) (B.oinv b), hcomp, ← mul_assoc, ha.2 b,
      mul_assoc, mul_inv_cancel, mul_one]
  exact mul_left_cancel (h1.trans h2.symm)

theorem soc_center (B : SkewLeftBrace A) {a : A} (ha : a ∈ Soc B) (b : A) :
    a * b = b * a := by
  have ho : B.oone = (1 : A) := oone_eq_one_of_brace B.toCircGroup B.compat
  have hc : B.omul (B.oinv b) b = (1 : A) := by rw [B.oinv_omul, ho]
  have hswap : (B.oinv b)⁻¹ * B.omul (B.oinv b) a
      = B.omul (B.oinv b) a * (B.oinv b)⁻¹ := by
    have h : B.oinv b * B.omul (B.oinv b) a
        = B.omul (B.oinv b) a * B.oinv b := ha.2 (B.oinv b)
    calc (B.oinv b)⁻¹ * B.omul (B.oinv b) a
        = (B.oinv b)⁻¹ * (B.omul (B.oinv b) a * B.oinv b) * (B.oinv b)⁻¹ := by
          simp [mul_assoc]
      _ = (B.oinv b)⁻¹ * (B.oinv b * B.omul (B.oinv b) a) * (B.oinv b)⁻¹ := by rw [h]
      _ = B.omul (B.oinv b) a * (B.oinv b)⁻¹ := by simp [mul_assoc]
  have h1 : B.omul (B.oinv b) (b * a) = (B.oinv b)⁻¹ * B.omul (B.oinv b) a := by
    rw [B.compat (B.oinv b) b a, hc]
    simp
  have h2 : B.omul (B.oinv b) (a * b) = B.omul (B.oinv b) a * (B.oinv b)⁻¹ := by
    rw [B.compat (B.oinv b) a b, hc]
    simp
  have h3 : B.omul (B.oinv b) (b * a) = B.omul (B.oinv b) (a * b) := by
    rw [h1, h2, hswap]
  exact (circ_left_cancel B.toCircGroup (B.oinv b) (b * a) (a * b) h3).symm

theorem soc_one (B : SkewLeftBrace A) : (1 : A) ∈ Soc B := by
  have ho : B.oone = (1 : A) := oone_eq_one_of_brace B.toCircGroup B.compat
  constructor
  · intro b
    show B.omul 1 b = 1 * b
    rw [← ho, B.oone_omul, ho, one_mul]
  · intro b
    show b * B.omul b 1 = B.omul b 1 * b
    rw [← ho, B.omul_oone]

/-! ## Lemma 2.3: ideals and quotients -/

/-- An ideal of a skew left brace: a normal subgroup of (A,∘) with I a = a I
and stable under all λ_a. -/
def IdealStrong (B : SkewLeftBrace A) (I : Set A) : Prop :=
  B.oone ∈ I ∧
  (∀ x y : A, x ∈ I → y ∈ I → B.omul x y ∈ I) ∧
  (∀ x : A, x ∈ I → B.oinv x ∈ I) ∧
  (∀ a x : A, x ∈ I → B.omul (B.omul a x) (B.oinv a) ∈ I) ∧
  (∀ a x : A, x ∈ I → a * x * a⁻¹ ∈ I) ∧
  (∀ a x : A, x ∈ I → lamG B.toCircGroup a x ∈ I)

theorem ideal_one (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) : (1 : A) ∈ I := by
  rw [← oone_eq_one_of_brace B.toCircGroup B.compat]
  exact hI.1

theorem ideal_inv (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) {a : A}
    (ha : a ∈ I) : a⁻¹ ∈ I := by
  have ho : B.oone = (1 : A) := oone_eq_one_of_brace B.toCircGroup B.compat
  have hmem : B.omul (B.oinv a) B.oone ∈ I :=
    hI.2.1 (B.oinv a) B.oone (hI.2.2.1 a ha) hI.1
  have h2 : lamG B.toCircGroup a (B.omul (B.oinv a) B.oone) ∈ I :=
    hI.2.2.2.2.2 a _ hmem
  have heq : lamG B.toCircGroup a (B.omul (B.oinv a) B.oone) = a⁻¹ := by
    unfold lamG
    rw [← B.omul_assoc, B.omul_oinv, B.oone_omul, ho, mul_one]
  rwa [heq] at h2

theorem ideal_mul_inv (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) : a⁻¹ * b ∈ I := by
  have h1 : B.omul (B.oinv a) b ∈ I := hI.2.1 (B.oinv a) b (hI.2.2.1 a ha) hb
  have h2 : lamG B.toCircGroup a (B.omul (B.oinv a) b) ∈ I := hI.2.2.2.2.2 a _ h1
  have heq : lamG B.toCircGroup a (B.omul (B.oinv a) b) = a⁻¹ * b := by
    unfold lamG
    rw [← B.omul_assoc, B.omul_oinv, B.oone_omul]
  rwa [heq] at h2

theorem ideal_mul (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) : a * b ∈ I := by
  have h := ideal_mul_inv B hI (ideal_inv B hI ha) hb
  rwa [inv_inv] at h

theorem ideal_omul_mem_coset (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    {a x : A} (hx : x ∈ I) : ∃ y : A, y ∈ I ∧ B.omul a x = a * y :=
  ⟨lamG B.toCircGroup a x, hI.2.2.2.2.2 a x hx, (mul_lamG_eq B a x).symm⟩

theorem ideal_mul_mem_coset (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    {a x : A} (hx : x ∈ I) : ∃ y : A, y ∈ I ∧ a * x = B.omul a y := by
  refine ⟨lamG B.toCircGroup (B.oinv a) x, hI.2.2.2.2.2 (B.oinv a) x hx, ?_⟩
  rw [lamG_oinv_eq_lamInv, ← mul_lamG_eq B a (lamInv B.toCircGroup a x), lamInv_lam]

/-- The equivalence relation x ~ y iff x y⁻¹ lies in the ideal. -/
def idealSetoid (B : SkewLeftBrace A) (I : Set A) (hI : IdealStrong B I) : Setoid A where
  r x y := x * y⁻¹ ∈ I
  iseqv :=
    ⟨fun x => by simpa using ideal_one B hI,
     fun {x y} h => by
       have := ideal_inv B hI h
       simpa [mul_inv_rev] using this,
     fun {x y z} h1 h2 => by
       have h := ideal_mul B hI h1 h2
       simpa [mul_assoc] using h⟩

theorem ideal_quot_mul_wd (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    {x1 x2 : A} (hx : (idealSetoid B I hI).r x1 x2) (y : A) :
    (idealSetoid B I hI).r (x1 * y) (x2 * y) := by
  show (x1 * y) * (x2 * y)⁻¹ ∈ I
  rw [mul_inv_rev, ← mul_assoc, mul_assoc x1, mul_inv_cancel, mul_one]
  exact hx

theorem ideal_quot_mul_wd2 (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    (x : A) {y1 y2 : A} (hy : (idealSetoid B I hI).r y1 y2) :
    (idealSetoid B I hI).r (x * y1) (x * y2) := by
  show (x * y1) * (x * y2)⁻¹ ∈ I
  rw [mul_inv_rev]
  have h := hI.2.2.2.2.1 x (y1 * y2⁻¹) hy
  have h2 : x * y1 * (y2⁻¹ * x⁻¹) = x * (y1 * y2⁻¹) * x⁻¹ := by simp [mul_assoc]
  rw [h2]
  exact h

theorem ideal_quot_inv_wd (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    {x1 x2 : A} (hx : (idealSetoid B I hI).r x1 x2) :
    (idealSetoid B I hI).r x1⁻¹ x2⁻¹ := by
  show x1⁻¹ * (x2⁻¹)⁻¹ ∈ I
  rw [inv_inv]
  have h3 : x2 * x1⁻¹ ∈ I := by
    simpa [mul_inv_rev] using ideal_inv B hI hx
  have h4 := hI.2.2.2.2.1 x1⁻¹ (x2 * x1⁻¹) h3
  have h5 : x1⁻¹ * (x2 * x1⁻¹) * (x1⁻¹)⁻¹ = x1⁻¹ * x2 := by
    rw [inv_inv]
    simp [mul_assoc]
  rwa [h5] at h4

/-- Multiplication on the quotient A/I. -/
noncomputable def qmul (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    Quotient (idealSetoid B I hI) → Quotient (idealSetoid B I hI) → Quotient (idealSetoid B I hI) :=
  Quotient.lift
    (fun x => Quotient.lift (fun y => Quotient.mk _ (x * y))
      (fun y1 y2 hy => Quotient.sound (ideal_quot_mul_wd2 B hI x hy)))
    (fun x1 x2 hx => funext (fun v => by
      induction v using Quotient.ind with
      | _ y => exact Quotient.sound (show (idealSetoid B I hI).r (x1 * y) (x2 * y)
          from ideal_quot_mul_wd B hI hx y)))

/-- Inversion on the quotient A/I. -/
noncomputable def qinv (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    Quotient (idealSetoid B I hI) → Quotient (idealSetoid B I hI) :=
  Quotient.lift (fun x => Quotient.mk _ x⁻¹)
    (fun x1 x2 hx => Quotient.sound (ideal_quot_inv_wd B hI hx))



/-! ## Lemma 2.5: the socle is an ideal contained in the centre -/

theorem central_mul {u v : A} (hu : ∀ c : A, u * c = c * u) (hv : ∀ c : A, v * c = c * v) :
    ∀ c : A, u * v * c = c * (u * v) := by
  intro c
  rw [mul_assoc, hv c, ← mul_assoc, hu c, mul_assoc]

theorem central_inv {u : A} (hu : ∀ c : A, u * c = c * u) :
    ∀ c : A, u⁻¹ * c = c * u⁻¹ := by
  intro c
  have h2 : u * (c * u⁻¹) = c := by
    rw [← mul_assoc, hu c, mul_assoc, mul_inv_cancel, mul_one]
  have h3 : u * (u⁻¹ * c) = c := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  exact mul_left_cancel (h3.trans h2.symm)

/-- For a central u and any b: (b ∘ u) b⁻¹ · q = q · b⁻¹ (b ∘ u). -/
theorem central_conj_lam (B : SkewLeftBrace A) {u : A} (hu : ∀ c : A, u * c = c * u) (b : A) :
    ∀ q : A, B.omul b u * b⁻¹ * q = q * (b⁻¹ * B.omul b u) := by
  intro q
  have hw : B.omul b (B.omul (B.oinv b) q) = q := by
    rw [← B.omul_assoc, B.omul_oinv, B.oone_omul]
  have h1 : B.omul b (u * B.omul (B.oinv b) q)
      = B.omul b u * b⁻¹ * B.omul b (B.omul (B.oinv b) q) := B.compat b u _
  have h2 : B.omul b (B.omul (B.oinv b) q * u)
      = B.omul b (B.omul (B.oinv b) q) * b⁻¹ * B.omul b u := B.compat b _ u
  rw [hu (B.omul (B.oinv b) q)] at h1
  rw [hw] at h1 h2
  rw [h1] at h2
  rw [← mul_assoc]
  exact h2

theorem central_conj_central (B : SkewLeftBrace A) {u : A} (hu : ∀ c : A, u * c = c * u)
    (b : A) : ∀ q : A, B.omul b u * b⁻¹ * q = q * (B.omul b u * b⁻¹) := by
  intro q
  have e0 : B.omul b u * b⁻¹ = b⁻¹ * B.omul b u := by
    have h := central_conj_lam B hu b 1
    simpa using h
  calc B.omul b u * b⁻¹ * q = q * (b⁻¹ * B.omul b u) := central_conj_lam B hu b q
    _ = q * (B.omul b u * b⁻¹) := by rw [← e0]

theorem lamG_central (B : SkewLeftBrace A) {u : A} (hu : ∀ c : A, u * c = c * u) (b : A) :
    ∀ c : A, lamG B.toCircGroup b u * c = c * lamG B.toCircGroup b u := by
  intro c
  have e0 : B.omul b u * b⁻¹ = b⁻¹ * B.omul b u := by
    have h := central_conj_lam B hu b 1
    simpa using h
  rw [lamG, ← e0]
  exact central_conj_central B hu b c

theorem soc_mul (B : SkewLeftBrace A) {x y : A} (hx : x ∈ Soc B) (hy : y ∈ Soc B) :
    B.omul x y ∈ Soc B := by
  have hxy : B.omul x y = x * y := hx.1 y
  constructor
  · intro c
    calc B.omul (B.omul x y) c = B.omul x (B.omul y c) := B.omul_assoc x y c
      _ = B.omul x (y * c) := by rw [hy.1 c]
      _ = x * (y * c) := hx.1 (y * c)
      _ = (x * y) * c := (mul_assoc x y c).symm
      _ = B.omul x y * c := by rw [hxy]
  · intro c
    have hbz : B.omul c (x * y) = B.omul c x * c⁻¹ * B.omul c y := B.compat c x y
    rw [hxy, hbz]
    have e1 : c * (B.omul c x * c⁻¹ * B.omul c y) = B.omul c x * B.omul c y := by
      calc c * (B.omul c x * c⁻¹ * B.omul c y)
          = (c * (B.omul c x * c⁻¹)) * B.omul c y := (mul_assoc _ _ _).symm
        _ = ((c * B.omul c x) * c⁻¹) * B.omul c y := by rw [mul_assoc c (B.omul c x) c⁻¹]
        _ = ((B.omul c x * c) * c⁻¹) * B.omul c y := by rw [hx.2 c]
        _ = (B.omul c x * (c * c⁻¹)) * B.omul c y := by rw [mul_assoc (B.omul c x) c c⁻¹]
        _ = B.omul c x * B.omul c y := by rw [mul_inv_cancel, mul_one]
    have e2 : B.omul c x * c⁻¹ * B.omul c y * c = B.omul c x * B.omul c y := by
      calc B.omul c x * c⁻¹ * B.omul c y * c
          = (B.omul c x * c⁻¹) * (B.omul c y * c) := mul_assoc _ _ _
        _ = (B.omul c x * c⁻¹) * (c * B.omul c y) := by rw [hy.2 c]
        _ = B.omul c x * (c⁻¹ * (c * B.omul c y)) := mul_assoc _ _ _
        _ = B.omul c x * B.omul c y := by rw [← mul_assoc c⁻¹ c (B.omul c y), inv_mul_cancel, one_mul]
    rw [e1, e2]

theorem soc_oinv_eq_inv (B : SkewLeftBrace A) {x : A} (hx : x ∈ Soc B) : B.oinv x = x⁻¹ := by
  have h1 : x * lamG B.toCircGroup x (B.oinv x) = 1 := by
    rw [mul_lamG_eq, B.omul_oinv, oone_eq_one_of_brace B.toCircGroup B.compat]
  rw [soc_lamG_id B hx (B.oinv x)] at h1
  exact mul_left_cancel (h1.trans (mul_inv_cancel x).symm)

theorem soc_oinv (B : SkewLeftBrace A) {x : A} (hx : x ∈ Soc B) : B.oinv x ∈ Soc B := by
  have hox : B.oinv x = x⁻¹ := soc_oinv_eq_inv B hx
  constructor
  · intro c
    have hassoc : B.omul x (B.omul (B.oinv x) c) = c := by
      rw [← B.omul_assoc, B.omul_oinv, B.oone_omul]
    have h4 : x * (B.omul (B.oinv x) c) = c := by
      rw [← hx.1 (B.omul (B.oinv x) c)]
      exact hassoc
    have h6 : x * (x⁻¹ * c) = c := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    have h7 : B.omul (B.oinv x) c = x⁻¹ * c := mul_left_cancel (h4.trans h6.symm)
    rw [h7, hox]
  · intro c
    have hl : lamG B.toCircGroup c x⁻¹ = (lamG B.toCircGroup c x)⁻¹ :=
      gautMapInv (lamAut B c) x
    have hcent : ∀ d, (lamG B.toCircGroup c x)⁻¹ * d = d * (lamG B.toCircGroup c x)⁻¹ :=
      central_inv (lamG_central B (soc_center B hx) c)
    have hbz : B.omul c (B.oinv x) = c * (lamG B.toCircGroup c x)⁻¹ := by
      rw [hox, ← mul_lamG_eq B c x⁻¹, hl]
    rw [hbz]
    calc c * (c * (lamG B.toCircGroup c x)⁻¹)
        = c * ((lamG B.toCircGroup c x)⁻¹ * c) := by rw [← hcent c]
      _ = (c * (lamG B.toCircGroup c x)⁻¹) * c := (mul_assoc _ _ _).symm

theorem soc_lam (B : SkewLeftBrace A) {x : A} (hx : x ∈ Soc B) (a : A) :
    lamG B.toCircGroup a x ∈ Soc B := by
  have hcx : ∀ c : A, x * c = c * x := soc_center B hx
  have hconj : lamG B.toCircGroup a x = B.omul (B.omul a x) (B.oinv a) :=
    soc_lam_eq_conj B hx a
  have hcentW : ∀ c : A, lamG B.toCircGroup a x * c = c * lamG B.toCircGroup a x :=
    lamG_central B hcx a
  have hPe : B.omul (B.omul a x) (B.oinv a) = B.omul a x * a⁻¹ := by
    rw [← hconj, lamG]
    have e0 : B.omul a x * a⁻¹ = a⁻¹ * B.omul a x := by
      have h := central_conj_lam B hcx a 1
      simpa using h
    rw [← e0]
  constructor
  · intro c
    rw [hconj]
    calc B.omul (B.omul (B.omul a x) (B.oinv a)) c
        = B.omul (B.omul a x) (B.omul (B.oinv a) c) := B.omul_assoc _ _ _
      _ = B.omul a (B.omul x (B.omul (B.oinv a) c)) := B.omul_assoc _ _ _
      _ = B.omul a (x * B.omul (B.oinv a) c) := by rw [hx.1]
      _ = B.omul a x * a⁻¹ * B.omul a (B.omul (B.oinv a) c) := B.compat a x _
      _ = B.omul a x * a⁻¹ * c := by
            rw [← B.omul_assoc a (B.oinv a) c, B.omul_oinv, B.oone_omul]
      _ = B.omul (B.omul a x) (B.oinv a) * c := by rw [← hPe]
  · intro c
    have hbz : B.omul c (lamG B.toCircGroup a x)
        = c * lamG B.toCircGroup c (lamG B.toCircGroup a x) := (mul_lamG_eq B c _).symm
    have hcentLW : ∀ d : A, lamG B.toCircGroup c (lamG B.toCircGroup a x) * d
        = d * lamG B.toCircGroup c (lamG B.toCircGroup a x) := lamG_central B hcentW c
    rw [hbz]
    calc c * (c * lamG B.toCircGroup c (lamG B.toCircGroup a x))
        = c * (lamG B.toCircGroup c (lamG B.toCircGroup a x) * c) := by
          rw [← hcentLW c]
      _ = (c * lamG B.toCircGroup c (lamG B.toCircGroup a x)) * c := (mul_assoc _ _ _).symm

/-- An ideal in the sense of the paper: a normal subgroup of (A,∘) with Ia = aI
and lambda_a(I) contained in I. -/
def IsIdeal (B : SkewLeftBrace A) (I : Set A) : Prop :=
  (B.oone ∈ I ∧
    (∀ x y : A, x ∈ I → y ∈ I → B.omul x y ∈ I) ∧
    (∀ x : A, x ∈ I → B.oinv x ∈ I) ∧
    (∀ a x : A, x ∈ I → B.omul (B.omul a x) (B.oinv a) ∈ I)) ∧
  (∀ a : A, (∀ x : A, x ∈ I → ∃ y : A, y ∈ I ∧ x * a = a * y) ∧
             (∀ x : A, x ∈ I → ∃ y : A, y ∈ I ∧ a * x = y * a)) ∧
  (∀ a x : A, x ∈ I → lamG B.toCircGroup a x ∈ I)

theorem soc_ideal (B : SkewLeftBrace A) : IsIdeal B (Soc B) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [oone_eq_one_of_brace B.toCircGroup B.compat]
    exact soc_one B
  · exact fun x y hx hy => soc_mul B hx hy
  · exact fun x hx => soc_oinv B hx
  · intro a x hx
    rw [← soc_lam_eq_conj B hx a]
    exact soc_lam B hx a
  · intro a
    exact ⟨fun x hx => ⟨x, hx, soc_center B hx a⟩,
           fun x hx => ⟨x, hx, (soc_center B hx a).symm⟩⟩
  · intro a x hx
    exact soc_lam B hx a

/-- **Lemma 2.5** (lem:socle): the socle is an ideal contained in the centre of (A,·). -/
def claim_6 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A),
    IsIdeal B (Soc B) ∧ (∀ x : A, x ∈ Soc B → ∀ b : A, x * b = b * x)

/-! ## Lemma 2.3 (continued): the quotient brace -/

/-- The brace identity stated for explicit multiplication and inversion maps,
so that it can be used on quotients and subgroups without installing the
corresponding `Group` structure. -/
def IsBraceOn {X : Type u} (mul : X → X → X) (inv : X → X) (C : CircGroup X) : Prop :=
  ∀ a b c : X, C.omul a (mul b c) = mul (mul (C.omul a b) (inv a)) (C.omul a c)

theorem isBrace_iff_isBraceOn (C : CircGroup A) :
    IsBrace C ↔ IsBraceOn (fun x y : A => x * y) (fun x : A => x⁻¹) C :=
  Iff.rfl

/-- An ideal of the paper's definition is also an ideal in the strong sense
(including normality with respect to the multiplicative group). -/
theorem isIdealStrong (B : SkewLeftBrace A) {I : Set A} (hI : IsIdeal B I) :
    IdealStrong B I := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hI
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  intro a x hx
  obtain ⟨y, hy, hxy⟩ := (h5 a).2 x hx
  rw [hxy, mul_assoc, mul_inv_cancel, mul_one]
  exact hy

/-- If `j ∈ I` then `j ∘ y` and `y` lie in the same multiplicative coset. -/
theorem circ_coset_le (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) {j : A}
    (hj : j ∈ I) (y : A) : B.omul j y * y⁻¹ ∈ I := by
  have hk : B.omul (B.omul (B.oinv y) j) y ∈ I := by
    have h := hI.2.2.2.1 (B.oinv y) j hj
    rwa [oinv_oinv] at h
  have he : B.omul j y = B.omul y (B.omul (B.omul (B.oinv y) j) y) := by
    rw [B.omul_assoc, ← B.omul_assoc y (B.oinv y) (B.omul j y), B.omul_oinv, B.oone_omul]
  rw [he, ← mul_lamG_eq]
  exact hI.2.2.2.2.1 y _ (hI.2.2.2.2.2 y _ hk)

/-- The multiplication `∘` is well defined on the quotient, second argument. -/
theorem omul_quot_wd2 (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) (a : A)
    {y1 y2 : A} (hy : y1 * y2⁻¹ ∈ I) : B.omul a y1 * (B.omul a y2)⁻¹ ∈ I := by
  have hi : (y1 * y2⁻¹) * y2 = y1 := by rw [mul_assoc, inv_mul_cancel, mul_one]
  have h1 : B.omul a y1 = B.omul a (y1 * y2⁻¹) * a⁻¹ * (B.omul a y2) := by
    have h := B.compat a (y1 * y2⁻¹) y2
    rwa [hi] at h
  rw [h1]
  have h2 : (B.omul a (y1 * y2⁻¹) * a⁻¹ * B.omul a y2) * (B.omul a y2)⁻¹
      = B.omul a (y1 * y2⁻¹) * a⁻¹ := by
    rw [mul_assoc (B.omul a (y1 * y2⁻¹) * a⁻¹), mul_inv_cancel, mul_one]
  rw [h2, ← mul_lamG_eq]
  exact hI.2.2.2.2.1 a _ (hI.2.2.2.2.2 a _ hy)

/-- The multiplication `∘` is well defined on the quotient, first argument. -/
theorem omul_quot_wd (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    {x1 x2 : A} (hx : x1 * x2⁻¹ ∈ I) (y : A) : B.omul x1 y * (B.omul x2 y)⁻¹ ∈ I := by
  obtain ⟨i', hi', hx1⟩ : ∃ i' : A, i' ∈ I ∧ x1 = x2 * i' := by
    refine ⟨x2⁻¹ * x1, ?_, ?_⟩
    · have h := hI.2.2.2.2.1 x2⁻¹ (x1 * x2⁻¹) hx
      rw [inv_inv, mul_assoc (x2⁻¹) (x1 * x2⁻¹) x2, mul_assoc x1 (x2⁻¹) x2,
        inv_mul_cancel, mul_one] at h
      exact h
    · rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hj : lamInv B.toCircGroup x2 i' ∈ I := by
    rw [← lamG_oinv_eq_lamInv]
    exact hI.2.2.2.2.2 (B.oinv x2) i' hi'
  have e1 : x1 = B.omul x2 (lamInv B.toCircGroup x2 i') := by
    rw [← mul_lamG_eq B x2 (lamInv B.toCircGroup x2 i'), lamInv_lam]
    exact hx1
  obtain ⟨m, hm, hmy⟩ : ∃ m : A, m ∈ I ∧ B.omul (lamInv B.toCircGroup x2 i') y = m * y :=
    ⟨B.omul (lamInv B.toCircGroup x2 i') y * y⁻¹, circ_coset_le B hI hj y, by
      rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  have e2 : B.omul x1 y = B.omul x2 (m * y) := by
    rw [e1, B.omul_assoc, hmy]
  rw [e2, B.compat x2 m y]
  have hfin : (B.omul x2 m * x2⁻¹ * B.omul x2 y) * (B.omul x2 y)⁻¹
      = B.omul x2 m * x2⁻¹ := by
    rw [mul_assoc (B.omul x2 m * x2⁻¹), mul_inv_cancel, mul_one]
  rw [hfin, ← mul_lamG_eq]
  exact hI.2.2.2.2.1 x2 _ (hI.2.2.2.2.2 x2 m hm)

/-- The operation `∘` on the quotient A/I. -/
noncomputable def qomul (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    Quotient (idealSetoid B I hI) → Quotient (idealSetoid B I hI) →
      Quotient (idealSetoid B I hI) :=
  Quotient.lift
    (fun x => Quotient.lift (fun y => Quotient.mk _ (B.omul x y))
      (fun y1 y2 hy => Quotient.sound (omul_quot_wd2 B hI x hy)))
    (fun x1 x2 hx => funext (fun v => by
      induction v using Quotient.ind with
      | _ y => exact Quotient.sound (omul_quot_wd B hI hx y)))

theorem qomul_mk (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) (x y : A) :
    qomul B hI (Quotient.mk _ x) (Quotient.mk _ y) = Quotient.mk _ (B.omul x y) := rfl

theorem qmul_mk (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) (x y : A) :
    qmul B hI (Quotient.mk _ x) (Quotient.mk _ y) = Quotient.mk _ (x * y) := rfl

theorem qinv_mk (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) (x : A) :
    qinv B hI (Quotient.mk _ x) = Quotient.mk _ x⁻¹ := rfl

theorem qomul_assoc (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    (x y z : Quotient (idealSetoid B I hI)) :
    qomul B hI (qomul B hI x y) z = qomul B hI x (qomul B hI y z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c => rw [qomul_mk, qomul_mk, qomul_mk, qomul_mk, B.omul_assoc]

theorem qomul_oone_left (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    (x : Quotient (idealSetoid B I hI)) :
    qomul B hI (Quotient.mk _ B.oone) x = x := by
  induction x using Quotient.ind with
  | _ a => rw [qomul_mk, B.oone_omul]

theorem qomul_oone_right (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I)
    (x : Quotient (idealSetoid B I hI)) :
    qomul B hI x (Quotient.mk _ B.oone) = x := by
  induction x using Quotient.ind with
  | _ a => rw [qomul_mk, B.omul_oone]

/-- The `∘`-inverse is well defined on the quotient: it is the unique
two-sided inverse with respect to the associative quotient multiplication. -/
theorem qoinv_wd (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) {a a' : A}
    (h : (idealSetoid B I hI).r a a') :
    Quotient.mk (idealSetoid B I hI) (B.oinv a) = Quotient.mk _ (B.oinv a') := by
  have hmk : Quotient.mk (idealSetoid B I hI) a = Quotient.mk _ a' := Quotient.sound h
  have h1 : qomul B hI (Quotient.mk _ (B.oinv a)) (Quotient.mk _ a)
      = Quotient.mk _ B.oone := by
    rw [qomul_mk]
    exact congrArg _ (B.oinv_omul a)
  have h2 : qomul B hI (Quotient.mk _ a') (Quotient.mk _ (B.oinv a'))
      = Quotient.mk _ B.oone := by
    rw [qomul_mk]
    exact congrArg _ (B.omul_oinv a')
  calc Quotient.mk _ (B.oinv a)
      = qomul B hI (Quotient.mk _ (B.oinv a)) (Quotient.mk _ B.oone) :=
        (qomul_oone_right B hI _).symm
    _ = qomul B hI (Quotient.mk _ (B.oinv a))
          (qomul B hI (Quotient.mk _ a) (Quotient.mk _ (B.oinv a'))) := by rw [hmk, h2]
    _ = qomul B hI (qomul B hI (Quotient.mk _ (B.oinv a)) (Quotient.mk _ a))
          (Quotient.mk _ (B.oinv a')) := (qomul_assoc B hI _ _ _).symm
    _ = qomul B hI (Quotient.mk _ B.oone) (Quotient.mk _ (B.oinv a')) := by rw [h1]
    _ = Quotient.mk _ (B.oinv a') := qomul_oone_left B hI _

/-- The `∘`-inverse on the quotient A/I. -/
noncomputable def qoinv (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    Quotient (idealSetoid B I hI) → Quotient (idealSetoid B I hI) :=
  Quotient.lift (fun a => Quotient.mk _ (B.oinv a)) (fun a a' h => qoinv_wd B hI h)

theorem qoinv_mk (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) (x : A) :
    qoinv B hI (Quotient.mk _ x) = Quotient.mk _ (B.oinv x) := rfl

/-- The second group structure on the quotient A/I. -/
noncomputable def quotCG (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    CircGroup (Quotient (idealSetoid B I hI)) where
  omul := qomul B hI
  oone := Quotient.mk _ B.oone
  oinv := qoinv B hI
  omul_assoc := qomul_assoc B hI
  oone_omul := qomul_oone_left B hI
  omul_oone := qomul_oone_right B hI
  oinv_omul x := by
    induction x using Quotient.ind with
    | _ a =>
      show qomul B hI (qoinv B hI (Quotient.mk _ a)) (Quotient.mk _ a)
        = Quotient.mk _ B.oone
      rw [qoinv_mk, qomul_mk]
      exact congrArg _ (B.oinv_omul a)
  omul_oinv x := by
    induction x using Quotient.ind with
    | _ a =>
      show qomul B hI (Quotient.mk _ a) (qoinv B hI (Quotient.mk _ a))
        = Quotient.mk _ B.oone
      rw [qoinv_mk, qomul_mk]
      exact congrArg _ (B.omul_oinv a)

/-- The quotient A/I satisfies the brace identity. -/
theorem quotCG_brace (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    IsBraceOn (qmul B hI) (qinv B hI) (quotCG B hI) := by
  intro x y z
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        show qomul B hI (Quotient.mk _ a) (qmul B hI (Quotient.mk _ b) (Quotient.mk _ c))
          = qmul B hI
              (qmul B hI (qomul B hI (Quotient.mk _ a) (Quotient.mk _ b))
                (qinv B hI (Quotient.mk _ a)))
              (qomul B hI (Quotient.mk _ a) (Quotient.mk _ c))
        simp only [qmul_mk, qinv_mk, qomul_mk, B.compat a b c]

/-- The second group structure on an ideal, viewed as a subgroup of (A,∘). -/
noncomputable def subCG (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    CircGroup {x : A // x ∈ I} where
  omul p q := ⟨B.omul p.1 q.1, hI.2.1 p.1 q.1 p.2 q.2⟩
  oone := ⟨B.oone, hI.1⟩
  oinv p := ⟨B.oinv p.1, hI.2.2.1 p.1 p.2⟩
  omul_assoc p q r := Subtype.ext (B.omul_assoc p.1 q.1 r.1)
  oone_omul p := Subtype.ext (B.oone_omul p.1)
  omul_oone p := Subtype.ext (B.omul_oone p.1)
  oinv_omul p := Subtype.ext (B.oinv_omul p.1)
  omul_oinv p := Subtype.ext (B.omul_oinv p.1)

/-- The multiplicative structure on an ideal, restricted from A. -/
noncomputable def subMul (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    {x : A // x ∈ I} → {x : A // x ∈ I} → {x : A // x ∈ I} :=
  fun p q => ⟨p.1 * q.1, ideal_mul B hI p.2 q.2⟩

/-- Inversion in the multiplicative structure on an ideal. -/
noncomputable def subInv (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    {x : A // x ∈ I} → {x : A // x ∈ I} :=
  fun p => ⟨p.1⁻¹, ideal_inv B hI p.2⟩

/-- An ideal is itself a skew brace. -/
theorem subCG_brace (B : SkewLeftBrace A) {I : Set A} (hI : IdealStrong B I) :
    IsBraceOn (subMul B hI) (subInv B hI) (subCG B hI) := by
  intro p q r
  apply Subtype.ext
  show B.omul p.1 (q.1 * r.1) = B.omul p.1 q.1 * p.1⁻¹ * B.omul p.1 r.1
  exact B.compat p.1 q.1 r.1

/-- **Lemma 2.3** (lem:ideal): let `I` be an ideal of a skew left brace `A`.
Then (i) I is a normal subgroup of (A,·), (ii) a ∘ I = a I for all a,
and (iii) both `I` and `A/I` are skew braces. -/
noncomputable def claim_5 : Prop :=
  ∀ (A : Type u) [Group A] (B : SkewLeftBrace A) (I : Set A) (hI : IsIdeal B I),
    ((1 : A) ∈ I ∧
      (∀ x y : A, x ∈ I → y ∈ I → x * y ∈ I) ∧
      (∀ x : A, x ∈ I → x⁻¹ ∈ I) ∧
      (∀ a x : A, x ∈ I → a * x * a⁻¹ ∈ I)) ∧
    (∀ a : A, (∀ x : A, x ∈ I → ∃ y : A, y ∈ I ∧ B.omul a x = a * y) ∧
               (∀ x : A, x ∈ I → ∃ y : A, y ∈ I ∧ a * x = B.omul a y)) ∧
    IsBraceOn (subMul B (isIdealStrong B hI)) (subInv B (isIdealStrong B hI))
      (subCG B (isIdealStrong B hI)) ∧
    IsBraceOn (qmul B (isIdealStrong B hI)) (qinv B (isIdealStrong B hI))
      (quotCG B (isIdealStrong B hI))

/-! ## Theorem 3.1: the components of r_A -/

/-- The two components of r_A multiply (with respect to ∘) to a∘b. -/
theorem rho_omul (B : SkewLeftBrace A) (a b : A) :
    B.omul (rho1 B a b) (rho2 B a b) = B.omul a b := by
  show B.omul (rho1 B a b) (B.omul (B.oinv (rho1 B a b)) (B.omul a b))
      = B.omul a b
  rw [← B.omul_assoc, B.omul_oinv, B.oone_omul]

/-- Inverse of a product, in a `CircGroup`. -/
theorem oinv_omul_anti (C : CircGroup A) (x y : A) :
    C.oinv (C.omul x y) = C.omul (C.oinv y) (C.oinv x) := by
  exact (eq_oinv_of_omul_eq_oone C (C.omul (C.oinv y) (C.oinv x)) (C.omul x y) (by
    rw [C.omul_assoc, ← C.omul_assoc (C.oinv x) x y, C.oinv_omul, C.oone_omul, C.oinv_omul])).symm

/-- (a∘x)⁻¹ ∘ (a∘y) = x⁻¹ ∘ y. -/
theorem cancel_omul (C : CircGroup A) (a x y : A) :
    C.omul (C.oinv (C.omul a x)) (C.omul a y) = C.omul (C.oinv x) y := by
  rw [oinv_omul_anti, C.omul_assoc, ← C.omul_assoc (C.oinv a) a y, C.oinv_omul, C.oone_omul]

/-- (a∘x) ∘ (x⁻¹∘y) = a∘y. -/
theorem omul_cancel_mid (C : CircGroup A) (a x y : A) :
    C.omul (C.omul a x) (C.omul (C.oinv x) y) = C.omul a y := by
  rw [C.omul_assoc a x (C.omul (C.oinv x) y), ← C.omul_assoc x (C.oinv x) y,
    C.omul_oinv, C.oone_omul]

/-- The map `a ↦ λ_a` is a homomorphism for ∘. -/
theorem rho1_comp (B : SkewLeftBrace A) (a b c : A) :
    rho1 B (B.omul a b) c = rho1 B a (rho1 B b c) :=
  lamG_comp_of_brace B a b c

/-- λ_{rho2 a b}(c) = λ_{λ_a b}^{-1}(λ_{a∘b}(c)). -/
theorem rho2_lam (B : SkewLeftBrace A) (a b c : A) :
    rho1 B (rho2 B a b) c = lamInv B.toCircGroup (rho1 B a b) (rho1 B (B.omul a b) c) := by
  show lamG B.toCircGroup (B.omul (B.oinv (rho1 B a b)) (B.omul a b)) c = _
  rw [lamG_comp_of_brace, lamG_oinv_eq_lamInv]
  rfl

/-- λ_a(b∘c) = λ_a(b) ∘ λ_{rho2 a b}(c), as computed in the proof of Theorem 3.1. -/
theorem rho1_lam_mul (B : SkewLeftBrace A) (a b c : A) :
    rho1 B a (B.omul b c) = B.omul (rho1 B a b) (rho1 B (rho2 B a b) c) := by
  have h1 : rho1 B a (B.omul b c) = rho1 B a b * rho1 B (B.omul a b) c := by
    show lamG B.toCircGroup a (B.omul b c) = lamG B.toCircGroup a b * lamG B.toCircGroup (B.omul a b) c
    rw [← mul_lamG_eq B b c, lamG_mul_of_brace, lamG_comp_of_brace]
  have h2 : B.omul (rho1 B a b) (rho1 B (rho2 B a b) c) = rho1 B a b * rho1 B (B.omul a b) c := by
    rw [rho2_lam, ← mul_lamG_eq, lamInv_lam]
  rw [h1, h2]

/-- τ(a, b∘c) = τ(τ(a,b), c). -/
theorem rho2_comp (B : SkewLeftBrace A) (a b c : A) :
    rho2 B a (B.omul b c) = rho2 B (rho2 B a b) c := by
  show B.omul (B.oinv (rho1 B a (B.omul b c))) (B.omul a (B.omul b c))
      = B.omul (B.oinv (rho1 B (rho2 B a b) c)) (B.omul (rho2 B a b) c)
  rw [rho1_lam_mul, oinv_omul_anti]
  have hr : B.omul (rho2 B a b) c
      = B.omul (B.oinv (rho1 B a b)) (B.omul a (B.omul b c)) := by
    show B.omul (B.omul (B.oinv (rho1 B a b)) (B.omul a b)) c = _
    rw [B.omul_assoc, B.omul_assoc]
  rw [hr, B.omul_assoc]

/-- τ(a∘b, c) = τ(a, λ_b c) ∘ τ(b,c). -/
theorem rho2_comp2 (B : SkewLeftBrace A) (a b c : A) :
    rho2 B (B.omul a b) c = B.omul (rho2 B a (rho1 B b c)) (rho2 B b c) := by
  have hL : rho2 B (B.omul a b) c
      = B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (B.omul b c)) := by
    show B.omul (B.oinv (rho1 B (B.omul a b) c)) (B.omul (B.omul a b) c)
        = B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (B.omul b c))
    rw [rho1_comp, B.omul_assoc]
  have hR : B.omul (rho2 B a (rho1 B b c)) (rho2 B b c)
      = B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (B.omul b c)) := by
    show B.omul (B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (rho1 B b c)))
        (B.omul (B.oinv (rho1 B b c)) (B.omul b c))
        = B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (B.omul b c))
    rw [B.omul_assoc (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (rho1 B b c))
      (B.omul (B.oinv (rho1 B b c)) (B.omul b c)), omul_cancel_mid]
  rw [hL, hR]

/-- First component of the Yang–Baxter relation. -/
theorem ybe1 (B : SkewLeftBrace A) (a b c : A) :
    rho1 B (rho1 B a b) (rho1 B (rho2 B a b) c) = rho1 B a (rho1 B b c) := by
  show lamG B.toCircGroup (rho1 B a b) (lamG B.toCircGroup (rho2 B a b) c)
      = lamG B.toCircGroup a (lamG B.toCircGroup b c)
  rw [← lamG_comp_of_brace B (rho1 B a b) (rho2 B a b) c, rho_omul B a b,
    lamG_comp_of_brace B a b c]

/-- Third component of the Yang–Baxter relation. -/
theorem ybe3 (B : SkewLeftBrace A) (a b c : A) :
    rho2 B (rho2 B a b) c = rho2 B (rho2 B a (rho1 B b c)) (rho2 B b c) := by
  rw [← rho2_comp B a b c, ← rho_omul B b c, rho2_comp B a (rho1 B b c) (rho2 B b c)]

/-- λ_c(c⁻¹∘y) = c⁻¹ y. -/
theorem lamG_oinv_mul (B : SkewLeftBrace A) (c y : A) :
    lamG B.toCircGroup c (B.omul (B.oinv c) y) = c⁻¹ * y := by
  show c⁻¹ * B.omul c (B.omul (B.oinv c) y) = c⁻¹ * y
  rw [← B.omul_assoc c (B.oinv c) y, B.omul_oinv, B.oone_omul]

/-- Second component of the Yang–Baxter relation. -/
theorem ybe2 (B : SkewLeftBrace A) (a b c : A) :
    rho2 B (rho1 B a b) (rho1 B (rho2 B a b) c)
      = rho1 B (rho2 B a (rho1 B b c)) (rho2 B b c) := by
  have hT : rho1 B a (B.omul b c)
      = B.omul (B.omul a (B.omul b c)) (B.oinv (rho2 B a (B.omul b c))) := by
    calc rho1 B a (B.omul b c)
        = B.omul (B.omul (rho1 B a (B.omul b c)) (rho2 B a (B.omul b c)))
            (B.oinv (rho2 B a (B.omul b c))) := by
          rw [B.omul_assoc, B.omul_oinv, B.omul_oone]
      _ = B.omul (B.omul a (B.omul b c)) (B.oinv (rho2 B a (B.omul b c))) := by
          rw [rho_omul]
  have hS : B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (rho1 B b c))
      = rho2 B a (rho1 B b c) := by
    rw [← rho_omul B a (rho1 B b c), ← B.omul_assoc, B.oinv_omul, B.oone_omul]
  have hmid : B.omul (B.oinv (rho1 B a (rho1 B b c))) (B.omul a (B.omul b c))
      = rho2 B (B.omul a b) c := by
    rw [rho2_comp2 B a b c, ← hS, ← rho_omul B b c]
    simp only [B.omul_assoc]
  have h2 : B.omul (rho1 B a b) (rho1 B (rho2 B a b) c) = rho1 B a (B.omul b c) := by
    rw [rho1_lam_mul B a b c]
  have hleft : rho2 B (rho1 B a b) (rho1 B (rho2 B a b) c)
      = B.omul (rho2 B (B.omul a b) c) (B.oinv (rho2 B a (B.omul b c))) := by
    show B.omul (B.oinv (rho1 B (rho1 B a b) (rho1 B (rho2 B a b) c)))
        (B.omul (rho1 B a b) (rho1 B (rho2 B a b) c)) = _
    rw [ybe1, h2, hT, ← B.omul_assoc (B.oinv (rho1 B a (rho1 B b c)))
      (B.omul a (B.omul b c)) (B.oinv (rho2 B a (B.omul b c))), hmid]
  have hW : rho2 B (rho2 B a (rho1 B b c)) (rho2 B b c) = rho2 B a (B.omul b c) := by
    rw [← ybe3 B a b c, rho2_comp B a b c]
  have hright : rho1 B (rho2 B a (rho1 B b c)) (rho2 B b c)
      = B.omul (rho2 B (B.omul a b) c) (B.oinv (rho2 B a (B.omul b c))) := by
    have key : B.omul (rho1 B (rho2 B a (rho1 B b c)) (rho2 B b c))
        (rho2 B a (B.omul b c)) = rho2 B (B.omul a b) c := by
      rw [← hW, rho_omul B (rho2 B a (rho1 B b c)) (rho2 B b c), ← rho2_comp2 B a b c]
    calc rho1 B (rho2 B a (rho1 B b c)) (rho2 B b c)
        = B.omul (B.omul (rho1 B (rho2 B a (rho1 B b c)) (rho2 B b c))
            (rho2 B a (B.omul b c))) (B.oinv (rho2 B a (B.omul b c))) := by
          rw [B.omul_assoc, B.omul_oinv, B.omul_oone]
      _ = B.omul (rho2 B (B.omul a b) c) (B.oinv (rho2 B a (B.omul b c))) := by
          rw [key]
  rw [hleft, hright]

/-- **Theorem 3.1**, Yang–Baxter part. -/
theorem ybe (B : SkewLeftBrace A) (t : A × A × A) :
    r12map B (r23map B (r12map B t)) = r23map B (r12map B (r23map B t)) := by
  obtain ⟨a, b, c⟩ := t
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact ybe1 B a b c
  · exact ybe2 B a b c
  · exact ybe3 B a b c

/-- r_A is injective. -/
theorem rho_inj (B : SkewLeftBrace A) : Function.Injective (rho B) := by
  intro p q h
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  have h1 : lamG B.toCircGroup a b = lamG B.toCircGroup a' b' := congrArg Prod.fst h
  have h2 : rho2 B a b = rho2 B a' b' := congrArg Prod.snd h
  have h3 : B.omul a b = B.omul a' b' := by
    rw [← rho_omul B a b, ← rho_omul B a' b']
    show B.omul (lamG B.toCircGroup a b) (rho2 B a b)
        = B.omul (lamG B.toCircGroup a' b') (rho2 B a' b')
    rw [h1, h2]
  have h4 : a = a' := by
    have h5 : a * lamG B.toCircGroup a b = a' * lamG B.toCircGroup a b := by
      rw [mul_lamG_eq B a b, h1, mul_lamG_eq B a' b']
      exact h3
    exact mul_right_cancel h5
  have h5 : b = b' := by
    rw [h4] at h1
    exact lamG_inj B.toCircGroup a' h1
  rw [h4, h5]

/-- r_A is surjective: the preimage of (x,y) is ((x∘y)·x⁻¹, λ⁻¹_{...}(x)). -/
theorem rho_surj (B : SkewLeftBrace A) : Function.Surjective (rho B) := by
  rintro ⟨x, y⟩
  refine ⟨(B.omul x y * x⁻¹, lamInv B.toCircGroup (B.omul x y * x⁻¹) x), ?_⟩
  have ha : B.omul x y * x⁻¹ * x = B.omul x y := by
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have h1 : rho1 B (B.omul x y * x⁻¹) (lamInv B.toCircGroup (B.omul x y * x⁻¹) x) = x := by
    show lamG B.toCircGroup (B.omul x y * x⁻¹)
      (lamInv B.toCircGroup (B.omul x y * x⁻¹) x) = x
    rw [lamInv_lam]
  have hb : B.omul (B.omul x y * x⁻¹) (lamInv B.toCircGroup (B.omul x y * x⁻¹) x)
      = B.omul x y := by
    rw [← mul_lamG_eq B (B.omul x y * x⁻¹) (lamInv B.toCircGroup (B.omul x y * x⁻¹) x),
      lamInv_lam, ha]
  have h2 : rho2 B (B.omul x y * x⁻¹) (lamInv B.toCircGroup (B.omul x y * x⁻¹) x) = y := by
    show B.omul (B.oinv (rho1 B (B.omul x y * x⁻¹)
        (lamInv B.toCircGroup (B.omul x y * x⁻¹) x)))
      (B.omul (B.omul x y * x⁻¹) (lamInv B.toCircGroup (B.omul x y * x⁻¹) x)) = y
    rw [h1, hb, ← B.omul_assoc, B.oinv_omul, B.oone_omul]
  exact Prod.ext h1 h2

/-- λ_a is bijective, hence the first component is non-degenerate. -/
theorem sigma_bij (B : SkewLeftBrace A) (a : A) :
    Function.Bijective (fun b : A => (rho B (a, b)).1) :=
  ⟨lamG_inj B.toCircGroup a, lamG_surj B.toCircGroup a⟩

/-- τ(a, 1) = a. -/
theorem rho2_oone (B : SkewLeftBrace A) (a : A) : rho2 B a B.oone = a := by
  have h1 : rho1 B a B.oone = B.oone := by
    show a⁻¹ * B.omul a B.oone = B.oone
    rw [B.omul_oone, inv_mul_cancel, oone_eq_one_of_brace B.toCircGroup B.compat]
  show B.omul (B.oinv (rho1 B a B.oone)) (B.omul a B.oone) = a
  rw [h1, B.omul_oone, oinv_oone, B.oone_omul]

theorem rho2_comp_oinv (B : SkewLeftBrace A) (a b : A) :
    rho2 B (rho2 B a b) (B.oinv b) = a := by
  rw [← rho2_comp B a b (B.oinv b), B.omul_oinv, rho2_oone]

/-- The second component is non-degenerate. -/
theorem tau_bij (B : SkewLeftBrace A) (b : A) :
    Function.Bijective (fun a : A => (rho B (a, b)).2) := by
  constructor
  · intro a a' h
    have h' : rho2 B a b = rho2 B a' b := h
    have hh := congrArg (fun z : A => rho2 B z (B.oinv b)) h'
    rwa [rho2_comp_oinv, rho2_comp_oinv] at hh
  · intro y
    refine ⟨rho2 B y (B.oinv b), ?_⟩
    show rho2 B (rho2 B y (B.oinv b)) b = y
    calc rho2 B (rho2 B y (B.oinv b)) b
        = rho2 B (rho2 B y (B.oinv b)) (B.oinv (B.oinv b)) :=
          congrArg (fun z => rho2 B (rho2 B y (B.oinv b)) z) (oinv_oinv B.toCircGroup b).symm
      _ = y := rho2_comp_oinv B y (B.oinv b)

/-- The first component of r_A applied twice. -/
theorem rho_rho1 (B : SkewLeftBrace A) (a b : A) :
    rho1 B (rho1 B a b) (rho2 B a b) = (rho1 B a b)⁻¹ * B.omul a b := by
  show lamG B.toCircGroup (rho1 B a b) (B.omul (B.oinv (rho1 B a b)) (B.omul a b))
      = (rho1 B a b)⁻¹ * B.omul a b
  rw [lamG_oinv_mul]

theorem rho_rho_apply (B : SkewLeftBrace A) (a b : A) :
    rho B (rho B (a, b))
      = (rho1 B (rho1 B a b) (rho2 B a b), rho2 B (rho1 B a b) (rho2 B a b)) := rfl

/-- **Theorem 3.1**, involutivity part. -/
theorem rho_invol_iff (B : SkewLeftBrace A) :
    (∀ a b : A, a * b = b * a) ↔ (∀ p : A × A, rho B (rho B p) = p) := by
  constructor
  · rintro h ⟨a, b⟩
    have h1 : rho1 B (rho1 B a b) (rho2 B a b) = a := by
      have e : lamG B.toCircGroup (lamG B.toCircGroup a b) (rho2 B a b)
          = (lamG B.toCircGroup a b)⁻¹ * B.omul a b := rho_rho1 B a b
      show lamG B.toCircGroup (lamG B.toCircGroup a b) (rho2 B a b) = a
      rw [e, ← mul_lamG_eq B a b, h a (lamG B.toCircGroup a b), ← mul_assoc,
        inv_mul_cancel, one_mul]
    have h2 : rho2 B (rho1 B a b) (rho2 B a b) = b := by
      show B.omul (B.oinv (rho1 B (rho1 B a b) (rho2 B a b)))
        (B.omul (rho1 B a b) (rho2 B a b)) = b
      rw [h1, rho_omul, ← B.omul_assoc, B.oinv_omul, B.oone_omul]
    exact Prod.ext h1 h2
  · intro h a b
    have hcomm : ∀ x y : A, x * lamG B.toCircGroup x y = lamG B.toCircGroup x y * x := by
      intro x y
      have h1 : rho1 B (rho1 B x y) (rho2 B x y) = x := congrArg Prod.fst (h (x, y))
      have h1' : (rho1 B x y)⁻¹ * B.omul x y = x := by
        rw [← rho_rho1 B x y]
        exact h1
      have h2 : B.omul x y = rho1 B x y * x := by
        have h3 := congrArg (fun z => rho1 B x y * z) h1'
        rwa [← mul_assoc, mul_inv_cancel, one_mul] at h3
      rw [mul_lamG_eq B x y]
      exact h2
    have h4 := hcomm a (lamInv B.toCircGroup a b)
    rwa [lamInv_lam] at h4

/-! ## Corollary 3.10: the structure group modulo its socle -/

/-- **Corollary 3.10**: for a finite non-degenerate solution the enveloping group
modulo its socle is a finite skew left brace. -/
def claim_11 : Prop :=
  ∀ (X : Type u), IsFiniteType X → ∀ (r : X × X → X × X), IsNDSolution r →
    ∀ (Br : SkewLeftBrace (EnvelopingGroup r)),
      rhoCompatible r (EnvelopingGroup r) Br (envIota r) →
      let hI : IdealStrong Br (Soc Br) := isIdealStrong Br (soc_ideal Br)
      IsFiniteType (Quotient (idealSetoid Br (Soc Br) hI)) ∧
      IsBraceOn (qmul Br hI) (qinv Br hI) (quotCG Br hI)

end Audit.A4010
