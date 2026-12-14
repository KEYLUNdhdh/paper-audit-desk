import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491

open scoped BigOperators
open Classical

/-- Pontryagin dual of a finite abelian group, written additively as in Section 2. -/
abbrev DualGroup (G : Type*) [AddCommGroup G] := Additive (AddChar G Circle)

/-- Evaluation of a dual character γ ∈ Ĝ at x ∈ G as a complex number on the unit circle. -/
def evalChar {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) : ℂ :=
  ((Additive.toMul γ x : Circle) : ℂ)

private lemma dual_finite (G : Type*) [AddCommGroup G] [Fintype G] :
    Finite (DualGroup G) := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  let R := { z : ℂ // z ^ Fintype.card G = 1 }
  have hR_fin : Finite R := by
    have hpoly_ne : (Polynomial.X ^ Fintype.card G - Polynomial.C 1 : Polynomial ℂ) ≠ 0 := by
      intro h
      have hdeg := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : { z : ℂ | z ^ Fintype.card G = 1 } ⊆
        ((Polynomial.X ^ Fintype.card G - Polynomial.C 1 : Polynomial ℂ).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      exact sub_eq_zero.mpr hz
    exact Set.Finite.to_subtype (Set.Finite.subset (Finset.finite_toSet _) hsub)
  let Φ : DualGroup G → (G → R) := fun γ x =>
    ⟨evalChar γ x, by
      simp only [evalChar]
      have hpow : ∀ (z : Circle) (k : ℕ), ((z : ℂ) ^ k) = ((z ^ k : Circle) : ℂ) := by
        intro z k
        induction k with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ, ih]; rfl
      rw [hpow, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
      rfl⟩
  have hΦ_inj : Function.Injective Φ := by
    intro γ₁ γ₂ h
    apply Additive.toMul.injective
    ext x
    have hx := congrArg (fun f => (f x).val) h
    exact hx
  exact Finite.of_injective Φ hΦ_inj

/-- Noncomputable Fintype instance on DualGroup G for finite abelian groups G. -/
noncomputable def dualFintype (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype (DualGroup G) :=
  @Fintype.ofFinite _ (dual_finite G)

open Classical in
noncomputable def ESharp (G : Type*) [AddCommGroup G] [Fintype G] (t₁ t₂ : ℕ)
    (ω : DualGroup G → ℝ) (Γ : Finset (DualGroup G)) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  if t₁ = 0 ∧ t₂ = 0 then 1
  else
    ∑ Δ₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₁,
      ∑ Δ₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₂,
        if Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ then
          ∏ γ ∈ Δ₁ ∪ Δ₂, ω γ
        else 0

open Classical in
def IsGammaDissociated {G : Type*} [AddCommGroup G]
    (Γ Δ : Finset (DualGroup G)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ lam : DualGroup G,
    ((Δ.powerset ×ˢ Δ.powerset).filter (fun p =>
      Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
      (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam))).card ≤ 2 ^ k

/-- S has Γ-dimension d (Section 2). -/
def HasGammaDim {G : Type*} [AddCommGroup G]
    (Γ S : Finset (DualGroup G)) (d : ℕ) : Prop :=
  (∃ S₀ ⊆ S, IsGammaDissociated Γ S₀ ∧ S₀.card = d) ∧
  (∀ T ⊆ S, IsGammaDissociated Γ T → T.card ≤ d)

/-- L^1 norm on G with respect to counting measure (Section 2). -/
noncomputable def l1Norm (G : Type*) [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖

/-- L^p norm on G with respect to counting measure (Section 2). -/
noncomputable def lpNorm (G : Type*) [Fintype G] (p : ℝ) (f : G → ℂ) : ℝ :=
  (∑ x : G, ‖f x‖ ^ p) ^ (1 / p)

/-- L^1 norm on Ĝ with respect to counting measure (Section 2). -/
noncomputable def l1NormDual (G : Type*) [AddCommGroup G] [Fintype G]
    (ω : DualGroup G → ℝ) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  ∑ γ : DualGroup G, |ω γ|

/-- Fourier transform f̂(γ) = ∑_x f(x) γ(x) (Section 2). -/
noncomputable def fourierTransform (G : Type*) [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (γ : DualGroup G) : ℂ :=
  ∑ x : G, f x * evalChar γ x

open Classical in
noncomputable def DeltaEtaSet (G : Type*) [AddCommGroup G] [Fintype G]
    (ε : ℝ) (B : Finset G) : Finset (DualGroup G) :=
  letI : Fintype (DualGroup G) := dualFintype G
  let fB : G → ℂ := fun x => if x ∈ B then 1 else 0
  Finset.univ.filter (fun γ : DualGroup G => ε * l1Norm G fB ≤ ‖fourierTransform G fB γ‖)

open Classical in
noncomputable def E2m (G : Type*) [AddCommGroup G] [Fintype G]
    (m : ℕ) (ω : DualGroup G → ℝ) (Γ : Finset (DualGroup G)) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  ∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
    if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
      (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j))
    else 0

/-- Scalar action of F on DualGroup A via (a • γ)(x) = γ(a • x) (Section 6). -/
noncomputable def dualSMul (F A : Type*) [Field F] [AddCommGroup A] [Module F A]
    (a : F) (γ : DualGroup A) : DualGroup A :=
  Additive.ofMul
    { toFun := fun x => Additive.toMul γ (a • x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [smul_add, AddChar.map_add_eq_mul] }

/-- F-module structure on DualGroup A (Section 6). -/
noncomputable def dualModule (F A : Type*) [Field F] [AddCommGroup A] [Module F A] :
    Module F (DualGroup A) where
  smul := dualSMul F A
  one_smul := fun γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((1 : F) • x) : Circle) : ℂ) = ((Additive.toMul γ x : Circle) : ℂ)
    rw [one_smul]
  mul_smul := fun a b γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((a * b) • x) : Circle) : ℂ) =
      ((Additive.toMul γ (b • (a • x)) : Circle) : ℂ)
    rw [mul_comm a b, mul_smul]
  smul_zero := fun a => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul (0 : DualGroup A) (a • x) : Circle) : ℂ) =
      ((Additive.toMul (0 : DualGroup A) x : Circle) : ℂ)
    simp
  smul_add := fun a γ₁ γ₂ => by
    apply Additive.toMul.injective
    ext x
    rfl
  add_smul := fun a b γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((a + b) • x) : Circle) : ℂ) =
      ((Additive.toMul γ (a • x) * Additive.toMul γ (b • x) : Circle) : ℂ)
    rw [add_smul, AddChar.map_add_eq_mul]
  zero_smul := fun γ => by
    apply Additive.toMul.injective
    ext x
    change ((Additive.toMul γ ((0 : F) • x) : Circle) : ℂ) =
      ((Additive.toMul (0 : DualGroup A) x : Circle) : ℂ)
    simp

/-- Bohr space B(Γ) = {x ∈ A | ∀ γ ∈ Γ, γ(x) = 1} (Section 6). -/
def bohrSpace {A : Type*} [AddCommGroup A] (Γ : Set (DualGroup A)) : Set A :=
  { x : A | ∀ γ ∈ Γ, evalChar γ x = 1 }

/-- Frequency set [B] = {γ ∈ Ĝ | ∀ x ∈ B, γ(x) = 1} (Section 6). -/
def freqSet {A : Type*} [AddCommGroup A] (B : Set A) : Set (DualGroup A) :=
  { γ : DualGroup A | ∀ x ∈ B, evalChar γ x = 1 }

/-- Bohr set B_ρ(Γ) in ZMod N (Section 7). -/
def bohrSetZMod {N : ℕ} (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) : Set (ZMod N) :=
  { n : ZMod N | ∀ γ ∈ Γ, ‖evalChar γ n - 1‖ < ρ γ }

/-- Lemma 3.1. -/
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (Γ S : Finset (DualGroup G)) (d k m t₁ t₂ : ℕ),
    HasGammaDim Γ S d →
    d + k = S.card →
    t₁ ≤ m → t₂ ≤ m →
      ESharp G t₁ t₂ (fun γ => if γ ∈ S then (1 : ℝ) else 0) Γ ≤ (4 : ℝ) ^ (k + m)

/-- Lemma 4.1 (as printed, with f : B → ℂ and ω supported on Ĝ instead of Δ_η(f)). -/
def claim_2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (ε η : ℝ), 0 ≤ ε → ε ≤ 1 → 0 ≤ η → η ≤ 1 →
  ∀ (B : Finset G) (f : B → ℂ),
  ∀ (ω : DualGroup G → ℝ), (∀ γ, 0 ≤ ω γ) →
  ∀ (m : ℕ), 1 ≤ m →
    E2m G m ω (DeltaEtaSet G ε B) ≥
      (l1NormDual G ω) ^ (2 * m) *
        ((η * (l1Norm B f / (lpNorm B ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) f *
          ((B.card : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))))))) ^ (2 * m) - ε)

/-- Lemma 6.1 (as printed, claiming every Bohr space over F_q is an F_q-subspace). -/
def claim_3 : Prop :=
  ∀ (q n : ℕ), Odd q → IsPrimePow q → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
  ∀ (p : Polynomial F), Irreducible p → p.natDegree = n →
    let A := Polynomial F ⧸ Ideal.span {p}
    letI : Module F (DualGroup A) := dualModule F A
    (∀ Γ : Set (DualGroup A), ∃ V : Submodule F A, (V : Set A) = bohrSpace Γ) ∧
    (∀ V : Submodule F A, ∃ Γ : Set (DualGroup A), (V : Set A) = bohrSpace Γ) ∧
    (∀ Γ : Set (DualGroup A),
      ∃ W : Submodule F (DualGroup A),
        (W : Set (DualGroup A)) = freqSet (bohrSpace Γ) ∧
        (Nat.card (bohrSpace Γ) : ℝ) = (q : ℝ) ^ (-(Module.finrank F W : ℤ)) * ((q : ℝ) ^ n))

/-- Lemma 7.3. -/
def claim_4 : Prop :=
  ∀ (N : ℕ), Nat.Prime N →
  ∀ (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ),
    (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
  ∀ (c : (ZMod N)ˣ),
    ∃ (Γ' : Finset (DualGroup (ZMod N))) (ρ' : DualGroup (ZMod N) → ℝ),
      (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
      Γ'.card = Γ.card ∧
      bohrSetZMod Γ' ρ' = ((c : ZMod N) * ·) '' bohrSetZMod Γ ρ ∧
      ∀ (lam : ℝ), 0 < lam →
        ((c : ZMod N) * ·) '' bohrSetZMod Γ (fun γ => lam * ρ γ) =
        bohrSetZMod Γ' (fun γ => lam * ρ' γ)

-- ============================================================
-- Additional Shared Definitions for Remaining Claims (5..24)
-- ============================================================

/-- Symmetry of a finite subset of an additive abelian group. -/
def IsSymmetric {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ x ∈ S, -x ∈ S

/-- ε-control of a character set Γ by a set B ⊂ G (Section 2). -/
def HasControl {G : Type*} [AddCommGroup G] (B : Finset G)
    (Γ : Finset (DualGroup G)) (ε : ℝ) : Prop :=
  ∀ x ∈ B, ∀ γ ∈ Γ, ‖(1 : ℂ) - evalChar γ x‖ ≤ ε

/-- Signed span ⟨Λ⟩ = { ∑_{λ ∈ Λ} ε_λ λ : ε_λ ∈ {-1, 0, 1} } (Section 2). -/
def spanSigned {G : Type*} [AddCommGroup G] (Λ : Finset (DualGroup G)) : Set (DualGroup G) :=
  { x | ∃ c : DualGroup G → ℤ,
      (∀ l ∈ Λ, c l = -1 ∨ c l = 0 ∨ c l = 1) ∧ x = ∑ l ∈ Λ, c l • l }

/-- S is d-covered by Γ: ∃ Λ with |Λ| ≤ d and S ⊂ Γ - Γ + ⟨Λ⟩ (Section 2). -/
def IsCoveredBy {G : Type*} [AddCommGroup G] (d : ℝ)
    (Γ S : Finset (DualGroup G)) : Prop :=
  ∃ Λ : Finset (DualGroup G), (Λ.card : ℝ) ≤ d ∧
    ∀ s ∈ S, ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, ∃ u ∈ spanSigned Λ, s = g₁ - g₂ + u

/-- S is d-covered: ∃ Λ with |Λ| ≤ d and S ⊂ ⟨Λ⟩ (Section 1). -/
def IsCovered {G : Type*} [AddCommGroup G] (d : ℝ) (S : Finset (DualGroup G)) : Prop :=
  ∃ Λ : Finset (DualGroup G), (Λ.card : ℝ) ≤ d ∧ ∀ s ∈ S, s ∈ spanSigned Λ

/-- Shorthand L(δ) = 2 + ⌈log(1 / δ)⌉ (Section 2). -/
noncomputable def calL (δ : ℝ) : ℝ :=
  2 + (⌈Real.log (1 / δ)⌉ : ℝ)

/-- L^2 norm on Ĝ with respect to counting measure (Section 2). -/
noncomputable def l2NormDual (G : Type*) [AddCommGroup G] [Fintype G]
    (ω : DualGroup G → ℝ) : ℝ :=
  letI : Fintype (DualGroup G) := dualFintype G
  Real.sqrt (∑ γ : DualGroup G, (ω γ) ^ 2)

/-- L^∞ norm on a finite set (Section 2). -/
noncomputable def linfNorm (G : Type*) [Fintype G] (f : G → ℂ) : ℝ :=
  ⨆ x : G, ‖f x‖

/-- Extend a function f : B → ℂ by zero outside B. -/
noncomputable def extendZero {G : Type*} (B : Finset G) (f : B → ℂ) (x : G) : ℂ :=
  if hx : x ∈ B then f ⟨x, hx⟩ else 0

/-- Large spectrum Δ_η(f) = { γ ∈ Ĝ : |f̂(γ)| ≥ η ‖f‖₁ } (Section 2). -/
noncomputable def DeltaEtaFun (G : Type*) [AddCommGroup G] [Fintype G]
    (η : ℝ) (f : G → ℂ) : Finset (DualGroup G) :=
  letI : Fintype (DualGroup G) := dualFintype G
  Finset.univ.filter (fun γ : DualGroup G => η * l1Norm G f ≤ ‖fourierTransform G f γ‖)

/-- Convolution (f * g)(x) = ∑_{y ∈ G} f(x - y) g(y) (Section 5). -/
def convFun (G : Type*) [AddCommGroup G] [Fintype G] (f g : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f (x - y) * g y

/-- Characteristic function of a finite subset as G → ℂ. -/
noncomputable def indFun {G : Type*} (S : Finset G) (x : G) : ℂ :=
  if x ∈ S then 1 else 0

/-- Sumset A + B of two finite subsets. -/
noncomputable def sumset2 {G : Type*} [AddCommGroup G] (A B : Finset G) : Finset G :=
  Finset.image₂ (· + ·) A B

/-- Inner product ⟨f, g⟩ = ∑_x f(x) conj(g(x)) (Section 2). -/
def innerCount (G : Type*) [Fintype G] (f g : G → ℂ) : ℂ :=
  ∑ x : G, f x * star (g x)

/-- Rank of a Bohr space B ⊂ A_N via the F_q-dimension of the span of [B] (Section 6). -/
noncomputable def bohrRank (F A : Type*) [Field F] [AddCommGroup A] [Module F A]
    (B : Set A) : ℕ :=
  letI : Module F (DualGroup A) := dualModule F A
  Module.finrank F (Submodule.span F (freqSet B))

/-- Finite-set version of a Bohr set in ZMod N (Section 7). -/
noncomputable def bohrSetZModFin {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) : Finset (ZMod N) :=
  Finset.univ.filter (fun n : ZMod N => ∀ γ ∈ Γ, ‖evalChar γ n - 1‖ < ρ γ)

/-- Regularity of a Bohr set B_ρ(Γ) in ZMod N (Section 7). -/
def IsRegularBohr {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ →
    |((bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ)).card : ℝ) -
      ((bohrSetZModFin Γ ρ).card : ℝ)| ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * |κ| * ((bohrSetZModFin Γ ρ).card : ℝ)

/-- Width meet ρ ∧ ρ' on Γ ∪ Γ' (Section 7). -/
noncomputable def rhoMeet {N : ℕ} (Γ Γ' : Finset (DualGroup (ZMod N)))
    (ρ ρ' : DualGroup (ZMod N) → ℝ) (γ : DualGroup (ZMod N)) : ℝ :=
  if γ ∈ Γ then (if γ ∈ Γ' then min (ρ γ) (ρ' γ) else ρ γ) else ρ' γ

/-- Solution count Υ_c(A) = #{(x₁,x₂,x₃) ∈ A³ : c₁ x₁ + c₂ x₂ + c₃ x₃ = 0}. -/
noncomputable def upsilonCount {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) (A : Finset R) : ℝ :=
  ∑ x₁ ∈ A, ∑ x₂ ∈ A, ∑ x₃ ∈ A, if c₁ * x₁ + c₂ * x₂ + c₃ * x₃ = 0 then (1 : ℝ) else 0

/-- Lemma 3.3 (as printed, without requiring Γ nonempty). -/
def claim_5 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (Γ Δ : Finset (DualGroup G)) (r : ℕ),
    IsSymmetric Γ →
    HasGammaDim Γ Δ r →
    letI : Fintype (DualGroup G) := dualFintype G
    ∃ (Λ₀ Λ₁ : Finset (DualGroup G)),
      Disjoint Λ₀ Λ₁ ∧
      Λ₀ ∪ Λ₁ = Finset.univ ∧
      IsCoveredBy (2 * (r : ℝ)) Γ Λ₀ ∧
      ∀ γ ∈ Λ₁, HasGammaDim Γ (insert γ Δ) (r + 1)

/-- Lemma 5.3 (as printed, without excluding ε = 0). -/
def claim_6 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (B B' : Finset G) (c ε : ℝ),
    0 < c → 0 ≤ ε → ε ≤ 1 →
    ((sumset2 B B' \ B).card : ℝ) ≤ c * ε * (B.card : ℝ) →
    HasControl B' (DeltaEtaSet G ε B) (2 * c)

/-- Theorem 5.1 (as printed, with τ = ‖f‖₁ / |B| instead of ‖f‖₁ / |B'|). -/
def claim_7 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (B B' A : Finset G), B.Nonempty → B'.Nonempty → A.Nonempty → A ⊆ B →
  ∀ (f : B' → ℝ), (∀ x : B', -1 ≤ f x ∧ f x ≤ 1) → (∃ x : B', f x ≠ 0) →
  ∀ (ν : ℝ), 0 < ν →
    let α : ℝ := (A.card : ℝ) / (B.card : ℝ)
    let fExt : G → ℂ := extendZero B' (fun x => (f x : ℂ))
    let τ : ℝ := l1Norm G fExt / (B.card : ℝ)
    let Abal : G → ℂ := fun x => indFun A x - (α : ℂ) * indFun B x
    letI : Fintype (DualGroup G) := dualFintype G
    (∑ γ : DualGroup G, ‖fourierTransform G fExt γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) =
      ν * α * l1Norm G fExt * (A.card : ℝ) * (Fintype.card G : ℝ) →
    ∃ Λ : Finset (DualGroup G),
      (Λ.card : ℝ) ≤ (2 : ℝ) ^ 16 * calL τ * (ν * α)⁻¹ ∧
      ∀ B'' : Finset G,
        IsSymmetric B'' →
        HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) →
        ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(17 : ℤ)) * ν * α * (B.card : ℝ) →
        ((sumset2 B'' B' \ B').card : ℝ) ≤
          (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 4 * calL τ * calL (ν * α))) * (B'.card : ℝ) →
        ∃ x : G,
          (((A.image (· - x)) ∩ B'').card : ℝ) ≥ (1 + (2 : ℝ) ^ (-(16 : ℤ)) * ν) * α * (B''.card : ℝ)

/-- Lemma 7.2 (as printed: Part 1 has ρ'(γ)/4 instead of 2π-adjusted factor, Part 2 has λ^{O(d)}). -/
def claim_8 : Prop :=
  (∀ (N : ℕ) [NeZero N], Nat.Prime N →
    ∀ (Γ Γ' : Finset (DualGroup (ZMod N))) (ρ ρ' : DualGroup (ZMod N) → ℝ),
      (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
      (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) →
      ((bohrSetZModFin (Γ ∪ Γ') (rhoMeet Γ Γ' ρ ρ')).card : ℝ) ≥
        (∏ γ ∈ Γ', ρ' γ / 4) * ((bohrSetZModFin Γ ρ).card : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N], Nat.Prime N →
      ∀ (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ),
        (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
        ∀ (lam : ℝ), 0 < lam → lam ≤ 1 →
          ((bohrSetZModFin Γ (fun γ => lam * ρ γ)).card : ℝ) ≥
            lam ^ (C * (Γ.card : ℝ)) * ((bohrSetZModFin Γ ρ).card : ℝ))

/-- Corollary 6.1. -/
def claim_9 : Prop :=
  ∀ (q n : ℕ), Odd q → IsPrimePow q → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
  ∀ (p : Polynomial F), Irreducible p → p.natDegree = n →
    let A := Polynomial F ⧸ Ideal.span {p}
    ∀ (Γ : Set (DualGroup A)) (c : A), c ≠ 0 →
      (∃ Γ' : Set (DualGroup A), (c * ·) '' bohrSpace Γ = bohrSpace Γ') ∧
      bohrRank F A ((c * ·) '' bohrSpace Γ) = bohrRank F A (bohrSpace Γ)

/-- Lemma 5.1 (as printed, with |B̂'(γ)| ≥ 2^{-1} |B|). -/
def claim_10 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (B B' : Finset G) (Γ : Finset (DualGroup G)),
    B.Nonempty →
  ∀ (f : B → ℝ), (∀ x : B, 0 ≤ f x ∧ f x ≤ 1) →
  ∀ (ν : ℝ),
    let fExt : G → ℂ := extendZero B (fun x => (f x : ℂ))
    let α : ℝ := l1Norm G fExt / (B.card : ℝ)
    let fBal : G → ℂ := fun x => fExt x - (α : ℂ) * indFun B x
    (∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2) ≥ ν * α * l1Norm G fExt * (Fintype.card G : ℝ) →
    IsSymmetric B' →
    (∀ γ ∈ Γ, ‖fourierTransform G (indFun B') γ‖ ≥ (2 : ℝ)⁻¹ * (B.card : ℝ)) →
    ((sumset2 (sumset2 B' B') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ) →
    linfNorm G (convFun G fExt (indFun B')) ≥ (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (B'.card : ℝ)

/-- Lemma 7.1 (Bourgain's regular Bohr set lemma). -/
def claim_11 : Prop :=
  ∀ (N : ℕ) [NeZero N], Nat.Prime N →
  ∀ (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ),
    Γ.Nonempty →
    (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
    ∃ lam : ℝ, (1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 ∧
      IsRegularBohr Γ (fun γ => lam * ρ γ)

/-- Lemma 3.2 (converting restricted additive energy to full additive energy). -/
def claim_12 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (Γ : Finset (DualGroup G)) (ω : DualGroup G → ℝ),
    (∀ γ, 0 ≤ ω γ) →
    (∃ γ, ω γ ≠ 0) →
  ∀ (m : ℕ), 2 ≤ m →
    E2m G m ω Γ ≤
      (2 : ℝ) ^ (4 * m) * ((Nat.factorial m : ℝ) ^ 2) * (l2NormDual G ω) ^ (2 * m) *
        ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
          ((l2NormDual G ω) ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
            Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ))) *
            (⨆ lam : DualGroup G, ESharp G t₁ t₂ ω (Γ.image (· + lam)))

/-- Theorem 3.1 (hereditary additive energy vs 2d-covering dichotomy). -/
def claim_13 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (Γ : Finset (DualGroup G)) (ω : DualGroup G → ℝ),
    IsSymmetric Γ →
    (∀ γ, 0 ≤ ω γ) →
  ∀ (m d n : ℕ), 2 ≤ m → 2 ≤ n → n ≤ d → 4 * m ≤ d →
    l2NormDual G ω ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * l1NormDual G ω →
    (∃ Δ : Finset (DualGroup G),
      (∑ γ ∈ Δ, ω γ) ≥ ((n : ℝ) / (d : ℝ)) * l1NormDual G ω ∧
      IsCoveredBy (2 * (d : ℝ)) Γ Δ) ∨
    E2m G m ω Γ ≤
      (2 : ℝ) ^ (13 * m + 6 * n) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) *
        (l1NormDual G ω) ^ (2 * m)

/-- Theorem 4.1 (improved relative covering of large spectrum). -/
def claim_14 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (B : Finset G) (f : B → ℂ) (η ε : ℝ),
    B.Nonempty → (∃ x : B, f x ≠ 0) →
    0 < η → η ≤ 1 →
    let fExt : G → ℂ := extendZero B f
    let α : ℝ := l1Norm B f / (linfNorm B f * (B.card : ℝ))
    0 ≤ ε → ε ≤ Real.exp (-8 * calL η * calL α) →
    ∀ (ω : DualGroup G → ℝ),
      (∀ γ, 0 ≤ ω γ) →
      (∀ γ, ω γ ≠ 0 → γ ∈ DeltaEtaFun G η fExt) →
      ∃ Δ' : Finset (DualGroup G),
        Δ' ⊆ DeltaEtaFun G η fExt ∧
        (∑ γ ∈ Δ', ω γ) ≥ (2 : ℝ) ^ (-(12 : ℤ)) * η * l1NormDual G ω ∧
        IsCoveredBy ((2 : ℝ) ^ 14 * calL α * η⁻¹) (DeltaEtaSet G ε B) Δ'

/-- Theorem 1.6 (large spectrum covering dimension improvement over Chang's lemma). -/
def claim_15 : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
    ∀ (A : Finset G) (η : ℝ),
      A.Nonempty → 0 < η → η ≤ 1 →
      let α : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ)
      ∃ Δ' : Finset (DualGroup G),
        Δ' ⊆ DeltaEtaSet G η A ∧
        (Δ'.card : ℝ) ≥ c * η * ((DeltaEtaSet G η A).card : ℝ) ∧
        IsCovered (C * η⁻¹ * Real.log (1 / α)) Δ'

/-- Theorem 5.2 (general three-set convolution counting / density increment dichotomy). -/
def claim_16 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
  ∀ (B B' A₁ A₂ A₃ : Finset G),
    B' ⊆ B → A₁ ⊆ B' → A₂ ⊆ B → A₃ ⊆ B →
    B.Nonempty → B'.Nonempty → A₁.Nonempty → A₂.Nonempty → A₃.Nonempty →
    let α₁ : ℝ := (A₁.card : ℝ) / (B'.card : ℝ)
    let α₂ : ℝ := (A₂.card : ℝ) / (B.card : ℝ)
    let α₃ : ℝ := (A₃.card : ℝ) / (B.card : ℝ)
    let α : ℝ := (2 : ℝ)⁻¹ * min ((2 : ℝ) ^ (-(5 : ℤ))) (min α₁ (min α₂ α₃))
    ((sumset2 B' B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α * (B.card : ℝ) →
    (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re ≥
      (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) ∨
    ∃ Λ : Finset (DualGroup G),
      (Λ.card : ℝ) ≤ (2 : ℝ) ^ 19 * calL α * α⁻¹ ∧
      ∀ B'' : Finset G,
        IsSymmetric B'' →
        HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) →
        ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(19 : ℤ)) * α * (B.card : ℝ) →
        ((sumset2 B'' B' \ B').card : ℝ) ≤
          (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α) ^ 2)) * (B'.card : ℝ) →
        ∃ x : G,
          (((A₂.image (· - x)) ∩ B'').card : ℝ) ≥ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * α₂ * (B''.card : ℝ) ∨
          (((A₃.image (· - x)) ∩ B'').card : ℝ) ≥ (1 + (2 : ℝ) ^ (-(18 : ℤ))) * α₃ * (B''.card : ℝ)

/-- Theorem 6.1 (density increment on Bohr spaces in A_N). -/
def claim_17 : Prop :=
  ∃ (c₁ C₁ c₂ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧
    ∀ (q n : ℕ), Odd q → IsPrimePow q → 1 ≤ n →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
    ∀ (p : Polynomial F), Irreducible p → p.natDegree = n →
      let A := Polynomial F ⧸ Ideal.span {p}
      ∀ [Fintype A],
      ∀ (Γ : Set (DualGroup A)) (A₁ A₂ A₃ : Finset A),
        let B : Finset A := Finset.univ.filter (fun x => x ∈ bohrSpace Γ)
        A₁ ⊆ B → A₂ ⊆ B → A₃ ⊆ B →
        A₁.Nonempty → A₂.Nonempty → A₃.Nonempty →
        let α₁ : ℝ := (A₁.card : ℝ) / (B.card : ℝ)
        let α₂ : ℝ := (A₂.card : ℝ) / (B.card : ℝ)
        let α₃ : ℝ := (A₃.card : ℝ) / (B.card : ℝ)
        let α : ℝ := min α₁ (min α₂ α₃)
        (innerCount A (convFun A (indFun A₁) (indFun A₂)) (indFun A₃)).re ≥
          c₁ * α₁ * α₂ * α₃ * (B.card : ℝ) ^ 2 ∨
        ∃ Γ' : Set (DualGroup A),
          let B' : Finset A := Finset.univ.filter (fun x => x ∈ bohrSpace Γ')
          bohrSpace Γ' ⊆ bohrSpace Γ ∧
          (bohrRank F A (bohrSpace Γ') : ℝ) ≤ (bohrRank F A (bohrSpace Γ) : ℝ) + C₁ * calL α * α⁻¹ ∧
          ∃ x : A,
            (((A₂.image (· - x)) ∩ B').card : ℝ) ≥ (1 + c₂) * α₂ * (B'.card : ℝ) ∨
            (((A₃.image (· - x)) ∩ B').card : ℝ) ≥ (1 + c₂) * α₃ * (B'.card : ℝ)

/-- Theorem 7.1 (density increment on regular Bohr sets in Z_N). -/
def claim_18 : Prop :=
  ∃ (c c₁ C₁ C₂ : ℝ), 0 < c ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (N : ℕ) [NeZero N], Nat.Prime N →
    ∀ (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ) (δ : ℝ),
      Γ.Nonempty →
      (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
      IsRegularBohr Γ ρ →
      let d : ℕ := Γ.card
      let B : Finset (ZMod N) := bohrSetZModFin Γ ρ
      let Bδ : Finset (ZMod N) := bohrSetZModFin Γ (fun γ => δ * ρ γ)
      ∀ (A₁ A₂ A₃ : Finset (ZMod N)),
        A₁ ⊆ B → A₂ ⊆ B → A₃ ⊆ Bδ →
        B.Nonempty → Bδ.Nonempty → A₁.Nonempty → A₂.Nonempty → A₃.Nonempty →
        let α₁ : ℝ := (A₁.card : ℝ) / (B.card : ℝ)
        let α₂ : ℝ := (A₂.card : ℝ) / (B.card : ℝ)
        let α₃ : ℝ := (A₃.card : ℝ) / (Bδ.card : ℝ)
        let α : ℝ := min c (min α₁ (min α₂ α₃))
        (d : ℝ) ≤ Real.exp (c * (calL α) ^ 2) →
        IsRegularBohr Γ (fun γ => δ * ρ γ) →
        c * (d : ℝ)⁻¹ * α / 4 ≤ δ → δ ≤ c * (d : ℝ)⁻¹ * α →
        (innerCount (ZMod N) (convFun (ZMod N) (indFun A₁) (indFun A₂)) (indFun A₃)).re ≥
          c₁ * α₁ * α₂ * α₃ * (B.card : ℝ) * (Bδ.card : ℝ) ∨
        ∃ (Γ' : Finset (DualGroup (ZMod N))) (ρ' : DualGroup (ZMod N) → ℝ),
          Γ'.Nonempty ∧
          (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
          IsRegularBohr Γ' ρ' ∧
          (Γ'.card : ℝ) ≤ (d : ℝ) + C₁ * calL α * α⁻¹ ∧
          ((bohrSetZModFin Γ' ρ').card : ℝ) ≥
            Real.exp (-C₂ * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹)) * (B.card : ℝ) ∧
          ∃ x : ZMod N,
            (((A₁.image (· - x)) ∩ bohrSetZModFin Γ' ρ').card : ℝ) ≥
              (1 + c) * α₁ * ((bohrSetZModFin Γ' ρ').card : ℝ) ∨
            (((A₂.image (· - x)) ∩ bohrSetZModFin Γ' ρ').card : ℝ) ≥
              (1 + c) * α₂ * ((bohrSetZModFin Γ' ρ').card : ℝ)

/-- Theorem 6.2 (lower bound for Υ_c(A) in A_N). -/
def claim_19 : Prop :=
  ∀ (q : ℕ), Odd q → IsPrimePow q →
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
  ∀ (c₁ c₂ c₃ : Polynomial F),
    c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₁ + c₂ + c₃ = 0 →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → N₀ ≤ q ^ n →
      ∀ (p : Polynomial F), Irreducible p → p.natDegree = n →
        let A := Polynomial F ⧸ Ideal.span {p}
        ∀ [Fintype A] (S : Finset A), S.Nonempty →
          let α : ℝ := (S.card : ℝ) / ((q : ℝ) ^ n)
          upsilonCount (Ideal.Quotient.mk (Ideal.span {p}) c₁)
            (Ideal.Quotient.mk (Ideal.span {p}) c₂)
            (Ideal.Quotient.mk (Ideal.span {p}) c₃) S ≥
            (q : ℝ) ^ (-C * (calL α) ^ 2 * α⁻¹) * ((q : ℝ) ^ n) ^ 2

/-- Theorem 1.4 (quantitative Roth bound over F_q[t]). -/
def claim_20 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
  ∀ (c₁ c₂ c₃ : Polynomial F),
    c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₁ + c₂ + c₃ = 0 →
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 2 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (A : Finset (Polynomial F)),
        (∀ f ∈ A, f = 0 ∨ f.natDegree < n) →
        (∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ x₃ ∈ A,
          c₁ * x₁ + c₂ * x₂ + c₃ * x₃ = 0 → x₁ = x₂ ∧ x₂ = x₃) →
        (A.card : ℝ) ≤
          C * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * ((Fintype.card F : ℝ) ^ n)

/-- Theorem 7.2 (lower bound for Υ_c(A) in Z_N). -/
def claim_21 : Prop :=
  ∀ (c₁ c₂ c₃ : ℤ),
    c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₁ + c₂ + c₃ = 0 →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (N : ℕ) [NeZero N], Nat.Prime N → N₀ ≤ N →
      ∀ (A : Finset (ZMod N)), A.Nonempty →
        let α : ℝ := (A.card : ℝ) / (N : ℝ)
        upsilonCount (c₁ : ZMod N) (c₂ : ZMod N) (c₃ : ZMod N) A ≥
          Real.exp (-C * (calL α) ^ 4 * α⁻¹) * (N : ℝ) ^ 2

/-- Theorem 1.3 (quantitative Roth bound for translation-invariant ternary equations in Z). -/
def claim_22 : Prop :=
  ∀ (c₁ c₂ c₃ : ℤ),
    c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₁ + c₂ + c₃ = 0 →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 3 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
      ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
        (∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ x₃ ∈ A,
          c₁ * (x₁ : ℤ) + c₂ * (x₂ : ℤ) + c₃ * (x₃ : ℤ) = 0 → x₁ = x₂ ∧ x₂ = x₃) →
        (A.card : ℝ) ≤
          C * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * (N : ℝ)

/-- Theorem 1.1 (quantitative improvement for Roth's theorem on 3-APs). -/
def claim_23 : Prop :=
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 3 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 * y → x = y ∧ y = z) →
      (A.card : ℝ) ≤
        C * ((Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ)) * (N : ℝ)

/-- Theorem 1.2 (long arithmetic progressions in sumsets A + B). -/
def claim_24 : Prop :=
  ∀ (c₁ c₂ : ℝ), 0 < c₁ → c₁ ≤ c₂ →
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (A B : Finset ℕ),
        A ⊆ Finset.Icc 1 N → B ⊆ Finset.Icc 1 N →
        c₁ * α * (N : ℝ) ≤ (A.card : ℝ) →
        (A.card : ℝ) ≤ (B.card : ℝ) →
        (B.card : ℝ) ≤ c₂ * α * (N : ℝ) →
        ∃ (a d L : ℕ), 0 < d ∧
          Real.exp (c * (Real.sqrt α / Real.log (1 / α)) * Real.sqrt (Real.log (N : ℝ))) ≤
            (L : ℝ) ∧
          ∀ i < L, a + i * d ∈ Finset.image₂ (· + ·) A B

-- ============================================================
-- Proof of claim_1 (Lemma 3.1)
-- ============================================================

theorem prove_claim_1 : claim_1 := by
  classical
  intro G _ _ Γ S d k m t₁ t₂ hdim hdk ht₁ ht₂
  unfold ESharp
  split_ifs with h00
  · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  · obtain ⟨S₀, hS₀sub, hS₀diss, hS₀card⟩ := hdim.1
    let S₁ : Finset (DualGroup G) := S \ S₀
    have hS₁card : S₁.card = k := by
      show (S \ S₀).card = k
      rw [Finset.card_sdiff_of_subset hS₀sub]
      omega
    letI : Fintype (DualGroup G) := dualFintype G
    let Good : Finset (Finset (DualGroup G) × Finset (DualGroup G)) :=
      ((S.powersetCard t₁) ×ˢ (S.powersetCard t₂)).filter (fun p =>
        Disjoint p.1 p.2 ∧ (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ)
    have hsum_eq :
        (∑ Δ₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₁,
          ∑ Δ₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₂,
            if Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ then
              ∏ γ ∈ Δ₁ ∪ Δ₂, (if γ ∈ S then (1 : ℝ) else 0)
            else 0)
        = (Good.card : ℝ) := by
      rw [← Finset.sum_product']
      have hterm : ∀ p : Finset (DualGroup G) × Finset (DualGroup G),
          p ∈ (Finset.univ : Finset (DualGroup G)).powersetCard t₁ ×ˢ
              (Finset.univ : Finset (DualGroup G)).powersetCard t₂ →
          (if Disjoint p.1 p.2 ∧ (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ then
            ∏ γ ∈ p.1 ∪ p.2, (if γ ∈ S then (1 : ℝ) else 0)
          else 0) = if p ∈ Good then (1 : ℝ) else 0 := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        by_cases hsub : p.1 ⊆ S ∧ p.2 ⊆ S
        · have hprod : (∏ γ ∈ p.1 ∪ p.2, (if γ ∈ S then (1 : ℝ) else 0)) = 1 := by
            apply Finset.prod_eq_one
            intro γ hγ
            rcases Finset.mem_union.mp hγ with h1 | h2
            · exact if_pos (hsub.1 h1)
            · exact if_pos (hsub.2 h2)
          rw [hprod]
          by_cases hc : Disjoint p.1 p.2 ∧ (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ
          · have hmem : p ∈ Good := by
              simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
              exact ⟨⟨⟨hsub.1, hp.1⟩, ⟨hsub.2, hp.2⟩⟩, hc⟩
            rw [if_pos hc, if_pos hmem]
          · have hnot : p ∉ Good := by
              simp only [Good, Finset.mem_filter]
              exact fun h => hc h.2
            rw [if_neg hc, if_neg hnot]
        · have hnot : p ∉ Good := by
            simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
            intro h
            exact hsub ⟨h.1.1.1, h.1.2.1⟩
          rw [if_neg hnot]
          have hprod0 : (∏ γ ∈ p.1 ∪ p.2, (if γ ∈ S then (1 : ℝ) else 0)) = 0 := by
            apply Finset.prod_eq_zero_iff.mpr
            by_contra hall
            push Not at hall
            apply hsub
            constructor
            · intro γ hγ
              have := hall γ (Finset.mem_union_left _ hγ)
              by_contra hγS
              exact this (if_neg hγS)
            · intro γ hγ
              have := hall γ (Finset.mem_union_right _ hγ)
              by_contra hγS
              exact this (if_neg hγS)
          rw [hprod0, ite_self]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      congr 1
      apply Finset.card_bij (fun p _ => p)
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro _ _ _ _ h; exact h
      · intro p hp
        refine ⟨p, Finset.mem_filter.mpr ⟨?_, hp⟩, rfl⟩
        simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
        simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨hp.1.1.2, hp.1.2.2⟩
    rw [hsum_eq]
    have hcard_bound : Good.card ≤ 4 ^ (k + m) := by
      let proj : Finset (DualGroup G) × Finset (DualGroup G) →
          Finset (DualGroup G) × Finset (DualGroup G) :=
        fun p => (p.1 ∩ S₁, p.2 ∩ S₁)
      have hmaps : ∀ p ∈ Good, proj p ∈ S₁.powerset ×ˢ S₁.powerset := by
        intro p _
        simp only [proj, Finset.mem_product, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
      have hfiber : ∀ r ∈ S₁.powerset ×ˢ S₁.powerset,
          (Good.filter (fun p => proj p = r)).card ≤ 4 ^ m := by
        intro r hr
        let lam : DualGroup G := -((∑ γ ∈ r.1, γ) - (∑ γ ∈ r.2, γ))
        let map0 : Finset (DualGroup G) × Finset (DualGroup G) →
            Finset (DualGroup G) × Finset (DualGroup G) :=
          fun p => (p.1 ∩ S₀, p.2 ∩ S₀)
        let fiber := Good.filter (fun p => proj p = r)
        have hinj : Set.InjOn map0 (fiber : Set _) := by
          intro p hp q hq heq
          simp only [Finset.mem_coe, fiber, Finset.mem_filter, Good, Finset.mem_product,
            Finset.mem_powersetCard] at hp hq
          have hp1 : p.1 = (p.1 ∩ S₀) ∪ (p.1 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hp.1.1.1.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hp2 : p.2 = (p.2 ∩ S₀) ∪ (p.2 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hp.1.1.2.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hq1 : q.1 = (q.1 ∩ S₀) ∪ (q.1 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hq.1.1.1.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hq2 : q.2 = (q.2 ∩ S₀) ∪ (q.2 ∩ S₁) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
            constructor
            · intro hx
              by_cases hx0 : x ∈ S₀
              · exact Or.inl ⟨hx, hx0⟩
              · exact Or.inr ⟨hx, hq.1.1.2.1 hx, hx0⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have h0_1 : p.1 ∩ S₀ = q.1 ∩ S₀ := congrArg Prod.fst heq
          have h0_2 : p.2 ∩ S₀ = q.2 ∩ S₀ := congrArg Prod.snd heq
          have h1_eq : proj p = proj q := hp.2.trans hq.2.symm
          have h1_1 : p.1 ∩ S₁ = q.1 ∩ S₁ := congrArg Prod.fst h1_eq
          have h1_2 : p.2 ∩ S₁ = q.2 ∩ S₁ := congrArg Prod.snd h1_eq
          exact Prod.ext (by rw [hp1, hq1, h0_1, h1_1]) (by rw [hp2, hq2, h0_2, h1_2])
        by_cases hfib_empty : fiber = ∅
        · change fiber.card ≤ 4 ^ m
          rw [hfib_empty, Finset.card_empty]
          exact Nat.zero_le _
        · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hfib_empty
          let j : ℕ := (p₀.1 ∩ S₀).card + (p₀.2 ∩ S₀).card
          have hcard_const : ∀ p ∈ fiber,
              (p.1 ∩ S₀).card + (p.2 ∩ S₀).card = j ∧
              (p.1 ∩ S₀ ∪ p.2 ∩ S₀).card = j ∧
              j ≤ 2 * m := by
            intro p hp
            have hcard_p : ∀ q ∈ fiber, (q.1 ∩ S₀).card + r.1.card = t₁ ∧
                (q.2 ∩ S₀).card + r.2.card = t₂ := by
              intro q hq
              simp only [fiber, Finset.mem_filter, Good, Finset.mem_product,
                Finset.mem_powersetCard] at hq
              have hq1_eq : q.1 = (q.1 ∩ S₀) ∪ (q.1 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hq.1.1.1.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hq2_eq : q.2 = (q.2 ∩ S₀) ∪ (q.2 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hq.1.1.2.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hd1 : Disjoint (q.1 ∩ S₀) (q.1 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hd2 : Disjoint (q.2 ∩ S₀) (q.2 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hr1 : q.1 ∩ S₁ = r.1 := congrArg Prod.fst hq.2
              have hr2 : q.2 ∩ S₁ = r.2 := congrArg Prod.snd hq.2
              constructor
              · rw [← hr1, ← Finset.card_union_of_disjoint hd1, ← hq1_eq, hq.1.1.1.2]
              · rw [← hr2, ← Finset.card_union_of_disjoint hd2, ← hq2_eq, hq.1.1.2.2]
            have hcp := hcard_p p hp
            have hcp₀ := hcard_p p₀ hp₀
            have hsum_j : (p.1 ∩ S₀).card + (p.2 ∩ S₀).card = j := by omega
            have hdisj_p : Disjoint (p.1 ∩ S₀) (p.2 ∩ S₀) := by
              simp only [fiber, Finset.mem_filter, Good] at hp
              exact hp.1.2.1.mono Finset.inter_subset_left Finset.inter_subset_left
            refine ⟨hsum_j, ?_, by omega⟩
            rw [Finset.card_union_of_disjoint hdisj_p, hsum_j]
          by_cases hj0 : j = 0
          · have hsub1 : (fiber.image map0) ⊆ {(∅, ∅)} := by
              intro y hy
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
              have hc := (hcard_const p hp).1
              rw [hj0] at hc
              have h1 : p.1 ∩ S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
              have h2 : p.2 ∩ S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
              simp [map0, h1, h2]
            calc fiber.card = (fiber.image map0).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ ({(∅, ∅)} : Finset _).card := Finset.card_le_card hsub1
              _ = 1 := Finset.card_singleton _
              _ ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
          · have hj1 : 1 ≤ j := by omega
            let target := (S₀.powerset ×ˢ S₀.powerset).filter (fun q =>
              Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card = j ∧
              (∑ γ ∈ q.1, γ) - (∑ γ ∈ q.2, γ) ∈ Γ.image (· + lam))
            have hsub_t : fiber.image map0 ⊆ target := by
              intro y hy
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
              have hc := hcard_const p hp
              simp only [fiber, Finset.mem_filter, Good, Finset.mem_product,
                Finset.mem_powersetCard] at hp
              simp only [target, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, map0]
              refine ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
                hp.1.2.1.mono Finset.inter_subset_left Finset.inter_subset_left, hc.2.1, ?_⟩
              have hp1_eq : p.1 = (p.1 ∩ S₀) ∪ (p.1 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hp.1.1.1.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hp2_eq : p.2 = (p.2 ∩ S₀) ∪ (p.2 ∩ S₁) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, S₁, Finset.mem_sdiff]
                constructor
                · intro hx
                  by_cases hx0 : x ∈ S₀
                  · exact Or.inl ⟨hx, hx0⟩
                  · exact Or.inr ⟨hx, hp.1.1.2.1 hx, hx0⟩
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              have hd1 : Disjoint (p.1 ∩ S₀) (p.1 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hd2 : Disjoint (p.2 ∩ S₀) (p.2 ∩ S₁) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
              have hr1 : p.1 ∩ S₁ = r.1 := congrArg Prod.fst hp.2
              have hr2 : p.2 ∩ S₁ = r.2 := congrArg Prod.snd hp.2
              have hs1 : ∑ γ ∈ p.1, γ = (∑ γ ∈ p.1 ∩ S₀, γ) + (∑ γ ∈ r.1, γ) := by
                conv_lhs => rw [hp1_eq]
                rw [Finset.sum_union hd1, hr1]
              have hs2 : ∑ γ ∈ p.2, γ = (∑ γ ∈ p.2 ∩ S₀, γ) + (∑ γ ∈ r.2, γ) := by
                conv_lhs => rw [hp2_eq]
                rw [Finset.sum_union hd2, hr2]
              refine Finset.mem_image.mpr ⟨(∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ), hp.1.2.2, ?_⟩
              rw [hs1, hs2]
              simp only [lam]
              abel
            have hj_le : j ≤ 2 * m := (hcard_const p₀ hp₀).2.2
            calc fiber.card = (fiber.image map0).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ target.card := Finset.card_le_card hsub_t
              _ ≤ 2 ^ j := hS₀diss j hj1 lam
              _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hj_le
              _ = 4 ^ m := by rw [pow_mul]; norm_num
      have hcard_le : Good.card ≤ (S₁.powerset ×ˢ S₁.powerset).card * 4 ^ m := by
        calc Good.card
            = ∑ r ∈ S₁.powerset ×ˢ S₁.powerset, (Good.filter (fun p => proj p = r)).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _r ∈ S₁.powerset ×ˢ S₁.powerset, 4 ^ m := Finset.sum_le_sum hfiber
          _ = (S₁.powerset ×ˢ S₁.powerset).card * 4 ^ m := by simp
      have hpow_card : (S₁.powerset ×ˢ S₁.powerset).card = 4 ^ k := by
        rw [Finset.card_product, Finset.card_powerset, hS₁card]
        calc 2 ^ k * 2 ^ k = (2 * 2) ^ k := (Nat.mul_pow 2 2 k).symm
          _ = 4 ^ k := by norm_num
      rw [hpow_card, ← pow_add] at hcard_le
      exact hcard_le
    exact_mod_cast hcard_bound

-- ============================================================
-- Refutation of claim_2 (Lemma 4.1)
-- ============================================================

private lemma evalChar_zmod2_cases (γ : DualGroup (ZMod 2)) :
    evalChar γ 1 = 1 ∨ evalChar γ 1 = -1 := by
  have hsq : evalChar γ 1 ^ 2 = 1 := by
    simp only [evalChar]
    have h1 : ((Additive.toMul γ (1 : ZMod 2) : Circle) : ℂ) ^ 2 =
        (((Additive.toMul γ (1 : ZMod 2) ^ 2 : Circle) : ℂ)) := by
      rw [sq, sq]; rfl
    rw [h1, ← AddChar.map_nsmul_eq_pow]
    have h20 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    rw [h20, AddChar.map_zero_eq_one]
    rfl
  exact sq_eq_one_iff.mp hsq

private noncomputable def chi1ZMod2 : DualGroup (ZMod 2) :=
  Additive.ofMul
    { toFun := fun x => if x = 0 then 1 else Circle.exp Real.pi
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
          intro z; fin_cases z <;> [left; right] <;> rfl
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
        · simp
        · simp [h10]
        · simp [h10]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, if_pos rfl, if_neg h10,
              ← Circle.exp_add, show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi] }

private lemma evalChar_chi1ZMod2_one : evalChar chi1ZMod2 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (((if (1 : ZMod 2) = 0 then (1 : Circle) else Circle.exp Real.pi) : Circle) : ℂ) = -1
  rw [if_neg h10, Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma dual_zmod2_univ :
    letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
    (Finset.univ : Finset (DualGroup (ZMod 2))) = {0, chi1ZMod2} := by
  letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
  ext γ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases evalChar_zmod2_cases γ with h1 | hneg1
  · left
    apply Additive.toMul.injective
    ext x
    fin_cases x
    · change evalChar γ 0 = 1
      simp [evalChar]
    · exact h1
  · right
    apply Additive.toMul.injective
    ext x
    fin_cases x
    · change evalChar γ 0 = 1
      simp [evalChar]
    · change evalChar γ 1 = evalChar chi1ZMod2 1
      rw [evalChar_chi1ZMod2_one]
      exact hneg1

private lemma chi1ZMod2_ne_zero : chi1ZMod2 ≠ (0 : DualGroup (ZMod 2)) := by
  intro h
  have h1 := congrArg (fun γ => evalChar γ 1) h
  have hL : evalChar chi1ZMod2 1 = -1 := evalChar_chi1ZMod2_one
  have hR : evalChar (0 : DualGroup (ZMod 2)) 1 = 1 := by
    simp [evalChar]
  rw [hL, hR] at h1
  norm_num at h1

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
  let B0 : Finset (ZMod 2) := Finset.univ
  have hspec := h (ZMod 2) (1 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    B0 (fun _ => 1)
    (fun _ => 1) (fun _ => zero_le_one) 1 le_rfl
  have hl1f_B : l1Norm B0 (fun _ => 1) = 2 := by
    simp [l1Norm, B0]
  have hl2f_B : lpNorm B0 ((2 * (1 : ℝ)) / (2 * (1 : ℝ) - 1)) (fun _ => 1) = Real.sqrt 2 := by
    simp only [lpNorm, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      B0, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hl1f : l1Norm (ZMod 2) (fun _ => 1) = 2 := by
    simp [l1Norm]
  have hBcard : ((Finset.univ : Finset (ZMod 2)).card : ℝ) ^ ((1 : ℝ) / (2 * (1 : ℝ))) = Real.sqrt 2 := by
    norm_num
    rw [← Real.sqrt_eq_rpow]
  have hdual_card : (Finset.univ : Finset (DualGroup (ZMod 2))).card = 2 := by
    rw [dual_zmod2_univ, Finset.card_pair chi1ZMod2_ne_zero.symm]
  have hl1ω : l1NormDual (ZMod 2) (fun _ => 1) = 2 := by
    simp only [l1NormDual, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hdual_card
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hft0 : fourierTransform (ZMod 2) (fun _ => 1) 0 = 2 := by
    simp only [fourierTransform, one_mul]
    rw [huniv2, Finset.sum_pair (by decide)]
    have h0 : evalChar (0 : DualGroup (ZMod 2)) 0 = 1 := by simp [evalChar]
    have h1 : evalChar (0 : DualGroup (ZMod 2)) 1 = 1 := by simp [evalChar]
    rw [h0, h1]; norm_num
  have hft1 : fourierTransform (ZMod 2) (fun _ => 1) chi1ZMod2 = 0 := by
    simp only [fourierTransform, one_mul]
    rw [huniv2, Finset.sum_pair (by decide)]
    have h0 : evalChar chi1ZMod2 0 = 1 := by simp [evalChar, chi1ZMod2]
    rw [h0, evalChar_chi1ZMod2_one]; norm_num
  have hDelta : DeltaEtaSet (ZMod 2) (1 / 16) (Finset.univ : Finset (ZMod 2)) = {0} := by
    ext γ
    simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, ↓reduceIte, true_and, Finset.mem_singleton]
    rw [hl1f]
    have hmem : γ ∈ ({0, chi1ZMod2} : Finset (DualGroup (ZMod 2))) := by
      rw [← dual_zmod2_univ]
      exact Finset.mem_univ γ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hft0]
      simp only [iff_true]
      norm_num
    · rw [hft1]
      simp only [norm_zero, chi1ZMod2_ne_zero, iff_false]
      norm_num
  have hE2 : E2m (ZMod 2) 1 (fun _ => 1) {0} = 2 := by
    simp only [E2m, Finset.prod_const_one, mul_one, Finset.mem_singleton, Fin.sum_univ_one]
    have hbi : ∀ (g : DualGroup (ZMod 2) → ℝ),
        (∑ f : Fin 1 → DualGroup (ZMod 2), g (f 0)) = ∑ γ : DualGroup (ZMod 2), g γ := by
      intro g
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (DualGroup (ZMod 2))) _ _ (fun _ => rfl)
    trans (∑ γ : DualGroup (ZMod 2), ∑ γ' : DualGroup (ZMod 2), if γ - γ' = 0 then (1 : ℝ) else 0)
    · rw [← hbi (fun γ => ∑ γ' : DualGroup (ZMod 2), if γ - γ' = 0 then (1 : ℝ) else 0)]
      apply Finset.sum_congr rfl
      intro f _
      exact hbi (fun γ' => if f 0 - γ' = 0 then (1 : ℝ) else 0)
    · rw [dual_zmod2_univ]
      simp only [Finset.sum_insert (Finset.notMem_singleton.mpr chi1ZMod2_ne_zero.symm),
        Finset.sum_singleton, sub_self, ↓reduceIte]
      have hne1 : (0 : DualGroup (ZMod 2)) - chi1ZMod2 ≠ 0 := by
        intro heq
        exact chi1ZMod2_ne_zero (sub_eq_zero.mp heq).symm
      have hne2 : chi1ZMod2 - (0 : DualGroup (ZMod 2)) ≠ 0 := by
        intro heq
        exact chi1ZMod2_ne_zero (sub_eq_zero.mp heq)
      rw [if_neg hne1, if_neg hne2]
      norm_num
  simp only [Nat.cast_one] at hspec
  change E2m (ZMod 2) 1 (fun _ => 1) (DeltaEtaSet (ZMod 2) (1 / 16) (Finset.univ : Finset (ZMod 2))) ≥
      (l1NormDual (ZMod 2) (fun _ => 1)) ^ (2 * 1) *
        (((7 / 8 : ℝ) * (l1Norm B0 (fun _ => 1) / (lpNorm B0 ((2 * (1 : ℝ)) / (2 * (1 : ℝ) - 1)) (fun _ => 1) *
          (((Finset.univ : Finset (ZMod 2)).card : ℝ) ^ ((1 : ℝ) / (2 * (1 : ℝ))))))) ^ (2 * 1) - 1 / 16) at hspec
  rw [hDelta, hE2, hl1ω, hl1f_B, hl2f_B, hBcard] at hspec
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hsq2] at hspec
  norm_num at hspec

-- ============================================================
-- Refutation of claim_3 (Lemma 6.1)
-- ============================================================

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 2
  letI : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 9 := by
    have h1 := GaloisField.card 3 2 (by norm_num)
    rw [Nat.card_eq_fintype_card] at h1
    simpa using h1
  have hspec := h 9 1 ⟨4, rfl⟩ ⟨3, 2, Nat.prime_three.prime, by norm_num, rfl⟩ le_rfl
    F hcardF Polynomial.X Polynomial.irreducible_X Polynomial.natDegree_X
  have hfirst := hspec.1
  let A := Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F)}
  let e : A →ₐ[F] F :=
    Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial F)})
      (Polynomial.aeval (0 : F))
      (by
        intro q hq
        rw [Ideal.mem_span_singleton] at hq
        obtain ⟨r, rfl⟩ := hq
        simp)
  have he_surj : Function.Surjective e := by
    intro a
    refine ⟨Ideal.Quotient.mk _ (Polynomial.C a), ?_⟩
    change Polynomial.aeval (0 : F) (Polynomial.C a) = a
    simp
  have hfinrank : Module.finrank (ZMod 3) F = 2 := by
    have h1 : Fintype.card F = Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) F :=
      Module.card_eq_pow_finrank (K := ZMod 3) (V := F)
    rw [hcardF, ZMod.card] at h1
    have hpow : 3 ^ 2 = 3 ^ Module.finrank (ZMod 3) F := by simpa using h1
    exact (Nat.pow_right_injective (by norm_num : 1 < 3) hpow).symm
  let b : Module.Basis (Fin 2) (ZMod 3) F :=
    (Module.finBasis (ZMod 3) F).reindex (finCongr hfinrank)
  let ψ : F →ₗ[ZMod 3] ZMod 3 := b.coord 0
  have hψ0 : ψ (b 0) = 1 := by simp [ψ]
  have hψ1 : ψ (b 1) = 0 := by simp [ψ]
  have hb1_ne : b 1 ≠ 0 := b.ne_zero 1
  let γ : DualGroup A :=
    Additive.ofMul
      { toFun := fun x => Circle.exp (2 * Real.pi * ((ψ (e x)).val : ℝ) / 3)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y => by
          rw [map_add, map_add, ← Circle.exp_add]
          let qNat : ℕ := ((ψ (e x)).val + (ψ (e y)).val) / 3
          have hval : ((ψ (e x) + ψ (e y)).val : ℝ) =
              ((ψ (e x)).val : ℝ) + ((ψ (e y)).val : ℝ) - 3 * (qNat : ℝ) := by
            have hmod : (ψ (e x) + ψ (e y)).val = ((ψ (e x)).val + (ψ (e y)).val) % 3 :=
              ZMod.val_add _ _
            have hdiv := Nat.div_add_mod ((ψ (e x)).val + (ψ (e y)).val) 3
            have hcast : (((ψ (e x)).val + (ψ (e y)).val : ℕ) : ℝ) =
                3 * (qNat : ℝ) + (((ψ (e x)).val + (ψ (e y)).val) % 3 : ℕ) := by
              exact_mod_cast hdiv.symm
            rw [hmod]; push_cast at hcast ⊢; linarith
          have harg : 2 * Real.pi * ((ψ (e x) + ψ (e y)).val : ℝ) / 3 =
              (2 * Real.pi * ((ψ (e x)).val : ℝ) / 3 + 2 * Real.pi * ((ψ (e y)).val : ℝ) / 3) +
              (-(qNat : ℤ) : ℤ) * (2 * Real.pi) := by
            rw [hval]; push_cast; ring
          rw [harg, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one] }
  obtain ⟨V, hV⟩ := hfirst {γ}
  obtain ⟨x₁, hx₁⟩ := he_surj (b 1)
  obtain ⟨x₀, hx₀⟩ := he_surj (b 0)
  have hx₁_mem : x₁ ∈ V := by
    have : x₁ ∈ (V : Set A) := by
      rw [hV]
      intro γ' hγ'
      rw [Set.mem_singleton_iff.mp hγ']
      simp [evalChar, γ, hx₁, hψ1]
    exact this
  let c : F := b 0 * (b 1)⁻¹
  have hcx₁_mem : c • x₁ ∈ V := V.smul_mem c hx₁_mem
  have hcx₁_bohr : evalChar γ (c • x₁) = 1 := by
    have : c • x₁ ∈ (V : Set A) := hcx₁_mem
    rw [hV] at this
    exact this γ (Set.mem_singleton γ)
  have he_cx₁ : e (c • x₁) = b 0 := by
    rw [map_smul, hx₁]
    simp only [c, smul_eq_mul]
    exact inv_mul_cancel_right₀ hb1_ne (b 0)
  have hval1 : evalChar γ (c • x₁) = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
    change (Circle.exp (2 * Real.pi * ((ψ (e (c • x₁))).val : ℝ) / 3) : ℂ) = _
    rw [he_cx₁, hψ0, ZMod.val_one, Nat.cast_one, mul_one, Circle.coe_exp]
  rw [hval1] at hcx₁_bohr
  have hre := congrArg Complex.re hcx₁_bohr
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

-- ============================================================
-- Proof of claim_4 (Lemma 7.3)
-- ============================================================

private noncomputable def actZMod {N : ℕ} (a : ZMod N)
    (γ : DualGroup (ZMod N)) : DualGroup (ZMod N) :=
  Additive.ofMul
    { toFun := fun x => Additive.toMul γ (a * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }

private lemma evalChar_actZMod {N : ℕ} (a : ZMod N) (γ : DualGroup (ZMod N)) (x : ZMod N) :
    evalChar (actZMod a γ) x = evalChar γ (a * x) := rfl

private lemma actZMod_mul {N : ℕ} (a b : ZMod N) (γ : DualGroup (ZMod N)) :
    actZMod a (actZMod b γ) = actZMod (b * a) γ := by
  apply Additive.toMul.injective
  ext x
  change evalChar γ (b * (a * x)) = evalChar γ ((b * a) * x)
  rw [mul_assoc]

private lemma actZMod_one {N : ℕ} (γ : DualGroup (ZMod N)) :
    actZMod (1 : ZMod N) γ = γ := by
  apply Additive.toMul.injective
  ext x
  change evalChar γ (1 * x) = evalChar γ x
  rw [one_mul]

theorem prove_claim_4 : claim_4 := by
  classical
  intro N _ Γ ρ hρ c
  let cInv : ZMod N := (c⁻¹ : (ZMod N)ˣ)
  let cVal : ZMod N := (c : ZMod N)
  have hccInv : cVal * cInv = 1 := Units.mul_inv c
  have hcInvc : cInv * cVal = 1 := Units.inv_mul c
  let Γ' : Finset (DualGroup (ZMod N)) := Γ.image (actZMod cInv)
  let ρ' : DualGroup (ZMod N) → ℝ := fun γ' => ρ (actZMod cVal γ')
  have hinj : Function.Injective (actZMod cInv) := by
    intro γ₁ γ₂ h
    have h1 := congrArg (actZMod cVal) h
    rw [actZMod_mul, actZMod_mul, hcInvc, actZMod_one, actZMod_one] at h1
    exact h1
  have hact_cancel : ∀ γ : DualGroup (ZMod N), actZMod cVal (actZMod cInv γ) = γ := by
    intro γ
    rw [actZMod_mul, hcInvc, actZMod_one]
  refine ⟨Γ', ρ', ?_, ?_, ?_, ?_⟩
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
    simp only [ρ', hact_cancel]
    exact hρ γ hγ
  · exact Finset.card_image_of_injective Γ hinj
  · ext m
    simp only [bohrSetZMod, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hm
      refine ⟨cInv * m, ?_, ?_⟩
      · intro γ hγ
        have hγ' : actZMod cInv γ ∈ Γ' := Finset.mem_image_of_mem _ hγ
        have h1 := hm (actZMod cInv γ) hγ'
        simp only [evalChar_actZMod, ρ', hact_cancel] at h1
        exact h1
      · simp only [cVal, cInv]
        rw [← mul_assoc, Units.mul_inv, one_mul]
    · rintro ⟨n, hn, rfl⟩ γ' hγ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
      simp only [evalChar_actZMod, ρ', hact_cancel]
      have hmul : cInv * ((c : ZMod N) * n) = n := by
        rw [← mul_assoc]
        change (cInv * cVal) * n = n
        rw [hcInvc, one_mul]
      rw [hmul]
      exact hn γ hγ
  · intro lam _
    ext m
    simp only [bohrSetZMod, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩ γ' hγ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγ'
      simp only [evalChar_actZMod, ρ', hact_cancel]
      have hmul : cInv * ((c : ZMod N) * n) = n := by
        rw [← mul_assoc]
        change (cInv * cVal) * n = n
        rw [hcInvc, one_mul]
      rw [hmul]
      exact hn γ hγ
    · intro hm
      refine ⟨cInv * m, ?_, ?_⟩
      · intro γ hγ
        have hγ' : actZMod cInv γ ∈ Γ' := Finset.mem_image_of_mem _ hγ
        have h1 := hm (actZMod cInv γ) hγ'
        simp only [evalChar_actZMod, ρ', hact_cancel] at h1
        exact h1
      · simp only [cVal, cInv]
        rw [← mul_assoc, Units.mul_inv, one_mul]

-- ============================================================
-- Shared Fourier / Orthogonality / Parseval Helpers
-- ============================================================

private lemma evalChar_zero_left {G : Type*} [AddCommGroup G] (x : G) :
    evalChar (0 : DualGroup G) x = 1 := by
  simp [evalChar]

private lemma evalChar_zero_right {G : Type*} [AddCommGroup G] (γ : DualGroup G) :
    evalChar γ 0 = 1 := by
  simp [evalChar]

private lemma evalChar_add_right {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x y : G) :
    evalChar γ (x + y) = evalChar γ x * evalChar γ y := by
  simp [evalChar, AddChar.map_add_eq_mul]

private lemma evalChar_add_left {G : Type*} [AddCommGroup G] (γ₁ γ₂ : DualGroup G) (x : G) :
    evalChar (γ₁ + γ₂) x = evalChar γ₁ x * evalChar γ₂ x := by
  rfl

private lemma evalChar_neg_right {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    evalChar γ (-x) = star (evalChar γ x) := by
  simp only [evalChar, AddChar.map_neg_eq_inv]
  change (((Additive.toMul γ x)⁻¹ : Circle) : ℂ) = star ((Additive.toMul γ x : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, Complex.star_def]

private lemma evalChar_sub_right {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x y : G) :
    evalChar γ (x - y) = evalChar γ x * star (evalChar γ y) := by
  rw [sub_eq_add_neg, evalChar_add_right, evalChar_neg_right]

private lemma evalChar_norm {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    ‖evalChar γ x‖ = 1 := by
  simp [evalChar]

private noncomputable def dualEquivAddCharComplex (G : Type*) [AddCommGroup G] [Fintype G] :
    DualGroup G ≃ AddChar G ℂ :=
  Additive.toMul.trans AddChar.circleEquivComplex.toEquiv

private lemma dualEquivAddCharComplex_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (γ : DualGroup G) (x : G) :
    dualEquivAddCharComplex G γ x = evalChar γ x := by
  rfl

private lemma dualEquivAddCharComplex_eq_zero_iff {G : Type*} [AddCommGroup G] [Fintype G]
    (γ : DualGroup G) :
    dualEquivAddCharComplex G γ = 0 ↔ γ = 0 := by
  constructor
  · intro h
    apply Additive.toMul.injective
    ext x
    have hx : dualEquivAddCharComplex G γ x = (0 : AddChar G ℂ) x := congrFun (congrArg DFunLike.coe h) x
    simpa [dualEquivAddCharComplex_apply, evalChar] using hx
  · rintro rfl
    ext x
    simp [dualEquivAddCharComplex_apply, evalChar_zero_left]

private lemma sum_evalChar_group (G : Type*) [AddCommGroup G] [Fintype G] (γ : DualGroup G) :
    (∑ x : G, evalChar γ x) = if γ = 0 then (Fintype.card G : ℂ) else 0 := by
  have h := AddChar.sum_eq_ite (dualEquivAddCharComplex G γ)
  simpa [dualEquivAddCharComplex_apply, dualEquivAddCharComplex_eq_zero_iff] using h

private lemma sum_evalChar_dual (G : Type*) [AddCommGroup G] [Fintype G] (x : G) :
    letI : Fintype (DualGroup G) := dualFintype G
    (∑ γ : DualGroup G, evalChar γ x) = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  letI : Fintype (DualGroup G) := dualFintype G
  have h1 : (∑ γ : DualGroup G, evalChar γ x) = ∑ ψ : AddChar G ℂ, ψ x := by
    exact Fintype.sum_equiv (dualEquivAddCharComplex G) _ _ (fun _ => rfl)
  rw [h1, AddChar.sum_apply_eq_ite]

private lemma parseval_inner (G : Type*) [AddCommGroup G] [Fintype G] (f g : G → ℂ) :
    letI : Fintype (DualGroup G) := dualFintype G
    (∑ γ : DualGroup G, fourierTransform G f γ * star (fourierTransform G g γ)) =
      (Fintype.card G : ℂ) * ∑ x : G, f x * star (g x) := by
  letI : Fintype (DualGroup G) := dualFintype G
  have hexp : ∀ γ : DualGroup G,
      fourierTransform G f γ * star (fourierTransform G g γ) =
        ∑ x : G, ∑ y : G, f x * evalChar γ x * (star (g y) * star (evalChar γ y)) := by
    intro γ
    simp only [fourierTransform, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
  simp_rw [hexp]
  calc
    (∑ γ : DualGroup G, ∑ x : G, ∑ y : G,
        f x * evalChar γ x * (star (g y) * star (evalChar γ y)))
      = ∑ x : G, ∑ y : G, f x * star (g y) *
          (∑ γ : DualGroup G, evalChar γ (x - y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [evalChar_sub_right]
        ring
    _ = ∑ x : G, ∑ y : G, f x * star (g y) *
          (if x - y = 0 then (Fintype.card G : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        rw [sum_evalChar_dual G (x - y)]
    _ = (Fintype.card G : ℂ) * ∑ x : G, f x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hsub : ∀ y : G, (x - y = 0) ↔ (y = x) := fun y => by
          rw [sub_eq_zero, eq_comm]
        simp_rw [hsub, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

private lemma parseval_norm_sq (G : Type*) [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    letI : Fintype (DualGroup G) := dualFintype G
    (∑ γ : DualGroup G, ‖fourierTransform G f γ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  letI : Fintype (DualGroup G) := dualFintype G
  have h := congrArg Complex.re (parseval_inner G f f)
  have hnorm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.re_sum, hnorm, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at h
  exact h

private lemma fourier_conv (G : Type*) [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (γ : DualGroup G) :
    fourierTransform G (convFun G f g) γ =
      fourierTransform G f γ * fourierTransform G g γ := by
  simp only [fourierTransform, convFun, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hre : (∑ x : G, f (x - y) * g y * evalChar γ x) =
      ∑ u : G, f u * g y * evalChar γ (u + y) := by
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by simp)
  rw [hre]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [evalChar_add_right]
  ring

-- ============================================================
-- Refutation of claim_5 (Lemma 3.3, Γ = ∅ counterexample)
-- ============================================================

theorem refute_claim_5 : ¬ claim_5 := by
  classical
  intro h
  letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
  have hsym : IsSymmetric (∅ : Finset (DualGroup (ZMod 2))) := by
    intro γ hγ; simp at hγ
  have hdiss : IsGammaDissociated (∅ : Finset (DualGroup (ZMod 2))) Finset.univ := by
    intro k _ lam
    have hemp : ((Finset.univ : Finset (DualGroup (ZMod 2))).powerset ×ˢ
        (Finset.univ : Finset (DualGroup (ZMod 2))).powerset).filter
        (fun p => Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
          (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ (∅ : Finset (DualGroup (ZMod 2))).image (· + lam)) = ∅ := by
      ext p; simp
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  have hcard2 : (Finset.univ : Finset (DualGroup (ZMod 2))).card = 2 := by
    rw [dual_zmod2_univ, Finset.card_pair chi1ZMod2_ne_zero.symm]
  have hdim : HasGammaDim (∅ : Finset (DualGroup (ZMod 2))) Finset.univ 2 := by
    refine ⟨⟨Finset.univ, Finset.Subset.refl _, hdiss, hcard2⟩, ?_⟩
    intro T hT _
    calc T.card ≤ (Finset.univ : Finset (DualGroup (ZMod 2))).card := Finset.card_le_card hT
      _ = 2 := hcard2
  obtain ⟨Λ₀, Λ₁, _, hunion, hcov, hΛ₁⟩ := h (ZMod 2) ∅ Finset.univ 2 hsym hdim
  have hΛ₁_empty : Λ₁ = ∅ := by
    by_contra hne
    obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hdim3 := hΛ₁ γ hγ
    obtain ⟨S₀, hS₀sub, _, hS₀card⟩ := hdim3.1
    have hle : S₀.card ≤ 2 := by
      calc S₀.card ≤ (Finset.univ : Finset (DualGroup (ZMod 2))).card :=
            Finset.card_le_card (Finset.subset_univ S₀)
        _ = 2 := hcard2
    omega
  rw [hΛ₁_empty, Finset.union_empty] at hunion
  obtain ⟨_, _, hmem⟩ := hcov
  have h0 : (0 : DualGroup (ZMod 2)) ∈ Λ₀ := by rw [hunion]; exact Finset.mem_univ 0
  obtain ⟨g₁, hg₁, _⟩ := hmem 0 h0
  simp at hg₁

-- ============================================================
-- Refutation of claim_6 (Lemma 5.3, ε = 0 counterexample)
-- ============================================================

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  letI : Fintype (DualGroup (ZMod 2)) := dualFintype (ZMod 2)
  have hspec := h (ZMod 2) Finset.univ Finset.univ (1 / 4) 0
    (by norm_num) (by norm_num) (by norm_num) (by
      have hzero : ∀ (s : Finset (ZMod 2)) [DecidableEq (ZMod 2)], (s \ Finset.univ).card = 0 := by
        intro s _; rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _
      rw [@hzero _ (Classical.decEq _)]
      norm_num)
  have hmem : chi1ZMod2 ∈ DeltaEtaSet (ZMod 2) 0 (Finset.univ : Finset (ZMod 2)) := by
    simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, zero_mul, norm_nonneg, and_self]
  have hctrl := hspec 1 (Finset.mem_univ 1) chi1ZMod2 hmem
  rw [evalChar_chi1ZMod2_one] at hctrl
  have hval : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
    have : (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) := by ring
    rw [this, Complex.norm_ofNat]
  rw [hval] at hctrl
  norm_num at hctrl

-- ============================================================
-- Refutation of claim_7 (Theorem 5.1, τ = ‖f‖₁ / |B| typo)
-- ============================================================

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  letI : Fintype (DualGroup (ZMod 60)) := dualFintype (ZMod 60)
  let B : Finset (ZMod 60) := {0, 1}
  let A : Finset (ZMod 60) := {0}
  let B' : Finset (ZMod 60) := Finset.univ.erase 0
  have hAB : A ⊆ B := by intro x hx; simp [A, B] at hx ⊢; left; exact hx
  have h01 : (0 : ZMod 60) ≠ 1 := by decide
  have hBcard : B.card = 2 := Finset.card_pair h01
  have hAcard : A.card = 1 := Finset.card_singleton 0
  have hB'card : B'.card = 59 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  let f : B' → ℝ := fun _ => 1
  have hf_bd : ∀ x : B', -1 ≤ f x ∧ f x ≤ 1 := fun _ => ⟨by norm_num, le_rfl⟩
  let fExt : ZMod 60 → ℂ := extendZero B' (fun x => (f x : ℂ))
  have hl1 : l1Norm (ZMod 60) fExt = 59 := by
    have hterm : ∀ x : ZMod 60, ‖fExt x‖ = if x ∈ B' then (1 : ℝ) else 0 := by
      intro x
      simp only [fExt, extendZero, f, Complex.ofReal_one]
      split_ifs <;> simp
    simp only [l1Norm]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hB'card
  let α : ℝ := (A.card : ℝ) / (B.card : ℝ)
  have hα : α = 1 / 2 := by simp [α, hAcard, hBcard]
  let Abal : ZMod 60 → ℂ := fun x => indFun A x - (α : ℂ) * indFun B x
  have hAbal0 : fourierTransform (ZMod 60) Abal 0 = 0 := by
    simp only [fourierTransform, evalChar_zero_left, mul_one, Abal, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    have hsumS : ∀ S : Finset (ZMod 60), (∑ x : ZMod 60, indFun S x) = (S.card : ℂ) := by
      intro S
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [indFun, hx])]
      trans ∑ _x ∈ S, (1 : ℂ)
      · exact Finset.sum_congr rfl (fun x hx => by simp [indFun, hx])
      · simp
    rw [hsumS A, hsumS B, hAcard, hBcard, hα]
    norm_num
  have hfExt_ne0 : ∀ γ : DualGroup (ZMod 60), γ ≠ 0 → ‖fourierTransform (ZMod 60) fExt γ‖ = 1 := by
    intro γ hγ
    have hsum : fourierTransform (ZMod 60) fExt γ = -1 := by
      have hall : (∑ x : ZMod 60, evalChar γ x) = 0 := by
        rw [sum_evalChar_group (ZMod 60) γ, if_neg hγ]
      have hsplit : (∑ x : ZMod 60, evalChar γ x) =
          evalChar γ 0 + ∑ x ∈ B', evalChar γ x := by
        rw [← Finset.add_sum_erase Finset.univ (fun x => evalChar γ x) (Finset.mem_univ 0)]
      have hft : fourierTransform (ZMod 60) fExt γ = ∑ x ∈ B', evalChar γ x := by
        simp only [fourierTransform, fExt, extendZero, f, Complex.ofReal_one]
        trans ∑ x : ZMod 60, if x ∈ B' then evalChar γ x else 0
        · refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp
        · simp [Finset.sum_ite_mem]
      rw [hft]
      rw [evalChar_zero_right] at hsplit
      linear_combination hall - hsplit
    rw [hsum, norm_neg, norm_one]
  have hsum_norm : (∑ x : ZMod 60, ‖Abal x‖ ^ 2) = 1 / 2 := by
    have hsupp : ∀ x : ZMod 60, x ∉ B → ‖Abal x‖ ^ 2 = 0 := by
      intro x hx
      have hxA : x ∉ A := fun hxa => hx (hAB hxa)
      simp [Abal, indFun, hx, hxA]
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => hsupp x hx)]
    rw [Finset.sum_pair h01]
    have h0A : (0 : ZMod 60) ∈ A := Finset.mem_singleton_self 0
    have h1A : (1 : ZMod 60) ∉ A := by simp [A, h01.symm]
    have h0B : (0 : ZMod 60) ∈ B := by simp [B]
    have h1B : (1 : ZMod 60) ∈ B := by simp [B]
    simp only [Abal, indFun, h0A, h1A, h0B, h1B, ↓reduceIte, mul_one, hα]
    have h1 : ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      have : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖(0 : ℂ) - ((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [h1, h2]
    norm_num
  have hparseval : (∑ γ : DualGroup (ZMod 60), ‖fourierTransform (ZMod 60) Abal γ‖ ^ 2) = 30 := by
    rw [parseval_norm_sq (ZMod 60) Abal, hsum_norm, ZMod.card]
    norm_num
  have hLHS : (∑ γ : DualGroup (ZMod 60),
      ‖fourierTransform (ZMod 60) fExt γ‖ * ‖fourierTransform (ZMod 60) Abal γ‖ ^ 2) = 30 := by
    rw [← hparseval]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hγ : γ = 0
    · rw [hγ, hAbal0]; simp
    · rw [hfExt_ne0 γ hγ, one_mul]
  have hEq : (∑ γ : DualGroup (ZMod 60),
      ‖fourierTransform (ZMod 60) fExt γ‖ * ‖fourierTransform (ZMod 60) Abal γ‖ ^ 2) =
      (1 / 59 : ℝ) * α * l1Norm (ZMod 60) fExt * (A.card : ℝ) * (Fintype.card (ZMod 60) : ℝ) := by
    rw [hLHS, hα, hl1, hAcard, ZMod.card]
    norm_num
  have hBne : B.Nonempty := ⟨0, by simp [B]⟩
  have hB'ne : B'.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩⟩
  have hAne : A.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hf_ne : ∃ x : B', f x ≠ 0 := ⟨⟨1, Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩⟩, one_ne_zero⟩
  have hν_pos : (0 : ℝ) < (1 / 59 : ℝ) := by norm_num
  obtain ⟨Λ, hΛ, _⟩ := h (ZMod 60) B B' A hBne hB'ne hAne hAB f hf_bd hf_ne (1 / 59 : ℝ) hν_pos hEq
  have hτ : l1Norm (ZMod 60) fExt / (B.card : ℝ) = 59 / 2 := by
    rw [hl1, hBcard]; norm_num
  have hlog_lt : Real.log (1 / (59 / 2 : ℝ)) < -3 := by
    have he3 : Real.exp 3 < 59 / 2 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (Real.exp 1) ^ 3 < 3 ^ 3 := by gcongr
        _ < 59 / 2 := by norm_num
    have hlog3 : 3 < Real.log (59 / 2) := by
      rw [← Real.log_exp 3]
      exact Real.log_lt_log (Real.exp_pos 3) he3
    have hinv : Real.log (1 / (59 / 2 : ℝ)) = -Real.log (59 / 2) := by
      rw [one_div, Real.log_inv]
    linarith
  have hceil : (⌈Real.log (1 / (59 / 2 : ℝ))⌉ : ℝ) ≤ -3 := by
    have hle : ⌈Real.log (1 / (59 / 2 : ℝ))⌉ ≤ (-3 : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast hlog_lt.le)
    exact_mod_cast hle
  have hcalL : calL (59 / 2) ≤ -1 := by
    unfold calL; linarith
  have hΛ' : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 16 * calL (59 / 2) * ((1 / 59 : ℝ) * (1 / 2))⁻¹ := by
    change (Λ.card : ℝ) ≤ (2 : ℝ) ^ 16 * calL (l1Norm (ZMod 60) fExt / (B.card : ℝ)) *
      ((1 / 59 : ℝ) * α)⁻¹ at hΛ
    rw [hτ, hα] at hΛ
    exact hΛ
  have hneg : (2 : ℝ) ^ 16 * calL (59 / 2) * ((1 / 59 : ℝ) * (1 / 2))⁻¹ < 0 := by
    have h1 : (2 : ℝ) ^ 16 * ((1 / 59 : ℝ) * (1 / 2))⁻¹ > 0 := by positivity
    nlinarith
  have hcard_nn : (0 : ℝ) ≤ (Λ.card : ℝ) := Nat.cast_nonneg _
  linarith

-- ============================================================
-- Refutation of claim_8 (Lemma 7.2, N = 3 counterexample)
-- ============================================================

theorem refute_claim_8 : ¬ claim_8 := by
  classical
  intro ⟨h1, _⟩
  let γ₁ : DualGroup (ZMod 3) :=
    Additive.ofMul
      { toFun := fun x => Circle.exp (2 * Real.pi * (x.val : ℝ) / 3)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y => by
          rw [← Circle.exp_add]
          let qNat : ℕ := (x.val + y.val) / 3
          have hval : ((x + y).val : ℝ) = (x.val : ℝ) + (y.val : ℝ) - 3 * (qNat : ℝ) := by
            have hmod : (x + y).val = (x.val + y.val) % 3 := ZMod.val_add x y
            have hdiv := Nat.div_add_mod (x.val + y.val) 3
            have hcast : ((x.val + y.val : ℕ) : ℝ) =
                3 * (qNat : ℝ) + ((x.val + y.val) % 3 : ℕ) := by exact_mod_cast hdiv.symm
            rw [hmod]; push_cast at hcast ⊢; linarith
          have harg : 2 * Real.pi * ((x + y).val : ℝ) / 3 =
              (2 * Real.pi * (x.val : ℝ) / 3 + 2 * Real.pi * (y.val : ℝ) / 3) +
              (-(qNat : ℤ) : ℤ) * (2 * Real.pi) := by
            rw [hval]; push_cast; ring
          rw [harg, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one] }
  have hspec := h1 3 Nat.prime_three ∅ {γ₁} (fun _ => 0) (fun _ => 17 / 10)
    (fun _ h => by simp at h) (fun _ _ => ⟨by norm_num, by norm_num⟩)
  have hB0 : (bohrSetZModFin (∅ : Finset (DualGroup (ZMod 3))) (fun _ => 0)).card = 3 := by
    have heq : bohrSetZModFin (∅ : Finset (DualGroup (ZMod 3))) (fun _ => 0) = Finset.univ := by
      ext x; simp [bohrSetZModFin]
    rw [heq, Finset.card_univ, ZMod.card]
  have hnorm_ge : ∀ n : ZMod 3, n = 1 ∨ n = 2 → (17 / 10 : ℝ) ≤ ‖evalChar γ₁ n - 1‖ := by
    intro n hn
    have hre_cos : (evalChar γ₁ n).re = -(1 / 2 : ℝ) := by
      rcases hn with rfl | rfl
      · change (Complex.exp ((2 * Real.pi * (1 : ℝ) / 3 : ℝ) * Complex.I)).re = -(1 / 2)
        rw [Complex.exp_ofReal_mul_I_re]
        have : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      · change (Complex.exp ((2 * Real.pi * (2 : ℝ) / 3 : ℝ) * Complex.I)).re = -(1 / 2)
        rw [Complex.exp_ofReal_mul_I_re]
        have : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    have hsq : ‖evalChar γ₁ n - 1‖ ^ 2 = 3 := by
      have h1' : ‖evalChar γ₁ n - 1‖ ^ 2 =
          ‖evalChar γ₁ n‖ ^ 2 - 2 * (evalChar γ₁ n).re + 1 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        ring
      rw [h1', evalChar_norm, hre_cos]
      norm_num
    nlinarith [norm_nonneg (evalChar γ₁ n - 1)]
  have hB1 : bohrSetZModFin (∅ ∪ {γ₁}) (rhoMeet ∅ {γ₁} (fun _ => 0) (fun _ => 17 / 10)) = {0} := by
    ext n
    simp only [Finset.empty_union, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, rhoMeet, Finset.notMem_empty, ↓reduceIte]
    constructor
    · intro hn
      fin_cases n
      · rfl
      · exfalso
        have hlt : ‖evalChar γ₁ (1 : ZMod 3) - 1‖ < 17 / 10 := hn γ₁ rfl
        have hge := hnorm_ge 1 (Or.inl rfl)
        linarith
      · exfalso
        have hlt : ‖evalChar γ₁ (2 : ZMod 3) - 1‖ < 17 / 10 := hn γ₁ rfl
        have hge := hnorm_ge 2 (Or.inr rfl)
        linarith
    · rintro rfl γ hγ
      rw [hγ, evalChar_zero_right, sub_self, norm_zero]
      norm_num
  rw [hB1, Finset.card_singleton, hB0, Finset.prod_singleton] at hspec
  norm_num at hspec

-- ============================================================
-- Proof of claim_9 (Corollary 6.1)
-- ============================================================

theorem prove_claim_9 : claim_9 := by
  intro q n _ _ _ F _ _ _ p hp _ A Γ c hc
  haveI : Ideal.IsMaximal (Ideal.span {p}) := PrincipalIdealRing.isMaximal_of_irreducible hp
  letI : Field A := Ideal.Quotient.field (Ideal.span {p})
  letI : Module F (DualGroup A) := dualModule F A
  let actC : A → DualGroup A → DualGroup A := fun a γ =>
    Additive.ofMul
      { toFun := fun x => Additive.toMul γ (a * x)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  have hact_eval : ∀ a : A, ∀ γ : DualGroup A, ∀ x : A,
      evalChar (actC a γ) x = evalChar γ (a * x) := fun _ _ _ => rfl
  have hbohr : (c * ·) '' bohrSpace Γ = bohrSpace (actC c⁻¹ '' Γ) := by
    ext y
    simp only [Set.mem_image, bohrSpace, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ γ' ⟨γ, hγ, rfl⟩
      rw [hact_eval, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      exact hx γ hγ
    · intro hy
      refine ⟨c⁻¹ * y, ?_, mul_inv_cancel_left₀ hc y⟩
      intro γ hγ
      have h1 := hy (actC c⁻¹ γ) ⟨γ, hγ, rfl⟩
      simpa only [hact_eval] using h1
  refine ⟨⟨actC c⁻¹ '' Γ, hbohr⟩, ?_⟩
  let e : DualGroup A ≃ₗ[F] DualGroup A :=
    { toFun := actC c⁻¹
      invFun := actC c
      left_inv := fun γ => by
        apply Additive.toMul.injective
        ext x
        change evalChar γ (c⁻¹ * (c * x)) = evalChar γ x
        rw [inv_mul_cancel_left₀ hc]
      right_inv := fun γ => by
        apply Additive.toMul.injective
        ext x
        change evalChar γ (c * (c⁻¹ * x)) = evalChar γ x
        rw [mul_inv_cancel_left₀ hc]
      map_add' := fun γ₁ γ₂ => by
        apply Additive.toMul.injective
        ext x
        rfl
      map_smul' := fun a γ => by
        apply Additive.toMul.injective
        ext x
        simp only [RingHom.id_apply]
        change evalChar γ (a • (c⁻¹ * x)) = evalChar γ (c⁻¹ * (a • x))
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        ring }
  have hfreq : freqSet ((c * ·) '' bohrSpace Γ) = e.toLinearMap '' freqSet (bohrSpace Γ) := by
    ext γ'
    simp only [freqSet, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hγ'
      refine ⟨actC c γ', ?_, ?_⟩
      · intro x hx
        rw [hact_eval]
        exact hγ' (c * x) ⟨x, hx, rfl⟩
      · exact e.right_inv γ'
    · rintro ⟨γ, hγ, rfl⟩ y ⟨x, hx, rfl⟩
      change evalChar γ (c⁻¹ * (c * x)) = 1
      rw [inv_mul_cancel_left₀ hc]
      exact hγ x hx
  unfold bohrRank
  change Module.finrank F (Submodule.span F (freqSet ((c * ·) '' bohrSpace Γ))) =
    Module.finrank F (Submodule.span F (freqSet (bohrSpace Γ)))
  rw [hfreq, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq e (Submodule.span F (freqSet (bohrSpace Γ)))

-- ============================================================
-- Proof of claim_10 (Lemma 5.1)
-- ============================================================

private lemma le_linfNorm {G : Type*} [Fintype G] (f : G → ℂ) (x : G) :
    ‖f x‖ ≤ linfNorm G f := by
  exact le_ciSup (Set.finite_range (fun y : G => ‖f y‖)).bddAbove x

private lemma linfNorm_nonneg {G : Type*} [Fintype G] [Nonempty G] (f : G → ℂ) :
    0 ≤ linfNorm G f := by
  obtain ⟨x⟩ := ‹Nonempty G›
  exact le_trans (norm_nonneg (f x)) (le_linfNorm f x)

private lemma conv_indFun_nonneg_real {G : Type*} [AddCommGroup G] [Fintype G]
    (B B' : Finset G) (f : B → ℝ) (hf0 : ∀ x : B, 0 ≤ f x) (x : G) :
    let fExt : G → ℂ := extendZero B (fun y => (f y : ℂ))
    (convFun G fExt (indFun B') x).im = 0 ∧ 0 ≤ (convFun G fExt (indFun B') x).re := by
  intro fExt
  simp only [convFun, Complex.im_sum, Complex.re_sum]
  constructor
  · refine Finset.sum_eq_zero (fun y _ => ?_)
    simp only [fExt, extendZero, indFun]
    split_ifs <;> simp
  · refine Finset.sum_nonneg (fun y _ => ?_)
    simp only [fExt, extendZero, indFun]
    split_ifs with h1 h2
    · simp only [mul_one, Complex.ofReal_re]; exact hf0 ⟨x - y, h1⟩
    · simp
    · simp
    · simp

private lemma claim_10_lt_case {G : Type*} [AddCommGroup G] [Fintype G]
    (B B' : Finset G) (Γ : Finset (DualGroup G))
    (f : B → ℝ) (ν : ℝ)
    (hBne : B.card ≠ 0) (hB'ne : B'.card ≠ 0) (hBlt_nat : B.card < B'.card)
    (hν_pos : 0 < ν) (hαpos : 0 < l1Norm G (extendZero B (fun x => (f x : ℂ))) / (B.card : ℝ))
    (hν_le1 : ν * (l1Norm G (extendZero B (fun x => (f x : ℂ))) / (B.card : ℝ)) ≤ 1)
    (hl1_eq : l1Norm G (extendZero B (fun x => (f x : ℂ))) = ∑ x ∈ B.attach, f x)
    (hl1pos : 0 < l1Norm G (extendZero B (fun x => (f x : ℂ))))
    (hΓ : (∑ γ ∈ Γ, ‖fourierTransform G
        (fun x => extendZero B (fun y => (f y : ℂ)) x -
          ((l1Norm G (extendZero B (fun y => (f y : ℂ))) / (B.card : ℝ) : ℝ) : ℂ) * indFun B x) γ‖ ^ 2) ≥
      ν * (l1Norm G (extendZero B (fun x => (f x : ℂ))) / (B.card : ℝ)) *
        l1Norm G (extendZero B (fun x => (f x : ℂ))) * (Fintype.card G : ℝ))
    (hB'sym : IsSymmetric B')
    (hB'hat : ∀ γ ∈ Γ, ‖fourierTransform G (indFun B') γ‖ ≥ (2 : ℝ)⁻¹ * (B.card : ℝ))
    (hDiff : ((sumset2 (sumset2 B' B') B \ B).card : ℝ) ≤
      (2 : ℝ) ^ (-(4 : ℤ)) * ν * (l1Norm G (extendZero B (fun x => (f x : ℂ))) / (B.card : ℝ)) * (B.card : ℝ)) :
    False := by
  let fExt : G → ℂ := extendZero B (fun x => (f x : ℂ))
  let α : ℝ := l1Norm G fExt / (B.card : ℝ)
  let fBal : G → ℂ := fun x => fExt x - (α : ℂ) * indFun B x
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBne)
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hαB : α * (B.card : ℝ) = l1Norm G fExt := div_mul_cancel₀ _ hBpos.ne'
  have hBlt : (B.card : ℝ) < (B'.card : ℝ) := Nat.cast_lt.mpr hBlt_nat
  obtain ⟨K, hK_def⟩ : ∃ K : Finset G, K = sumset2 B' B' := ⟨sumset2 B' B', rfl⟩
  rw [← hK_def] at hDiff
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hBne)
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB'ne)
  have h0K : (0 : G) ∈ K := by
    rw [hK_def]; simp only [sumset2, Finset.mem_image₂]
    exact ⟨c₀, hc₀, -c₀, hB'sym c₀ hc₀, by abel⟩
  have hB_sub_KB : B ⊆ sumset2 K B := by
    intro b hb
    simp only [sumset2, Finset.mem_image₂]
    exact ⟨0, h0K, b, hb, zero_add b⟩
  have hKB_card : ((sumset2 K B).card : ℝ) ≤ (17 / 16 : ℝ) * (B.card : ℝ) := by
    have hB_le_KB : B.card ≤ (sumset2 K B).card := Finset.card_le_card hB_sub_KB
    have hsplit : (sumset2 K B).card = B.card + (sumset2 K B \ B).card := by
      rw [Finset.card_sdiff_of_subset hB_sub_KB]; omega
    have h24 : (2 : ℝ) ^ (-(4 : ℤ)) = 1 / 16 := by norm_num
    have hDiff16 : ((sumset2 K B \ B).card : ℝ) ≤ (1 / 16 : ℝ) * (B.card : ℝ) := by
      calc ((sumset2 K B \ B).card : ℝ)
          ≤ (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ) := hDiff
        _ = (1 / 16 : ℝ) * (ν * α) * (B.card : ℝ) := by rw [h24]; ring
        _ ≤ (1 / 16 : ℝ) * 1 * (B.card : ℝ) := by nlinarith [hν_le1, hBpos]
        _ = (1 / 16 : ℝ) * (B.card : ℝ) := by ring
    have hsplitR : ((sumset2 K B).card : ℝ) = (B.card : ℝ) + ((sumset2 K B \ B).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hK_le_KB : K.card ≤ (sumset2 K B).card := by
    have hinc : K.image (· + b₀) ⊆ sumset2 K B := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      simp only [sumset2, Finset.mem_image₂]
      exact ⟨k, hk, b₀, hb₀, rfl⟩
    calc K.card = (K.image (· + b₀)).card := (Finset.card_image_of_injective K (add_left_injective b₀)).symm
      _ ≤ (sumset2 K B).card := Finset.card_le_card hinc
  have hK_lt : (K.card : ℝ) < (17 / 16 : ℝ) * (B'.card : ℝ) := by
    have h1 : (K.card : ℝ) ≤ (sumset2 K B).card := Nat.cast_le.mpr hK_le_KB
    linarith
  have hB'_le_K : B'.card ≤ K.card := by
    have hinc : B'.image (· + c₀) ⊆ K := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hK_def]; simp only [sumset2, Finset.mem_image₂]
      exact ⟨y, hy, c₀, hc₀, rfl⟩
    calc B'.card = (B'.image (· + c₀)).card := (Finset.card_image_of_injective B' (add_left_injective c₀)).symm
      _ ≤ K.card := Finset.card_le_card hinc
  have hK_neg : ∀ u ∈ K, -u ∈ K := by
    intro u hu
    rw [hK_def] at hu ⊢
    simp only [sumset2, Finset.mem_image₂] at hu ⊢
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hu
    exact ⟨-a₁, hB'sym a₁ ha₁, -a₂, hB'sym a₂ ha₂, by abel⟩
  have hK_inter : ∀ u ∈ K, (15 / 16 : ℝ) * (B'.card : ℝ) < ((B' ∩ B'.image (· + u)).card : ℝ) := by
    intro u hu
    rw [hK_def] at hu
    simp only [sumset2, Finset.mem_image₂] at hu
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hu
    have hS1 : B'.image (· + a₁) ⊆ K := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hK_def]; simp only [sumset2, Finset.mem_image₂]; exact ⟨y, hy, a₁, ha₁, rfl⟩
    have hS2 : B'.image (· + (-a₂)) ⊆ K := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hK_def]; simp only [sumset2, Finset.mem_image₂]; exact ⟨y, hy, -a₂, hB'sym a₂ ha₂, rfl⟩
    have hunion : (B'.image (· + a₁) ∪ B'.image (· + (-a₂))).card ≤ K.card :=
      Finset.card_le_card (Finset.union_subset hS1 hS2)
    have hinc_exc := Finset.card_union_add_card_inter (B'.image (· + a₁)) (B'.image (· + (-a₂)))
    have hc1 : (B'.image (· + a₁)).card = B'.card := Finset.card_image_of_injective _ (add_left_injective _)
    have hc2 : (B'.image (· + (-a₂))).card = B'.card := Finset.card_image_of_injective _ (add_left_injective _)
    have hbi : (B'.image (· + a₁) ∩ B'.image (· + (-a₂))).card = (B' ∩ B'.image (· + (a₁ + a₂))).card := by
      have him : (B' ∩ B'.image (· + (a₁ + a₂))).image (· + (-a₂)) =
          B'.image (· + a₁) ∩ B'.image (· + (-a₂)) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_inter]
        constructor
        · rintro ⟨z, ⟨hz1, ⟨w, hw, rfl⟩⟩, rfl⟩
          exact ⟨⟨w, hw, by abel⟩, ⟨w + (a₁ + a₂), hz1, rfl⟩⟩
        · rintro ⟨⟨w, hw, rfl⟩, ⟨z, hz, hzx⟩⟩
          refine ⟨z, ⟨hz, ⟨w, hw, ?_⟩⟩, hzx⟩
          have : w + a₁ + a₂ = z := by
            have htmp : z + -a₂ + a₂ = w + a₁ + a₂ := by rw [hzx]
            simpa [add_assoc] using htmp.symm
          rw [← this]; abel
      rw [← him, Finset.card_image_of_injective _ (add_left_injective _)]
    rw [hc1, hc2, hbi] at hinc_exc
    have h1 : (K.card : ℝ) + ((B' ∩ B'.image (· + (a₁ + a₂))).card : ℝ) ≥ 2 * (B'.card : ℝ) := by
      have : 2 * B'.card ≤ K.card + (B' ∩ B'.image (· + (a₁ + a₂))).card := by omega
      exact_mod_cast this
    linarith
  have hK_add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K := by
    intro u hu v hv
    have h1 := hK_inter u hu
    have h2 := hK_inter (-v) (hK_neg v hv)
    let S₁ := B' ∩ B'.image (· + u)
    let S₂ := B' ∩ B'.image (· + (-v))
    have hunion : (S₁ ∪ S₂).card ≤ B'.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hinc := Finset.card_union_add_card_inter S₁ S₂
    have hpos_inter : 0 < (S₁ ∩ S₂).card := by
      by_contra h0
      have heq0 : (S₁ ∩ S₂).card = 0 := Nat.eq_zero_of_not_pos h0
      rw [heq0, add_zero] at hinc
      have hle : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ (B'.card : ℝ) := by
        have : S₁.card + S₂.card ≤ B'.card := by omega
        exact_mod_cast this
      linarith
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_inter
    rw [Finset.mem_inter] at hw
    have hw1 := (Finset.mem_inter.mp hw.1).2
    have hw2 := (Finset.mem_inter.mp hw.2).2
    obtain ⟨x₁, hx₁, hx₁eq⟩ := Finset.mem_image.mp hw1
    obtain ⟨x₂, hx₂, hx₂eq⟩ := Finset.mem_image.mp hw2
    rw [hK_def]; simp only [sumset2, Finset.mem_image₂]
    refine ⟨x₂, hx₂, -x₁, hB'sym x₁ hx₁, ?_⟩
    have htmp : x₁ + u = x₂ + (-v) := by rw [hx₁eq, hx₂eq]
    calc x₂ + -x₁ = x₂ + (-v) - x₁ + v := by abel
      _ = (x₁ + u) - x₁ + v := by rw [← htmp]
      _ = u + v := by abel
  have hB'_sub : B' ⊆ K.image (· + c₀) := by
    intro x hx
    rw [Finset.mem_image]
    refine ⟨x + (-c₀), ?_, by abel⟩
    rw [hK_def]; simp only [sumset2, Finset.mem_image₂]
    exact ⟨x, hx, -c₀, hB'sym c₀ hc₀, rfl⟩
  have hB_sub : B ⊆ K.image (· + b₀) := by
    intro b₁ hb₁
    by_contra hnot
    have hdisj : Disjoint (K.image (· + b₀)) (K.image (· + b₁)) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hx0
      obtain ⟨k₁, hk₁, heq⟩ := Finset.mem_image.mp hx1
      apply hnot
      rw [Finset.mem_image]
      refine ⟨k₀ + (-k₁), hK_add k₀ hk₀ (-k₁) (hK_neg k₁ hk₁), ?_⟩
      calc k₀ + -k₁ + b₀ = (k₀ + b₀) - k₁ := by abel
        _ = (k₁ + b₁) - k₁ := by rw [← heq]
        _ = b₁ := by abel
    have hu_sub : K.image (· + b₀) ∪ K.image (· + b₁) ⊆ sumset2 K B := by
      refine Finset.union_subset ?_ ?_
      · intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        simp only [sumset2, Finset.mem_image₂]; exact ⟨k, hk, b₀, hb₀, rfl⟩
      · intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        simp only [sumset2, Finset.mem_image₂]; exact ⟨k, hk, b₁, hb₁, rfl⟩
    have h2K : 2 * K.card ≤ (sumset2 K B).card := by
      calc 2 * K.card
          = (K.image (· + b₀)).card + (K.image (· + b₁)).card := by
            rw [Finset.card_image_of_injective _ (add_left_injective _),
                Finset.card_image_of_injective _ (add_left_injective _)]; omega
        _ = (K.image (· + b₀) ∪ K.image (· + b₁)).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (sumset2 K B).card := Finset.card_le_card hu_sub
    have h2KR : 2 * (K.card : ℝ) ≤ ((sumset2 K B).card : ℝ) := by exact_mod_cast h2K
    have hB'leKR : (B'.card : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.mpr hB'_le_K
    linarith
  have hΓ_zero : ∀ γ ∈ Γ, fourierTransform G fBal γ = 0 := by
    intro γ hγ
    have htrivK : ∀ k ∈ K, evalChar γ k = 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨k₀, hk₀, hne1⟩ := hnot
      have hsumK0 : (∑ k ∈ K, evalChar γ k) = 0 := by
        have hshift : (∑ k ∈ K, evalChar γ (k + k₀)) = ∑ k ∈ K, evalChar γ k := by
          refine Finset.sum_bij (fun k _ => k + k₀) (fun k hk => hK_add k hk k₀ hk₀)
            (fun a _ b _ hab => add_right_cancel hab) ?_ (fun _ _ => rfl)
          intro y hy
          exact ⟨y + (-k₀), hK_add y hy (-k₀) (hK_neg k₀ hk₀), by abel⟩
        have hmul : evalChar γ k₀ * (∑ k ∈ K, evalChar γ k) = ∑ k ∈ K, evalChar γ k := by
          rw [Finset.mul_sum, ← hshift]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [evalChar_add_right, mul_comm]
        have hfac : (evalChar γ k₀ - 1) * (∑ k ∈ K, evalChar γ k) = 0 := by
          linear_combination hmul
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
      have hcoset0 : (∑ x ∈ K.image (· + c₀), evalChar γ x) = 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
        simp_rw [evalChar_add_right, ← Finset.sum_mul, hsumK0, zero_mul]
      have hft_eq : fourierTransform G (indFun B') γ =
          - ∑ x ∈ (K.image (· + c₀) \ B'), evalChar γ x := by
        have h1 : fourierTransform G (indFun B') γ = ∑ x ∈ B', evalChar γ x := by
          simp only [fourierTransform, indFun]
          trans ∑ x : G, if x ∈ B' then evalChar γ x else 0
          · refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have h2 : (∑ x ∈ B', evalChar γ x) + (∑ x ∈ (K.image (· + c₀) \ B'), evalChar γ x) = 0 := by
          rw [add_comm, Finset.sum_sdiff hB'_sub, hcoset0]
        rw [h1]
        exact eq_neg_of_add_eq_zero_left h2
      have hnorm_le : ‖fourierTransform G (indFun B') γ‖ ≤ (K.card : ℝ) - (B'.card : ℝ) := by
        rw [hft_eq, norm_neg]
        have hcard_sdiff : ((K.image (· + c₀) \ B').card : ℝ) = (K.card : ℝ) - (B'.card : ℝ) := by
          have h1c : (K.image (· + c₀) \ B').card = (K.image (· + c₀)).card - B'.card :=
            Finset.card_sdiff_of_subset hB'_sub
          have h2c : (K.image (· + c₀)).card = K.card :=
            Finset.card_image_of_injective K (add_left_injective c₀)
          rw [h1c, h2c, Nat.cast_sub hB'_le_K]
        calc ‖∑ x ∈ (K.image (· + c₀) \ B'), evalChar γ x‖
            ≤ ∑ x ∈ (K.image (· + c₀) \ B'), ‖evalChar γ x‖ := norm_sum_le _ _
          _ = ((K.image (· + c₀) \ B').card : ℝ) := by
              simp_rw [evalChar_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = (K.card : ℝ) - (B'.card : ℝ) := hcard_sdiff
      have hhat := hB'hat γ hγ
      have hB'leKB : (B'.card : ℝ) ≤ (17 / 16 : ℝ) * (B.card : ℝ) :=
        le_trans (Nat.cast_le.mpr (le_trans hB'_le_K hK_le_KB)) hKB_card
      have h1 : (K.card : ℝ) - (B'.card : ℝ) < (1 / 16 : ℝ) * (B'.card : ℝ) := by linarith [hK_lt]
      have h2 : (1 / 16 : ℝ) * (B'.card : ℝ) ≤ (17 / 256 : ℝ) * (B.card : ℝ) := by linarith [hB'leKB]
      have h3 : (17 / 256 : ℝ) * (B.card : ℝ) < (2 : ℝ)⁻¹ * (B.card : ℝ) := by linarith [hBpos]
      linarith [hhat, hnorm_le, h1, h2, h3]
    have hconstB : ∀ x ∈ B, evalChar γ x = evalChar γ b₀ := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hB_sub hx)
      rw [evalChar_add_right, htrivK k hk, one_mul]
    have hft_bal : fourierTransform G fBal γ =
        evalChar γ b₀ * ∑ x ∈ B, fBal x := by
      simp only [fourierTransform]
      have hsupp : ∀ x : G, x ∉ B → fBal x * evalChar γ x = 0 := by
        intro x hx; simp [fBal, fExt, extendZero, indFun, hx]
      rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => hsupp x hx), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hconstB x hx, mul_comm]
    have hsum_bal : (∑ x ∈ B, fBal x) = 0 := by
      simp only [fBal, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_f : (∑ x ∈ B, fExt x) = (l1Norm G fExt : ℂ) := by
        rw [hl1_eq, ← Finset.sum_attach B (fun x => fExt x), Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [fExt, extendZero, x.prop]
      have hsum_B : (∑ x ∈ B, indFun B x) = (B.card : ℂ) := by
        trans ∑ _x ∈ B, (1 : ℂ)
        · refine Finset.sum_congr rfl (fun x hx => by simp [indFun, hx])
        · simp
      rw [hsum_f, hsum_B]
      have : ((α : ℂ) * (B.card : ℂ)) = ((α * (B.card : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, hαB, sub_self]
    rw [hft_bal, hsum_bal, mul_zero]
  have hsum0 : (∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero (fun γ hγ => ?_)
    rw [hΓ_zero γ hγ]; simp
  rw [hsum0] at hΓ
  have hpos : 0 < ν * α * l1Norm G fExt * (Fintype.card G : ℝ) := by positivity
  linarith

theorem prove_claim_10 : claim_10 := by
  intro G _ _ B B' Γ _hBne f hf ν
  intro fExt α fBal hΓ hB'sym hB'hat hDiff
  have hlinf_nn : 0 ≤ linfNorm G (convFun G fExt (indFun B')) := linfNorm_nonneg _
  have hfExt_norm : ∀ x : G, ‖fExt x‖ = if hx : x ∈ B then f ⟨x, hx⟩ else 0 := by
    intro x
    simp only [fExt, extendZero]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_of_nonneg (hf ⟨x, hx⟩).1]
    · simp
  have hl1_eq : l1Norm G fExt = ∑ x ∈ B.attach, f x := by
    simp only [l1Norm]
    simp_rw [hfExt_norm]
    trans ∑ x ∈ B, if hx : x ∈ B then f ⟨x, hx⟩ else 0
    · symm
      refine Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => ?_)
      simp [hx]
    · rw [← Finset.sum_attach B (fun x => if hx : x ∈ B then f ⟨x, hx⟩ else 0)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [x.prop]
  have hl1_nn : 0 ≤ l1Norm G fExt := by
    rw [hl1_eq]
    exact Finset.sum_nonneg (fun x _ => (hf x).1)
  have hl1_le : l1Norm G fExt ≤ (B.card : ℝ) := by
    rw [hl1_eq]
    calc (∑ x ∈ B.attach, f x) ≤ ∑ _x ∈ B.attach, (1 : ℝ) :=
          Finset.sum_le_sum (fun x _ => (hf x).2)
      _ = (B.card : ℝ) := by simp
  by_cases htriv : B.card = 0 ∨ B'.card = 0 ∨ l1Norm G fExt = 0
  · rcases htriv with hB0 | hB'0 | hl0
    · have hα0 : α = 0 := by simp [α, hB0]
      rw [hα0]; simpa using hlinf_nn
    · rw [hB'0]; simpa using hlinf_nn
    · have hα0 : α = 0 := by simp [α, hl0]
      rw [hα0]; simpa using hlinf_nn
  push_neg at htriv
  obtain ⟨hBne, hB'ne, hl1ne⟩ := htriv
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBne)
  have hB'pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB'ne)
  have hl1pos : 0 < l1Norm G fExt := lt_of_le_of_ne hl1_nn (Ne.symm hl1ne)
  have hαpos : 0 < α := div_pos hl1pos hBpos
  have hαle1 : α ≤ 1 := (div_le_one hBpos).mpr hl1_le
  have hαB : α * (B.card : ℝ) = l1Norm G fExt := div_mul_cancel₀ _ hBpos.ne'
  have hν_nn : 0 ≤ ν := by
    have h0 : (0 : ℝ) ≤ ((sumset2 (sumset2 B' B') B \ B).card : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ) := le_trans h0 hDiff
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(4 : ℤ)) * α * (B.card : ℝ) := by positivity
    nlinarith
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  -- Real sum of f * B'
  have hconv_sum : (∑ x : G, (convFun G fExt (indFun B') x).re) = l1Norm G fExt * (B'.card : ℝ) := by
    simp only [convFun, Complex.re_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ y : G, (∑ x : G, (fExt (x - y) * indFun B' y).re) =
        if y ∈ B' then l1Norm G fExt else 0 := by
      intro y
      simp only [indFun]
      split_ifs with hy
      · simp only [mul_one]
        have hre : (∑ x : G, (fExt (x - y)).re) = ∑ u : G, (fExt u).re :=
          Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
        rw [hre, l1Norm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hfExt_norm]
        simp only [fExt, extendZero]
        split_ifs with hu
        · simp
        · simp
      · simp
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    ring
  -- Subcase ν = 0
  by_cases hν0 : ν = 0
  · rw [hν0] at hDiff ⊢
    have hdiff0 : sumset2 (sumset2 B' B') B \ B = ∅ := by
      rw [← Finset.card_eq_zero]
      have hle : ((sumset2 (sumset2 B' B') B \ B).card : ℝ) ≤ 0 := by simpa using hDiff
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    have hsub : sumset2 (sumset2 B' B') B ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hdiff0
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB'ne)
    have hBB'_le : (sumset2 B B').card ≤ B.card := by
      have hinc : sumset2 B B' ⊆ B.image (· + b₀) := by
        intro x hx
        simp only [sumset2, Finset.mem_image₂] at hx
        obtain ⟨b, hb, b₁, hb₁, rfl⟩ := hx
        rw [Finset.mem_image]
        refine ⟨b + b₁ - b₀, ?_, by abel⟩
        apply hsub
        simp only [sumset2, Finset.mem_image₂]
        refine ⟨b₁ + (-b₀), ⟨b₁, hb₁, -b₀, hB'sym b₀ hb₀, rfl⟩, b, hb, by abel⟩
      calc (sumset2 B B').card ≤ (B.image (· + b₀)).card := Finset.card_le_card hinc
        _ ≤ B.card := Finset.card_image_le
    have hsupp : ∀ x : G, x ∉ sumset2 B B' → (convFun G fExt (indFun B') x).re = 0 := by
      intro x hx
      simp only [convFun, Complex.re_sum]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      simp only [fExt, extendZero, indFun]
      split_ifs with h1 h2
      · exfalso; apply hx
        simp only [sumset2, Finset.mem_image₂]
        exact ⟨x - y, h1, y, h2, by abel⟩
      · simp
      · simp
      · simp
    have hsum_le : l1Norm G fExt * (B'.card : ℝ) ≤
        ((sumset2 B B').card : ℝ) * linfNorm G (convFun G fExt (indFun B')) := by
      rw [← hconv_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (sumset2 B B')) (fun x _ hx => hsupp x hx)]
      calc (∑ x ∈ sumset2 B B', (convFun G fExt (indFun B') x).re)
          ≤ ∑ x ∈ sumset2 B B', linfNorm G (convFun G fExt (indFun B')) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            exact le_trans (Complex.re_le_norm _) (le_linfNorm _ x)
        _ = ((sumset2 B B').card : ℝ) * linfNorm G (convFun G fExt (indFun B')) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hleB : ((sumset2 B B').card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hBB'_le
    have hstep : α * (B.card : ℝ) * (B'.card : ℝ) ≤
        (B.card : ℝ) * linfNorm G (convFun G fExt (indFun B')) := by
      rw [hαB]
      exact le_trans hsum_le (mul_le_mul_of_nonneg_right hleB hlinf_nn)
    have hres : α * (B'.card : ℝ) ≤ linfNorm G (convFun G fExt (indFun B')) := by
      nlinarith
    linarith
  have hνpos : 0 < ν := lt_of_le_of_ne hν_nn (Ne.symm hν0)
  -- Bound ν * α ≤ 1 - α via Parseval on fBal
  have hνα_le : ν * α ≤ 1 - α := by
    letI : Fintype (DualGroup G) := dualFintype G
    have hpar := parseval_norm_sq G fBal
    have hsub_sum : (∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2) ≤
        ∑ γ : DualGroup G, ‖fourierTransform G fBal γ‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hfBal_l2 : (∑ x : G, ‖fBal x‖ ^ 2) ≤ (1 - α) * l1Norm G fExt := by
      have hterm : ∀ x : G, ‖fBal x‖ ^ 2 ≤
          if hx : x ∈ B then f ⟨x, hx⟩ - 2 * α * f ⟨x, hx⟩ + α ^ 2 else 0 := by
        intro x
        simp only [fBal, fExt, extendZero, indFun]
        split_ifs with hx
        · have hre : ((f ⟨x, hx⟩ : ℂ) - (α : ℂ) * 1) = (((f ⟨x, hx⟩ - α : ℝ) : ℂ)) := by
            push_cast; ring
          rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hfx := hf ⟨x, hx⟩
          nlinarith
        · simp
      calc (∑ x : G, ‖fBal x‖ ^ 2)
          ≤ ∑ x : G, (if hx : x ∈ B then f ⟨x, hx⟩ - 2 * α * f ⟨x, hx⟩ + α ^ 2 else 0) :=
            Finset.sum_le_sum (fun x _ => hterm x)
        _ = ∑ x ∈ B.attach, (f x - 2 * α * f x + α ^ 2) := by
            trans ∑ x ∈ B, if hx : x ∈ B then f ⟨x, hx⟩ - 2 * α * f ⟨x, hx⟩ + α ^ 2 else 0
            · symm; refine Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => by simp [hx])
            · rw [← Finset.sum_attach B]
              refine Finset.sum_congr rfl (fun x _ => by simp [x.prop])
        _ = (1 - 2 * α) * l1Norm G fExt + α ^ 2 * (B.card : ℝ) := by
            rw [hl1_eq]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
            ring
        _ = (1 - α) * l1Norm G fExt := by
            have : α ^ 2 * (B.card : ℝ) = α * l1Norm G fExt := by
              rw [sq, mul_assoc, hαB]
            linarith
    have hchain : ν * α * l1Norm G fExt * (Fintype.card G : ℝ) ≤
        (Fintype.card G : ℝ) * ((1 - α) * l1Norm G fExt) := by
      calc ν * α * l1Norm G fExt * (Fintype.card G : ℝ)
          ≤ ∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2 := hΓ
        _ ≤ ∑ γ : DualGroup G, ‖fourierTransform G fBal γ‖ ^ 2 := hsub_sum
        _ = (Fintype.card G : ℝ) * ∑ x : G, ‖fBal x‖ ^ 2 := hpar
        _ ≤ (Fintype.card G : ℝ) * ((1 - α) * l1Norm G fExt) :=
            mul_le_mul_of_nonneg_left hfBal_l2 hNpos.le
    have hprod_pos : 0 < l1Norm G fExt * (Fintype.card G : ℝ) := mul_pos hl1pos hNpos
    nlinarith
  -- Split into |B'| ≤ |B| vs |B| < |B'|
  by_cases hcard_le : B'.card ≤ B.card
  · -- Case 1: |B'| ≤ |B|, Bloom's Parseval proof
    letI : Fintype (DualGroup G) := dualFintype G
    have hB'le : (B'.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hcard_le
    have hconv_l2 : (2 : ℝ) ^ (-(2 : ℤ)) * ν * α * l1Norm G fExt * (B'.card : ℝ) ^ 2 ≤
        ∑ x : G, ‖convFun G fBal (indFun B') x‖ ^ 2 := by
      have hpar := parseval_norm_sq G (convFun G fBal (indFun B'))
      have h1 : (2 : ℝ) ^ (-(2 : ℤ)) * ν * α * l1Norm G fExt * (B'.card : ℝ) ^ 2 *
            (Fintype.card G : ℝ) ≤
          ∑ γ : DualGroup G, ‖fourierTransform G (convFun G fBal (indFun B')) γ‖ ^ 2 := by
        calc (2 : ℝ) ^ (-(2 : ℤ)) * ν * α * l1Norm G fExt * (B'.card : ℝ) ^ 2 *
              (Fintype.card G : ℝ)
            = ((2 : ℝ)⁻¹ * (B'.card : ℝ)) ^ 2 * (ν * α * l1Norm G fExt * (Fintype.card G : ℝ)) := by
              norm_num; ring
          _ ≤ ((2 : ℝ)⁻¹ * (B'.card : ℝ)) ^ 2 * ∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hΓ (sq_nonneg _)
          _ = ∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2 * ((2 : ℝ)⁻¹ * (B'.card : ℝ)) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          _ ≤ ∑ γ ∈ Γ, ‖fourierTransform G fBal γ‖ ^ 2 *
                ‖fourierTransform G (indFun B') γ‖ ^ 2 := by
              refine Finset.sum_le_sum (fun γ hγ => ?_)
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hge : (2 : ℝ)⁻¹ * (B'.card : ℝ) ≤ ‖fourierTransform G (indFun B') γ‖ :=
                le_trans (by nlinarith) (hB'hat γ hγ)
              nlinarith
          _ = ∑ γ ∈ Γ, ‖fourierTransform G (convFun G fBal (indFun B')) γ‖ ^ 2 := by
              refine Finset.sum_congr rfl (fun γ _ => ?_)
              rw [fourier_conv, norm_mul, mul_pow]
          _ ≤ ∑ γ : DualGroup G, ‖fourierTransform G (convFun G fBal (indFun B')) γ‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      rw [hpar] at h1
      nlinarith
    -- Expand ‖(f * B')(x) - α (B * B')(x)‖^2
    let fC : G → ℝ := fun x => (convFun G fExt (indFun B') x).re
    let BC : G → ℝ := fun x => (convFun G (indFun B) (indFun B') x).re
    have hfC_nn : ∀ x, 0 ≤ fC x := fun x => (conv_indFun_nonneg_real B B' f (fun y => (hf y).1) x).2
    have hBC_nn : ∀ x, 0 ≤ BC x := by
      intro x
      simp only [BC, convFun, Complex.re_sum, indFun]
      refine Finset.sum_nonneg (fun y _ => ?_)
      split_ifs <;> norm_num
    have hBC_le : ∀ x, BC x ≤ (B'.card : ℝ) := by
      intro x
      simp only [BC, convFun, Complex.re_sum, indFun]
      calc (∑ y : G, ((if x - y ∈ B then (1 : ℂ) else 0) * (if y ∈ B' then 1 else 0)).re)
          ≤ ∑ y : G, if y ∈ B' then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            split_ifs <;> norm_num
        _ = (B'.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
    have hBC_sum : (∑ x : G, BC x) = (B.card : ℝ) * (B'.card : ℝ) := by
      simp only [BC, convFun, Complex.re_sum]
      rw [Finset.sum_comm]
      have hin : ∀ y : G, (∑ x : G, (indFun B (x - y) * indFun B' y).re) =
          if y ∈ B' then (B.card : ℝ) else 0 := by
        intro y
        simp only [indFun]
        split_ifs with hy
        · simp only [mul_one]
          have hre : (∑ x : G, (if x - y ∈ B then (1 : ℂ) else 0).re) =
              ∑ u : G, (if u ∈ B then (1 : ℝ) else 0) :=
            Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by
              change (if x - y ∈ B then (1 : ℂ) else 0).re = if x - y ∈ B then (1 : ℝ) else 0
              split_ifs <;> simp)
          rw [hre, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        · simp
      simp_rw [hin]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hBC_l2 : (∑ x : G, (BC x) ^ 2) ≤ (B.card : ℝ) * (B'.card : ℝ) ^ 2 := by
      calc (∑ x : G, (BC x) ^ 2)
          ≤ ∑ x : G, (B'.card : ℝ) * BC x := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            rw [sq]; exact mul_le_mul_of_nonneg_right (hBC_le x) (hBC_nn x)
        _ = (B'.card : ℝ) * ∑ x : G, BC x := by rw [← Finset.mul_sum]
        _ = (B.card : ℝ) * (B'.card : ℝ) ^ 2 := by rw [hBC_sum]; ring
    have hexp_sq : ∀ x : G,
        ‖convFun G fBal (indFun B') x‖ ^ 2 = (fC x) ^ 2 + α ^ 2 * (BC x) ^ 2 - 2 * α * (BC x * fC x) := by
      intro x
      have hconv_eq : convFun G fBal (indFun B') x =
          (((fC x - α * BC x : ℝ) : ℂ)) := by
        have h1 : convFun G fBal (indFun B') x =
            convFun G fExt (indFun B') x - (α : ℂ) * convFun G (indFun B) (indFun B') x := by
          simp only [convFun, fBal, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [h1]
        have him1 := (conv_indFun_nonneg_real B B' f (fun y => (hf y).1) x).1
        have him2 : (convFun G (indFun B) (indFun B') x).im = 0 := by
          simp only [convFun, Complex.im_sum, indFun]
          refine Finset.sum_eq_zero (fun y _ => ?_); split_ifs <;> simp
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, fC, BC]
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            him2, mul_zero, zero_mul, sub_zero, add_zero]
          exact him1
      rw [hconv_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    -- Lower bound ∑ x, BC x * fC x ≥ (1 - 2^{-4} ν) * l1Norm * |B'|^2
    have hcross : (1 - (2 : ℝ) ^ (-(4 : ℤ)) * ν) * l1Norm G fExt * (B'.card : ℝ) ^ 2 ≤
        ∑ x : G, BC x * fC x := by
      -- Rewrite ∑ x, BC x * fC x = ∑ y₁ ∈ B', ∑ y₂ ∈ B', ∑ z ∈ B, (fExt (z + y₁ - y₂)).re
      have hrew : (∑ x : G, BC x * fC x) =
          ∑ y₁ ∈ B', ∑ y₂ ∈ B', ∑ z ∈ B, (fExt (z + y₁ - y₂)).re := by
        have hBC_eq : ∀ x : G, BC x = ∑ y₁ ∈ B', if x - y₁ ∈ B then (1 : ℝ) else 0 := by
          intro x
          simp only [BC, convFun, Complex.re_sum, indFun]
          trans ∑ y₁ : G, if y₁ ∈ B' then (if x - y₁ ∈ B then (1 : ℝ) else 0) else 0
          · refine Finset.sum_congr rfl (fun y₁ _ => ?_); split_ifs <;> simp
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hfC_eq : ∀ x : G, fC x = ∑ y₂ ∈ B', (fExt (x - y₂)).re := by
          intro x
          simp only [fC, convFun, Complex.re_sum, indFun]
          trans ∑ y₂ : G, if y₂ ∈ B' then (fExt (x - y₂)).re else 0
          · refine Finset.sum_congr rfl (fun y₂ _ => ?_); split_ifs <;> simp
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp_rw [hBC_eq, hfC_eq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y₂ _ => ?_)
        have hshift : (∑ x : G, (if x - y₁ ∈ B then (1 : ℝ) else 0) * (fExt (x - y₂)).re) =
            ∑ z : G, (if z ∈ B then (1 : ℝ) else 0) * (fExt (z + y₁ - y₂)).re := by
          refine Fintype.sum_equiv (Equiv.subRight y₁) _ _ (fun x => ?_)
          simp only [Equiv.subRight_apply]
          have : x - y₁ + y₁ - y₂ = x - y₂ := by abel
          rw [this]
        rw [hshift]
        trans ∑ z : G, if z ∈ B then (fExt (z + y₁ - y₂)).re else 0
        · refine Finset.sum_congr rfl (fun z _ => ?_); split_ifs <;> simp
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrew]
      have hpair : ∀ y₁ ∈ B', ∀ y₂ ∈ B',
          l1Norm G fExt - (2 : ℝ) ^ (-(4 : ℤ)) * ν * l1Norm G fExt ≤
            ∑ z ∈ B, (fExt (z + y₁ - y₂)).re := by
        intro y₁ hy₁ y₂ hy₂
        have hall : (∑ z : G, (fExt (z + y₁ - y₂)).re) = l1Norm G fExt := by
          have h1 : (∑ z : G, (fExt (z + y₁ - y₂)).re) = ∑ u : G, (fExt u).re :=
            Fintype.sum_equiv (Equiv.addRight (y₁ - y₂)) _ _ (fun z => by
              change (fExt (z + y₁ - y₂)).re = (fExt (z + (y₁ - y₂))).re
              congr 2; abel)
          rw [h1, l1Norm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [hfExt_norm]
          simp only [fExt, extendZero]
          split_ifs <;> simp
        have hcomp : (∑ z : G, (fExt (z + y₁ - y₂)).re) =
            (∑ z ∈ B, (fExt (z + y₁ - y₂)).re) +
            ∑ z ∈ (Finset.univ \ B), (fExt (z + y₁ - y₂)).re := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff)]
          have : B ∪ (Finset.univ \ B) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
          rw [this]
        have hout : (∑ z ∈ (Finset.univ \ B), (fExt (z + y₁ - y₂)).re) ≤
            ((sumset2 (sumset2 B' B') B \ B).card : ℝ) := by
          have hle1 : (∑ z ∈ (Finset.univ \ B), (fExt (z + y₁ - y₂)).re) ≤
              ∑ z ∈ (Finset.univ \ B),
                if z ∈ sumset2 (sumset2 B' B') B \ B then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun z hz => ?_)
            have hzB : z ∉ B := (Finset.mem_sdiff.mp hz).2
            simp only [fExt, extendZero]
            split_ifs with h1 h2
            · exact (hf ⟨z + y₁ - y₂, h1⟩).2
            · exfalso; apply h2
              rw [Finset.mem_sdiff]
              refine ⟨?_, hzB⟩
              simp only [sumset2, Finset.mem_image₂]
              refine ⟨(-y₁) + y₂, ⟨-y₁, hB'sym y₁ hy₁, y₂, hy₂, rfl⟩, z + y₁ - y₂, h1, by abel⟩
            · norm_num
            · norm_num
          calc (∑ z ∈ (Finset.univ \ B), (fExt (z + y₁ - y₂)).re)
              ≤ ∑ z ∈ (Finset.univ \ B),
                  if z ∈ sumset2 (sumset2 B' B') B \ B then (1 : ℝ) else 0 := hle1
            _ ≤ ∑ z : G, if z ∈ sumset2 (sumset2 B' B') B \ B then (1 : ℝ) else 0 :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> norm_num)
            _ = ((sumset2 (sumset2 B' B') B \ B).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                    Finset.sum_const, nsmul_eq_mul, mul_one]
        have hDiff' : ((sumset2 (sumset2 B' B') B \ B).card : ℝ) ≤
            (2 : ℝ) ^ (-(4 : ℤ)) * ν * l1Norm G fExt := by
          calc ((sumset2 (sumset2 B' B') B \ B).card : ℝ)
              ≤ (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ) := hDiff
            _ = (2 : ℝ) ^ (-(4 : ℤ)) * ν * l1Norm G fExt := by rw [mul_assoc, hαB]
        linarith
      calc (1 - (2 : ℝ) ^ (-(4 : ℤ)) * ν) * l1Norm G fExt * (B'.card : ℝ) ^ 2
          = ∑ _y₁ ∈ B', ∑ _y₂ ∈ B', (l1Norm G fExt - (2 : ℝ) ^ (-(4 : ℤ)) * ν * l1Norm G fExt) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ y₁ ∈ B', ∑ y₂ ∈ B', ∑ z ∈ B, (fExt (z + y₁ - y₂)).re :=
            Finset.sum_le_sum (fun y₁ hy₁ => Finset.sum_le_sum (fun y₂ hy₂ => hpair y₁ hy₁ y₂ hy₂))
    -- Combine to lower bound ∑ x, (fC x)^2
    have hfC_l2 : (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * l1Norm G fExt * (B'.card : ℝ) ^ 2 ≤
        ∑ x : G, (fC x) ^ 2 := by
      simp_rw [hexp_sq] at hconv_l2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hconv_l2
      have hα2 : α ^ 2 * ∑ x : G, (BC x) ^ 2 ≤ α * l1Norm G fExt * (B'.card : ℝ) ^ 2 := by
        calc α ^ 2 * ∑ x : G, (BC x) ^ 2
            ≤ α ^ 2 * ((B.card : ℝ) * (B'.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hBC_l2 (sq_nonneg α)
          _ = α * l1Norm G fExt * (B'.card : ℝ) ^ 2 := by
              rw [sq, mul_assoc, ← mul_assoc α (B.card : ℝ), hαB]; ring
      have hcross2 : 2 * α * ((1 - (2 : ℝ) ^ (-(4 : ℤ)) * ν) * l1Norm G fExt * (B'.card : ℝ) ^ 2) ≤
          2 * α * ∑ x : G, BC x * fC x :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
      have h22 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
      have h24 : (2 : ℝ) ^ (-(4 : ℤ)) = 1 / 16 := by norm_num
      have h23 : (2 : ℝ) ^ (-(3 : ℤ)) = 1 / 8 := by norm_num
      rw [h22] at hconv_l2
      rw [h24] at hcross2
      rw [h23]
      nlinarith
    -- Upper bound ∑ x, (fC x)^2 ≤ linfNorm * l1Norm * |B'|
    have hfC_ub : (∑ x : G, (fC x) ^ 2) ≤
        linfNorm G (convFun G fExt (indFun B')) * (l1Norm G fExt * (B'.card : ℝ)) := by
      calc (∑ x : G, (fC x) ^ 2)
          ≤ ∑ x : G, linfNorm G (convFun G fExt (indFun B')) * fC x := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            rw [sq]
            exact mul_le_mul_of_nonneg_right
              (le_trans (Complex.re_le_norm _) (le_linfNorm _ x)) (hfC_nn x)
        _ = linfNorm G (convFun G fExt (indFun B')) * ∑ x : G, fC x := by rw [← Finset.mul_sum]
        _ = linfNorm G (convFun G fExt (indFun B')) * (l1Norm G fExt * (B'.card : ℝ)) := by
            rw [hconv_sum]
    have hdenom_pos : 0 < l1Norm G fExt * (B'.card : ℝ) := mul_pos hl1pos hB'pos
    nlinarith
  · -- Case 2: |B| < |B'| and ν > 0 -> contradiction via subgroup K = B' + B'
    exact False.elim (claim_10_lt_case B B' Γ f ν hBne hB'ne (not_le.mp hcard_le)
      hνpos hαpos (by linarith) hl1_eq hl1pos hΓ hB'sym hB'hat hDiff)

-- ============================================================
-- Proof of claim_11 (Lemma 7.1: Bourgain's regular Bohr set lemma)
-- ============================================================

private lemma bohr_card_mono {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 ≤ ρ γ) {s t : ℝ} (hst : s ≤ t) :
    (bohrSetZModFin Γ (fun γ => s * ρ γ)).card ≤ (bohrSetZModFin Γ (fun γ => t * ρ γ)).card := by
  refine Finset.card_le_card (fun n hn => ?_)
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
  intro γ hγ
  exact lt_of_lt_of_le (hn γ hγ) (mul_le_mul_of_nonneg_right hst (hρ γ hγ))

/-- Elementary 2D box-covering bound: |B(1)| ≤ 32^d * |B(1/2)| (for ρ > 0 on Γ). -/
private lemma bohr_doubling_32 {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ) :
    (bohrSetZModFin Γ ρ).card ≤ 32 ^ Γ.card * (bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) * ρ γ)).card := by
  let Box := ∀ _γ : Γ, Fin 4 × Fin 8
  have hBox_card : Fintype.card Box = 32 ^ Γ.card := by
    simp [Box, Fintype.card_pi, Fintype.card_prod]
  let φ : ZMod N → Box := fun n γ =>
    let z := evalChar γ.val n
    let r := ρ γ.val
    let i := min 3 ⌊4 * (z.re - (1 - r)) / r⌋₊
    let j := min 7 ⌊4 * (z.im + r) / r⌋₊
    (⟨i, by omega⟩, ⟨j, by omega⟩)
  let B1 := bohrSetZModFin Γ ρ
  let Bhalf := bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) * ρ γ)
  have hfiber : ∀ b : Box, (B1.filter (fun n => φ n = b)).card ≤ Bhalf.card := by
    intro b
    by_cases hne : (B1.filter (fun n => φ n = b)).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      have hn₀_mem : n₀ ∈ B1 := (Finset.mem_filter.mp hn₀).1
      have hn₀_phi : φ n₀ = b := (Finset.mem_filter.mp hn₀).2
      have hinc : (B1.filter (fun n => φ n = b)).image (· - n₀) ⊆ Bhalf := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        have hn_mem : n ∈ B1 := (Finset.mem_filter.mp hn).1
        have hn_phi : φ n = b := (Finset.mem_filter.mp hn).2
        simp only [Bhalf, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
        intro γ hγ
        have hn1 : ‖evalChar γ n - 1‖ < ρ γ := (Finset.mem_filter.mp hn_mem).2 γ hγ
        have hn0 : ‖evalChar γ n₀ - 1‖ < ρ γ := (Finset.mem_filter.mp hn₀_mem).2 γ hγ
        have hr : 0 < ρ γ := hρ γ hγ
        -- Same box for n and n₀ at γ
        have heq_box : φ n ⟨γ, hγ⟩ = φ n₀ ⟨γ, hγ⟩ := by rw [hn_phi, hn₀_phi]
        have hi_eq : min 3 ⌊4 * ((evalChar γ n).re - (1 - ρ γ)) / ρ γ⌋₊ =
            min 3 ⌊4 * ((evalChar γ n₀).re - (1 - ρ γ)) / ρ γ⌋₊ :=
          congrArg (fun p => p.1.val) heq_box
        have hj_eq : min 7 ⌊4 * ((evalChar γ n).im + ρ γ) / ρ γ⌋₊ =
            min 7 ⌊4 * ((evalChar γ n₀).im + ρ γ) / ρ γ⌋₊ :=
          congrArg (fun p => p.2.val) heq_box
        have hre_bd : ∀ m : ZMod N, ‖evalChar γ m - 1‖ < ρ γ →
            0 < 4 * ((evalChar γ m).re - (1 - ρ γ)) / ρ γ ∧
            4 * ((evalChar γ m).re - (1 - ρ γ)) / ρ γ ≤ 4 := by
          intro m hm
          have h1 : |(evalChar γ m).re - 1| < ρ γ := by
            calc |(evalChar γ m).re - 1| = |(evalChar γ m - 1).re| := by simp
              _ ≤ ‖evalChar γ m - 1‖ := Complex.abs_re_le_norm _
              _ < ρ γ := hm
          have h2 : (evalChar γ m).re ≤ 1 := by
            calc (evalChar γ m).re ≤ |(evalChar γ m).re| := le_abs_self _
              _ ≤ ‖evalChar γ m‖ := Complex.abs_re_le_norm _
              _ = 1 := evalChar_norm γ m
          have h3 : 1 - ρ γ < (evalChar γ m).re := by linarith [(abs_lt.mp h1).1]
          constructor
          · exact div_pos (by linarith) hr
          · rw [div_le_iff₀ hr]; linarith
        have him_bd : ∀ m : ZMod N, ‖evalChar γ m - 1‖ < ρ γ →
            0 < 4 * ((evalChar γ m).im + ρ γ) / ρ γ ∧
            4 * ((evalChar γ m).im + ρ γ) / ρ γ < 8 := by
          intro m hm
          have h1 : |(evalChar γ m).im| < ρ γ := by
            calc |(evalChar γ m).im| = |(evalChar γ m - 1).im| := by simp
              _ ≤ ‖evalChar γ m - 1‖ := Complex.abs_im_le_norm _
              _ < ρ γ := hm
          have h2 := abs_lt.mp h1
          constructor
          · exact div_pos (by linarith) hr
          · rw [div_lt_iff₀ hr]; linarith
        have hre_n := hre_bd n hn1
        have hre_0 := hre_bd n₀ hn0
        have him_n := him_bd n hn1
        have him_0 := him_bd n₀ hn0
        -- Distance in re ≤ ρ γ / 4, distance in im ≤ ρ γ / 4
        have hre_diff : |(evalChar γ n).re - (evalChar γ n₀).re| ≤ ρ γ / 4 := by
          let u := 4 * ((evalChar γ n).re - (1 - ρ γ)) / ρ γ
          let v := 4 * ((evalChar γ n₀).re - (1 - ρ γ)) / ρ γ
          have huv : |u - v| ≤ 1 := by
            have hfu : ⌊u⌋₊ ≤ 4 := Nat.floor_le_of_le hre_n.2
            have hfv : ⌊v⌋₊ ≤ 4 := Nat.floor_le_of_le hre_0.2
            have humin : ((min 3 ⌊u⌋₊ : ℕ) : ℝ) ≤ u ∧ u ≤ ((min 3 ⌊u⌋₊ : ℕ) : ℝ) + 1 := by
              by_cases hu4 : ⌊u⌋₊ = 4
              · have hu_eq : u = 4 := le_antisymm hre_n.2 (by
                  have := (Nat.le_floor_iff hre_n.1.le).mp (show 4 ≤ ⌊u⌋₊ by omega)
                  exact_mod_cast this)
                rw [hu4, hu_eq]; norm_num
              · have hlt4 : ⌊u⌋₊ ≤ 3 := by omega
                rw [Nat.min_eq_right hlt4]
                exact ⟨Nat.floor_le hre_n.1.le, (Nat.lt_floor_add_one u).le⟩
            have hvmin : ((min 3 ⌊v⌋₊ : ℕ) : ℝ) ≤ v ∧ v ≤ ((min 3 ⌊v⌋₊ : ℕ) : ℝ) + 1 := by
              by_cases hv4 : ⌊v⌋₊ = 4
              · have hv_eq : v = 4 := le_antisymm hre_0.2 (by
                  have := (Nat.le_floor_iff hre_0.1.le).mp (show 4 ≤ ⌊v⌋₊ by omega)
                  exact_mod_cast this)
                rw [hv4, hv_eq]; norm_num
              · have hlt4 : ⌊v⌋₊ ≤ 3 := by omega
                rw [Nat.min_eq_right hlt4]
                exact ⟨Nat.floor_le hre_0.1.le, (Nat.lt_floor_add_one v).le⟩
            have heqR : ((min 3 ⌊u⌋₊ : ℕ) : ℝ) = ((min 3 ⌊v⌋₊ : ℕ) : ℝ) := by exact_mod_cast hi_eq
            rw [abs_le]; constructor <;> linarith
          have hsub : u - v = 4 * ((evalChar γ n).re - (evalChar γ n₀).re) / ρ γ := by
            simp only [u, v]; ring
          rw [hsub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hr,
            div_le_iff₀ hr] at huv
          linarith
        have him_diff : |(evalChar γ n).im - (evalChar γ n₀).im| ≤ ρ γ / 4 := by
          let u := 4 * ((evalChar γ n).im + ρ γ) / ρ γ
          let v := 4 * ((evalChar γ n₀).im + ρ γ) / ρ γ
          have hfu : ⌊u⌋₊ ≤ 7 := by
            have : ⌊u⌋₊ < 8 := (Nat.floor_lt him_n.1.le).mpr him_n.2
            omega
          have hfv : ⌊v⌋₊ ≤ 7 := by
            have : ⌊v⌋₊ < 8 := (Nat.floor_lt him_0.1.le).mpr him_0.2
            omega
          have heq_fl : ⌊u⌋₊ = ⌊v⌋₊ := by
            have hj' : min 7 ⌊u⌋₊ = min 7 ⌊v⌋₊ := hj_eq
            rwa [Nat.min_eq_right hfu, Nat.min_eq_right hfv] at hj'
          have huv : |u - v| ≤ 1 := by
            have hu1 := Nat.floor_le him_n.1.le
            have hu2 := (Nat.lt_floor_add_one u).le
            have hv1 := Nat.floor_le him_0.1.le
            have hv2 := (Nat.lt_floor_add_one v).le
            have heqR : (⌊u⌋₊ : ℝ) = (⌊v⌋₊ : ℝ) := by exact_mod_cast heq_fl
            rw [abs_le]; constructor <;> linarith
          have hsub : u - v = 4 * ((evalChar γ n).im - (evalChar γ n₀).im) / ρ γ := by
            simp only [u, v]; ring
          rw [hsub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hr,
            div_le_iff₀ hr] at huv
          linarith
        -- Now ‖evalChar γ (n - n₀) - 1‖ = ‖evalChar γ n - evalChar γ n₀‖ < ρ γ / 2
        have hnorm_eq : ‖evalChar γ (n - n₀) - 1‖ = ‖evalChar γ n - evalChar γ n₀‖ := by
          have hfac : evalChar γ n - evalChar γ n₀ = (evalChar γ (n - n₀) - 1) * evalChar γ n₀ := by
            rw [sub_mul, one_mul, evalChar_sub_right, mul_assoc, Complex.star_def,
              Complex.conj_mul', evalChar_norm]
            simp
          rw [hfac, norm_mul, evalChar_norm, mul_one]
        rw [hnorm_eq]
        have hsq : ‖evalChar γ n - evalChar γ n₀‖ ^ 2 < ((1 / 2 : ℝ) * ρ γ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im]
          have hre_sq : ((evalChar γ n).re - (evalChar γ n₀).re) ^ 2 ≤ (ρ γ / 4) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((evalChar γ n).re - (evalChar γ n₀).re)]
          have him_sq : ((evalChar γ n).im - (evalChar γ n₀).im) ^ 2 ≤ (ρ γ / 4) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((evalChar γ n).im - (evalChar γ n₀).im)]
          nlinarith
        nlinarith [norm_nonneg (evalChar γ n - evalChar γ n₀)]
      calc (B1.filter (fun n => φ n = b)).card
          = ((B1.filter (fun n => φ n = b)).image (· - n₀)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)).symm
        _ ≤ Bhalf.card := Finset.card_le_card hinc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc B1.card
      = ∑ b : Box, (B1.filter (fun n => φ n = b)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun n _ => Finset.mem_univ (φ n))]
    _ ≤ ∑ _b : Box, Bhalf.card := Finset.sum_le_sum (fun b _ => hfiber b)
    _ = Fintype.card Box * Bhalf.card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 32 ^ Γ.card * Bhalf.card := by rw [hBox_card]

/-- 1D greedy chain lemma: a finite open cover of [u, v] yields two pairwise-disjoint sorted lists
whose total length is at least v - u. -/
private def IsSortedDisjoint (L : List (ℝ × ℝ)) (lb : ℝ) : Prop :=
  match L with
  | [] => True
  | p :: ps => lb ≤ p.1 ∧ p.1 < p.2 ∧ IsSortedDisjoint ps p.2

private lemma sum_sorted_disjoint_mono {g : ℝ → ℝ} (hg : Monotone g)
    {L : List (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b) (hs : IsSortedDisjoint L a)
    (hub : ∀ p ∈ L, p.2 ≤ b) :
    (L.map (fun p => g p.2 - g p.1)).sum ≤ g b - g a := by
  induction L generalizing a with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    linarith [hg hab]
  | cons p ps ih =>
    obtain ⟨hap, hp12, hps⟩ := hs
    have hp2b : p.2 ≤ b := hub p (List.mem_cons_self ..)
    have hrest := ih hp2b hps (fun q hq => hub q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons, List.sum_cons]
    have hga : g a ≤ g p.1 := hg hap
    linarith

private lemma greedy_two_chains (n : ℕ) :
    ∀ (F : Finset (ℝ × ℝ)) (u_prev u v : ℝ),
      F.card ≤ n →
      u_prev ≤ u →
      (∀ p ∈ F, u_prev ≤ p.1) →
      (∀ x : ℝ, u ≤ x → x ≤ v → ∃ p ∈ F, p.1 < x ∧ x < p.2) →
      ∃ L₁ L₂ : List (ℝ × ℝ),
        (∀ p ∈ L₁, p ∈ F) ∧ (∀ p ∈ L₂, p ∈ F) ∧
        IsSortedDisjoint L₁ u_prev ∧ IsSortedDisjoint L₂ u ∧
        (L₁.map (fun p => p.2 - p.1)).sum + (L₂.map (fun p => p.2 - p.1)).sum ≥ v - u := by
  induction n with
  | zero =>
    intro F u_prev u v hcard _ _ hcov
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    by_cases huv : u ≤ v
    · exfalso
      obtain ⟨p, hp, _⟩ := hcov u le_rfl huv
      rw [hF0] at hp; exact Finset.notMem_empty p hp
    · refine ⟨[], [], by simp, by simp, trivial, trivial, ?_⟩
      simp; linarith
  | succ m ih =>
    intro F u_prev u v hcard hup hlb hcov
    by_cases huv : v < u
    · refine ⟨[], [], by simp, by simp, trivial, trivial, ?_⟩
      simp; linarith
    push_neg at huv
    let Fu := F.filter (fun p => p.1 < u ∧ u < p.2)
    have hFu_ne : Fu.Nonempty := by
      obtain ⟨p, hp, hp1, hp2⟩ := hcov u le_rfl huv
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1, hp2⟩⟩
    obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image Fu Prod.snd hFu_ne
    have hI₀F : I₀ ∈ F := (Finset.mem_filter.mp hI₀_mem).1
    have hI₀_1 : I₀.1 < u := (Finset.mem_filter.mp hI₀_mem).2.1
    have hI₀_2 : u < I₀.2 := (Finset.mem_filter.mp hI₀_mem).2.2
    by_cases hv : v ≤ I₀.2
    · refine ⟨[I₀], [], ?_, by simp, ?_, trivial, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hI₀F
      · exact ⟨hlb I₀ hI₀F, lt_trans hI₀_1 hI₀_2, trivial⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
    push_neg at hv
    let F' := F.filter (fun p => I₀.2 < p.2)
    have hI₀_not : I₀ ∉ F' := by simp [F']
    have hF'_lt : F'.card < F.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hI₀_not (heq ▸ hI₀F)⟩)
    have hF'_le : F'.card ≤ m := by omega
    have hF'_lb : ∀ p ∈ F', u ≤ p.1 := by
      intro p hp
      have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
      have hp2 : I₀.2 < p.2 := (Finset.mem_filter.mp hp).2
      by_contra hlt
      push_neg at hlt
      have hpFu : p ∈ Fu := Finset.mem_filter.mpr ⟨hpF, hlt, lt_trans hI₀_2 hp2⟩
      linarith [hI₀_max p hpFu]
    have hF'_cov : ∀ x : ℝ, I₀.2 ≤ x → x ≤ v → ∃ p ∈ F', p.1 < x ∧ x < p.2 := by
      intro x hx1 hx2
      obtain ⟨p, hpF, hp1, hp2⟩ := hcov x (le_trans hI₀_2.le hx1) hx2
      exact ⟨p, Finset.mem_filter.mpr ⟨hpF, lt_of_le_of_lt hx1 hp2⟩, hp1, hp2⟩
    obtain ⟨L₁', L₂', hL₁'F, hL₂'F, hS₁', hS₂', hlen'⟩ :=
      ih F' u I₀.2 v hF'_le hI₀_2.le hF'_lb hF'_cov
    refine ⟨I₀ :: L₂', L₁', ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hI₀F
      · exact (Finset.mem_filter.mp (hL₂'F p hp')).1
    · intro p hp
      exact (Finset.mem_filter.mp (hL₁'F p hp)).1
    · exact ⟨hlb I₀ hI₀F, lt_trans hI₀_1 hI₀_2, hS₂'⟩
    · exact hS₁'
    · simp only [List.map_cons, List.sum_cons]
      linarith

private lemma bohr_bad_interval {N : ℕ} [NeZero N]
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ)
    (hd_pos : 0 < Γ.card) (hρ_pos : ∀ γ ∈ Γ, 0 < ρ γ)
    (lam : ℝ) (hlam1 : (9 / 16 : ℝ) ≤ lam) (hlam2 : lam ≤ 15 / 16)
    (hnotreg : ¬ IsRegularBohr Γ (fun γ => lam * ρ γ)) :
    let g : ℝ → ℝ := fun t => Real.log ((bohrSetZModFin Γ (fun γ => t * ρ γ)).card : ℝ)
    ∃ a b : ℝ, (1 / 2 : ℝ) ≤ a ∧ a < lam ∧ lam < b ∧ b ≤ 1 ∧
      20 * (Γ.card : ℝ) * (b - a) < g b - g a := by
  intro g
  let cardB : ℝ → ℕ := fun t => (bohrSetZModFin Γ (fun γ => t * ρ γ)).card
  have hdR_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hd_pos
  have hcardB_pos : ∀ t : ℝ, 0 < t → 0 < cardB t := by
    intro t ht
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro γ hγ
    rw [evalChar_zero_right, sub_self, norm_zero]
    exact mul_pos ht (hρ_pos γ hγ)
  have hg_mono : ∀ s t : ℝ, 0 < s → s ≤ t → g s ≤ g t := by
    intro s t hs hst
    exact Real.log_le_log (Nat.cast_pos.mpr (hcardB_pos s hs))
      (Nat.cast_le.mpr (bohr_card_mono Γ ρ (fun γ hγ => (hρ_pos γ hγ).le) hst))
  unfold IsRegularBohr at hnotreg
  push Not at hnotreg
  obtain ⟨κ, hκ_bd, hκ_gt⟩ := hnotreg
  have h26 : (2 : ℝ) ^ (-(6 : ℤ)) = 1 / 64 := by norm_num
  have h26p : (2 : ℝ) ^ 6 = 64 := by norm_num
  rw [h26] at hκ_bd
  rw [h26p] at hκ_gt
  have hκ_le : |κ| ≤ 1 / 64 := by
    have h1 : (Γ.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd_pos)
    nlinarith
  have hκ_ne : κ ≠ 0 := by
    intro h0; rw [h0] at hκ_gt; simp at hκ_gt
  have hcard_eq : (bohrSetZModFin Γ (fun γ => (1 + κ) * (lam * ρ γ))).card =
      cardB (lam * (1 + κ)) := by
    simp only [cardB]; congr 2; ext γ; ring
  rw [hcard_eq] at hκ_gt
  have hlam_pos : 0 < lam := by linarith
  have hlam_κ_pos : 0 < lam * (1 + κ) := by
    have : -(1 / 64 : ℝ) ≤ κ := (abs_le.mp hκ_le).1
    nlinarith
  have hpos_lam : (0 : ℝ) < (cardB lam : ℝ) := Nat.cast_pos.mpr (hcardB_pos lam hlam_pos)
  have hpos_lamk : (0 : ℝ) < (cardB (lam * (1 + κ)) : ℝ) := Nat.cast_pos.mpr (hcardB_pos _ hlam_κ_pos)
  rcases lt_or_gt_of_ne hκ_ne with hκ_neg | hκ_pos
  · have hle_c : (cardB (lam * (1 + κ)) : ℝ) ≤ (cardB lam : ℝ) :=
      Nat.cast_le.mpr (bohr_card_mono Γ ρ (fun γ hγ => (hρ_pos γ hγ).le) (by nlinarith))
    rw [abs_of_nonpos (sub_nonpos.mpr hle_c), abs_of_neg hκ_neg] at hκ_gt
    have hlt_c : (cardB (lam * (1 + κ)) : ℝ) < (1 + 64 * (Γ.card : ℝ) * κ) * (cardB lam : ℝ) := by
      linarith
    have hfac_pos : 0 < 1 + 64 * (Γ.card : ℝ) * κ := by
      nlinarith [hpos_lamk, hpos_lam, hlt_c]
    have hlog_step : 30 * (Γ.card : ℝ) * (-κ) < g lam - g (lam * (1 + κ)) := by
      have hdiv : (cardB (lam * (1 + κ)) : ℝ) / (cardB lam : ℝ) < 1 + 64 * (Γ.card : ℝ) * κ :=
        (div_lt_iff₀ hpos_lam).mpr hlt_c
      have hlog1 := Real.log_lt_log (div_pos hpos_lamk hpos_lam) hdiv
      rw [Real.log_div hpos_lamk.ne' hpos_lam.ne'] at hlog1
      have hlog_ub : Real.log (1 + 64 * (Γ.card : ℝ) * κ) ≤ 64 * (Γ.card : ℝ) * κ := by
        linarith [Real.log_le_sub_one_of_pos hfac_pos]
      change 30 * (Γ.card : ℝ) * (-κ) < Real.log (cardB lam : ℝ) - Real.log (cardB (lam * (1 + κ)) : ℝ)
      nlinarith [hdR_pos, hκ_neg, hlog1, hlog_ub]
    have ha0 : (1 / 2 : ℝ) < lam * (1 + κ) := by
      have : -(1 / 64 : ℝ) ≤ κ := (abs_le.mp hκ_le).1
      nlinarith [hlam1, this]
    have hlk_pos : 0 < lam * (-κ) := mul_pos hlam_pos (neg_pos.mpr hκ_neg)
    let ε : ℝ := min ((lam * (1 + κ) - 1 / 2) / 2) (min ((1 - lam) / 2) ((lam * (-κ)) / 8))
    have hε_pos : 0 < ε := lt_min (by linarith [ha0]) (lt_min (by linarith [hlam2]) (by linarith [hlk_pos]))
    refine ⟨lam * (1 + κ) - ε, lam + ε, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left ((lam * (1 + κ) - 1 / 2) / 2) (min ((1 - lam) / 2) ((lam * (-κ)) / 8)), ha0]
    · linarith [hε_pos, hlk_pos]
    · linarith [hε_pos]
    · linarith [min_le_right ((lam * (1 + κ) - 1 / 2) / 2) (min ((1 - lam) / 2) ((lam * (-κ)) / 8)),
                min_le_left ((1 - lam) / 2) ((lam * (-κ)) / 8), hlam2]
    · have hε_le : ε ≤ lam * (-κ) / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
      have ha_pos : 0 < lam * (1 + κ) - ε := by
        linarith [min_le_left ((lam * (1 + κ) - 1 / 2) / 2) (min ((1 - lam) / 2) ((lam * (-κ)) / 8)), ha0]
      have hgb : g lam ≤ g (lam + ε) := hg_mono lam (lam + ε) hlam_pos (by linarith [hε_pos])
      have hga : g (lam * (1 + κ) - ε) ≤ g (lam * (1 + κ)) :=
        hg_mono _ _ ha_pos (by linarith [hε_pos])
      have hlk_le : lam * (-κ) ≤ -κ := by nlinarith [hlam2, hκ_neg]
      have hlen : (lam + ε) - (lam * (1 + κ) - ε) ≤ (5 / 4 : ℝ) * (-κ) := by linarith [hε_le, hlk_le]
      have h20 : 20 * (Γ.card : ℝ) * ((lam + ε) - (lam * (1 + κ) - ε)) ≤ 25 * (Γ.card : ℝ) * (-κ) := by
        nlinarith [hlen, hdR_pos]
      have h30 : 25 * (Γ.card : ℝ) * (-κ) < 30 * (Γ.card : ℝ) * (-κ) := by
        nlinarith [hdR_pos, hκ_neg]
      linarith [hgb, hga, h20, h30, hlog_step]
  · have hge_c : (cardB lam : ℝ) ≤ (cardB (lam * (1 + κ)) : ℝ) :=
      Nat.cast_le.mpr (bohr_card_mono Γ ρ (fun γ hγ => (hρ_pos γ hγ).le) (by nlinarith))
    rw [abs_of_nonneg (sub_nonneg.mpr hge_c), abs_of_pos hκ_pos] at hκ_gt
    have hgt_c : (1 + 64 * (Γ.card : ℝ) * κ) * (cardB lam : ℝ) < (cardB (lam * (1 + κ)) : ℝ) := by
      linarith
    have ht_le1 : 64 * (Γ.card : ℝ) * κ ≤ 1 := by
      have h1 : κ ≤ (1 / 64 : ℝ) * (Γ.card : ℝ)⁻¹ := by
        rwa [abs_of_pos hκ_pos] at hκ_bd
      have h2 : (Γ.card : ℝ) * κ ≤ 1 / 64 := by
        have := mul_le_mul_of_nonneg_left h1 hdR_pos.le
        rwa [mul_comm (1 / 64 : ℝ), ← mul_assoc, mul_inv_cancel₀ hdR_pos.ne', one_mul] at this
      linarith
    have hlog_step : 30 * (Γ.card : ℝ) * κ < g (lam * (1 + κ)) - g lam := by
      have hdiv : 1 + 64 * (Γ.card : ℝ) * κ < (cardB (lam * (1 + κ)) : ℝ) / (cardB lam : ℝ) :=
        (lt_div_iff₀ hpos_lam).mpr hgt_c
      have hlog1 := Real.log_lt_log (by positivity) hdiv
      rw [Real.log_div hpos_lamk.ne' hpos_lam.ne'] at hlog1
      have hlog_lb : (1 / 2 : ℝ) * (64 * (Γ.card : ℝ) * κ) ≤ Real.log (1 + 64 * (Γ.card : ℝ) * κ) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        set t := 64 * (Γ.card : ℝ) * κ
        have ht0 : 0 ≤ t := by positivity
        have hexp_le : Real.exp (t / 2) ≤ 1 + t := by
          have hinv : 1 - t / 2 ≤ Real.exp (-(t / 2)) := by linarith [Real.add_one_le_exp (-(t / 2))]
          have hpos_m : 0 < 1 - t / 2 := by linarith
          have hle_inv : Real.exp (t / 2) ≤ (1 - t / 2)⁻¹ := by
            rw [le_inv_comm₀ (Real.exp_pos _) hpos_m, ← Real.exp_neg]; exact hinv
          have hfrac : (1 - t / 2)⁻¹ ≤ 1 + t := by
            rw [inv_le_iff_one_le_mul₀ hpos_m]; nlinarith [ht0, ht_le1]
          exact le_trans hle_inv hfrac
        have : (1 / 2 : ℝ) * t = t / 2 := by ring
        rw [this]; exact hexp_le
      change 30 * (Γ.card : ℝ) * κ < Real.log (cardB (lam * (1 + κ)) : ℝ) - Real.log (cardB lam : ℝ)
      nlinarith [hdR_pos, hκ_pos, hlog1, hlog_lb]
    have hb0 : lam * (1 + κ) < 1 := by
      have : κ ≤ 1 / 64 := by rwa [abs_of_pos hκ_pos] at hκ_le
      nlinarith [hlam2, this]
    have hlk_pos : 0 < lam * κ := mul_pos hlam_pos hκ_pos
    let ε : ℝ := min ((lam - 1 / 2) / 2) (min ((1 - lam * (1 + κ)) / 2) ((lam * κ) / 8))
    have hε_pos : 0 < ε := lt_min (by linarith [hlam1]) (lt_min (by linarith [hb0]) (by linarith [hlk_pos]))
    refine ⟨lam - ε, lam * (1 + κ) + ε, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left ((lam - 1 / 2) / 2) (min ((1 - lam * (1 + κ)) / 2) ((lam * κ) / 8)), hlam1]
    · linarith [hε_pos]
    · linarith [hε_pos, hlk_pos]
    · linarith [min_le_right ((lam - 1 / 2) / 2) (min ((1 - lam * (1 + κ)) / 2) ((lam * κ) / 8)),
                min_le_left ((1 - lam * (1 + κ)) / 2) ((lam * κ) / 8), hb0]
    · have hε_le : ε ≤ lam * κ / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
      have ha_pos : 0 < lam - ε := by
        linarith [min_le_left ((lam - 1 / 2) / 2) (min ((1 - lam * (1 + κ)) / 2) ((lam * κ) / 8)), hlam1]
      have hgb : g (lam * (1 + κ)) ≤ g (lam * (1 + κ) + ε) :=
        hg_mono _ _ hlam_κ_pos (by linarith [hε_pos])
      have hga : g (lam - ε) ≤ g lam := hg_mono _ _ ha_pos (by linarith [hε_pos])
      have hlk_le : lam * κ ≤ κ := by nlinarith [hlam2, hκ_pos]
      have hlen : (lam * (1 + κ) + ε) - (lam - ε) ≤ (5 / 4 : ℝ) * κ := by linarith [hε_le, hlk_le]
      have h20 : 20 * (Γ.card : ℝ) * ((lam * (1 + κ) + ε) - (lam - ε)) ≤ 25 * (Γ.card : ℝ) * κ := by
        calc 20 * (Γ.card : ℝ) * ((lam * (1 + κ) + ε) - (lam - ε))
            ≤ 20 * (Γ.card : ℝ) * ((5 / 4 : ℝ) * κ) :=
              mul_le_mul_of_nonneg_left hlen (by linarith [hdR_pos])
          _ = 25 * (Γ.card : ℝ) * κ := by ring
      have h30 : 25 * (Γ.card : ℝ) * κ < 30 * (Γ.card : ℝ) * κ := by
        have hdk : 0 < (Γ.card : ℝ) * κ := mul_pos hdR_pos hκ_pos
        linarith
      linarith [hgb, hga, h20, h30, hlog_step]

theorem prove_claim_11 : claim_11 := by
  intro N _ _ Γ ρ _hΓne hρ
  by_cases hΓ0 : Γ.card = 0
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro κ _
    have hΓe : Γ = ∅ := Finset.card_eq_zero.mp hΓ0
    have hB : ∀ r : DualGroup (ZMod N) → ℝ, bohrSetZModFin Γ r = Finset.univ := fun r => by
      ext x; simp [bohrSetZModFin, hΓe]
    rw [hB, hB, sub_self, abs_zero, hΓ0]; simp
  by_cases hzero : ∃ γ ∈ Γ, ρ γ = 0
  · obtain ⟨γ₀, hγ₀, hρ0⟩ := hzero
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro κ hκ
    have hB0 : ∀ r : DualGroup (ZMod N) → ℝ, r γ₀ = 0 → bohrSetZModFin Γ r = ∅ := by
      intro r hr0
      ext x
      simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_forall]
      refine ⟨γ₀, hγ₀, ?_⟩
      rw [hr0]; exact not_lt.mpr (norm_nonneg _)
    rw [hB0 (fun γ => (1 + κ) * (1 * ρ γ)) (by simp [hρ0]),
        hB0 (fun γ => 1 * ρ γ) (by simp [hρ0])]
    simp
  push_neg at hzero
  have hd_pos : 0 < Γ.card := Nat.pos_of_ne_zero hΓ0
  have hdR_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hd_pos
  have hρ_pos : ∀ γ ∈ Γ, 0 < ρ γ := fun γ hγ => lt_of_le_of_ne (hρ γ hγ).1 (Ne.symm (hzero γ hγ))
  let cardB : ℝ → ℕ := fun t => (bohrSetZModFin Γ (fun γ => t * ρ γ)).card
  have hcardB_pos : ∀ t : ℝ, 0 < t → 0 < cardB t := by
    intro t ht
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro γ hγ
    rw [evalChar_zero_right, sub_self, norm_zero]
    exact mul_pos ht (hρ_pos γ hγ)
  let g : ℝ → ℝ := fun t => Real.log (cardB t : ℝ)
  have hg_mono : Monotone g := by
    intro s t hst
    by_cases hs : 0 < s
    · exact Real.log_le_log (Nat.cast_pos.mpr (hcardB_pos s hs))
        (Nat.cast_le.mpr (bohr_card_mono Γ ρ (fun γ hγ => (hρ γ hγ).1) hst))
    · have hcard0 : cardB s = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro n hn
        obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp hd_pos
        have hlt := (Finset.mem_filter.mp hn).2 γ₀ hγ₀
        have hle0 : s * ρ γ₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (hρ γ₀ hγ₀).1
        linarith [norm_nonneg (evalChar γ₀ n - 1)]
      have hg0 : g s = 0 := by simp [g, hcard0]
      rw [hg0]
      by_cases ht : 0 < t
      · exact Real.log_nonneg (by exact_mod_cast (hcardB_pos t ht : 1 ≤ cardB t))
      · have hcardt0 : cardB t = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro n hn
          obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp hd_pos
          have hlt := (Finset.mem_filter.mp hn).2 γ₀ hγ₀
          have hle0 : t * ρ γ₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) (hρ γ₀ hγ₀).1
          linarith [norm_nonneg (evalChar γ₀ n - 1)]
        simp [g, hcardt0]
  have hdoub : g 1 - g (1 / 2) < (7 / 2 : ℝ) * (Γ.card : ℝ) := by
    have h1 : (cardB 1 : ℝ) ≤ (32 : ℝ) ^ Γ.card * (cardB (1 / 2) : ℝ) := by
      have hraw := bohr_doubling_32 Γ ρ hρ_pos
      have h1eq : cardB 1 = (bohrSetZModFin Γ ρ).card := by
        simp only [cardB, one_mul]
      rw [h1eq]
      exact_mod_cast hraw
    have hpos1 : (0 : ℝ) < (cardB 1 : ℝ) := Nat.cast_pos.mpr (hcardB_pos 1 zero_lt_one)
    have hposH : (0 : ℝ) < (cardB (1 / 2) : ℝ) := Nat.cast_pos.mpr (hcardB_pos (1 / 2) (by norm_num))
    have hlog := Real.log_le_log hpos1 h1
    rw [Real.log_mul (by positivity) hposH.ne', Real.log_pow] at hlog
    have hlog32 : Real.log 32 < 7 / 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : (2.718 : ℝ) ^ 7 < (Real.exp (7 / 2)) ^ 2 := by
        have h7 : (Real.exp (7 / 2)) ^ 2 = (Real.exp 1) ^ 7 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        rw [h7]; gcongr
      have hnum : (32 : ℝ) ^ 2 < (2.718 : ℝ) ^ 7 := by norm_num
      nlinarith [Real.exp_pos (7 / 2)]
    have hmul : (Γ.card : ℝ) * Real.log 32 < (Γ.card : ℝ) * (7 / 2) :=
      mul_lt_mul_of_pos_left hlog32 hdR_pos
    change Real.log (cardB 1 : ℝ) - Real.log (cardB (1 / 2) : ℝ) < (7 / 2 : ℝ) * (Γ.card : ℝ)
    linarith
  -- By contradiction, suppose no λ ∈ [9/16, 15/16] is regular
  by_contra hno
  push Not at hno
  have hbad : ∀ lam : ℝ, (9 / 16 : ℝ) ≤ lam → lam ≤ 15 / 16 →
      ∃ a b : ℝ, (1 / 2 : ℝ) ≤ a ∧ a < lam ∧ lam < b ∧ b ≤ 1 ∧
        20 * (Γ.card : ℝ) * (b - a) < g b - g a :=
    fun lam h1 h2 => bohr_bad_interval Γ ρ hd_pos hρ_pos lam h1 h2 (hno lam (by linarith) (by linarith))
  -- Compactness of [9/16, 15/16] gives a finite open cover
  choose a_fn b_fn ha_ge ha_lt hb_gt hb_le hslope using hbad
  let U : { x : ℝ // (9 / 16 : ℝ) ≤ x ∧ x ≤ 15 / 16 } → Set ℝ :=
    fun x => Set.Ioo (a_fn x.val x.prop.1 x.prop.2) (b_fn x.val x.prop.1 x.prop.2)
  have hcomp : IsCompact (Set.Icc (9 / 16 : ℝ) (15 / 16)) := isCompact_Icc
  obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover U (fun _ => isOpen_Ioo) (fun x hx => by
    rw [Set.mem_iUnion]
    exact ⟨⟨x, hx.1, hx.2⟩, ha_lt x hx.1 hx.2, hb_gt x hx.1 hx.2⟩)
  let F : Finset (ℝ × ℝ) := t.image (fun x => (a_fn x.val x.prop.1 x.prop.2, b_fn x.val x.prop.1 x.prop.2))
  have hF_prop : ∀ p ∈ F, (1 / 2 : ℝ) ≤ p.1 ∧ p.2 ≤ 1 ∧ 20 * (Γ.card : ℝ) * (p.2 - p.1) < g p.2 - g p.1 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨ha_ge x.val x.prop.1 x.prop.2, hb_le x.val x.prop.1 x.prop.2, hslope x.val x.prop.1 x.prop.2⟩
  have hF_cov : ∀ x : ℝ, (9 / 16 : ℝ) ≤ x → x ≤ 15 / 16 → ∃ p ∈ F, p.1 < x ∧ x < p.2 := by
    intro x hx1 hx2
    have hmem := ht_cov ⟨hx1, hx2⟩
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [Set.mem_iUnion] at hi
    obtain ⟨hit, hix⟩ := hi
    exact ⟨(a_fn i.val i.prop.1 i.prop.2, b_fn i.val i.prop.1 i.prop.2),
      Finset.mem_image_of_mem _ hit, hix.1, hix.2⟩
  obtain ⟨L₁, L₂, hL₁F, hL₂F, hS₁, hS₂, hlen⟩ :=
    greedy_two_chains F.card F (1 / 2) (9 / 16) (15 / 16) le_rfl (by norm_num)
      (fun p hp => (hF_prop p hp).1) hF_cov
  have hS₂' : IsSortedDisjoint L₂ (1 / 2) := by
    cases L₂ with
    | nil => trivial
    | cons p ps => exact ⟨by linarith [hS₂.1], hS₂.2.1, hS₂.2.2⟩
  have hsum_g1 : (L₁.map (fun p => g p.2 - g p.1)).sum ≤ g 1 - g (1 / 2) :=
    sum_sorted_disjoint_mono hg_mono (by norm_num) hS₁ (fun p hp => (hF_prop p (hL₁F p hp)).2.1)
  have hsum_g2 : (L₂.map (fun p => g p.2 - g p.1)).sum ≤ g 1 - g (1 / 2) :=
    sum_sorted_disjoint_mono hg_mono (by norm_num) hS₂' (fun p hp => (hF_prop p (hL₂F p hp)).2.1)
  have hmul_sum : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p ∈ F) →
      20 * (Γ.card : ℝ) * (L.map (fun p => p.2 - p.1)).sum ≤ (L.map (fun p => g p.2 - g p.1)).sum := by
    intro L hLF
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hp := (hF_prop p (hLF p (List.mem_cons_self ..))).2.2
      have hps := ih (fun q hq => hLF q (List.mem_cons_of_mem p hq))
      linarith
  have h1 := hmul_sum L₁ hL₁F
  have h2 := hmul_sum L₂ hL₂F
  have h3 : 20 * (Γ.card : ℝ) * (15 / 16 - 9 / 16) ≤
      20 * (Γ.card : ℝ) * ((L₁.map (fun p => p.2 - p.1)).sum + (L₂.map (fun p => p.2 - p.1)).sum) :=
    mul_le_mul_of_nonneg_left hlen (by positivity)
  linarith [h1, h2, h3, hsum_g1, hsum_g2, hdoub]

-- ============================================================
-- Proof of claim_12 (Lemma 3.2: restricted to full additive energy)
-- ============================================================

private lemma exp_sub_self_le_exp_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - x ≤ Real.exp (x ^ 2) := by
  by_cases hx1 : x ≤ 1
  · have hbd := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx]; exact hx1) (by omega)
    have hsum : (∑ m ∈ Finset.range 2, x ^ m / (Nat.factorial m : ℝ)) = 1 + x := by
      simp [Finset.sum_range_succ]
    rw [hsum, abs_of_nonneg hx] at hbd
    have hle : Real.exp x - (1 + x) ≤ x ^ 2 * (((2 : ℕ).succ : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) :=
      (abs_le.mp hbd).2
    have hcoef : (((2 : ℕ).succ : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ 1 := by
      simp [Nat.factorial]; norm_num
    have h1 : Real.exp x - x ≤ 1 + x ^ 2 := by
      have : x ^ 2 * (((2 : ℕ).succ : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ x ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hcoef (sq_nonneg x)
      linarith
    exact le_trans h1 (by linarith [Real.add_one_le_exp (x ^ 2)])
  · push Not at hx1
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hexp : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr hsq
    linarith

private lemma card_fiber_profile {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (m : α → ℕ), (∑ a : α, m a = k) →
      ((Finset.univ : Finset (Fin k → α)).filter
        (fun v => ∀ a : α, (Finset.univ.filter (fun i : Fin k => v i = a)).card = m a)).card *
        (∏ a : α, Nat.factorial (m a)) = Nat.factorial k
  | 0, m, hm => by
    have hm0 : ∀ a : α, m a = 0 := fun a =>
      (Finset.sum_eq_zero_iff.mp hm) a (Finset.mem_univ a)
    have hfilt : ((Finset.univ : Finset (Fin 0 → α)).filter
        (fun v => ∀ a : α, (Finset.univ.filter (fun i : Fin 0 => v i = a)).card = m a)) =
        Finset.univ := by
      ext v
      simp [hm0]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul]
    simp [hm0]
  | k + 1, m, hm => by
    let S : Finset (Fin (k + 1) → α) := (Finset.univ : Finset (Fin (k + 1) → α)).filter
      (fun v => ∀ a : α, (Finset.univ.filter (fun i : Fin (k + 1) => v i = a)).card = m a)
    have hpart : S.card = ∑ a₀ : α, (S.filter (fun v => v (Fin.last k) = a₀)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hterm : ∀ a₀ : α,
        (S.filter (fun v => v (Fin.last k) = a₀)).card * (∏ a : α, Nat.factorial (m a)) =
          m a₀ * Nat.factorial k := by
      intro a₀
      by_cases hma : m a₀ = 0
      · have hempty : S.filter (fun v => v (Fin.last k) = a₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rw [Finset.mem_filter] at hv
          have hv1 := (Finset.mem_filter.mp hv.1).2 a₀
          have hmem : Fin.last k ∈ Finset.univ.filter (fun i : Fin (k + 1) => v i = a₀) := by
            simp [hv.2]
          have hpos : 0 < (Finset.univ.filter (fun i : Fin (k + 1) => v i = a₀)).card :=
            Finset.card_pos.mpr ⟨Fin.last k, hmem⟩
          omega
        rw [hempty, Finset.card_empty, hma, zero_mul, zero_mul]
      · have hma_pos : 1 ≤ m a₀ := Nat.pos_of_ne_zero hma
        let m' : α → ℕ := Function.update m a₀ (m a₀ - 1)
        have hm'_sum : ∑ a : α, m' a = k := by
          have h1 : (∑ a : α, m' a) + 1 = ∑ a : α, m a := by
            rw [← Finset.add_sum_erase _ m' (Finset.mem_univ a₀),
                ← Finset.add_sum_erase _ m (Finset.mem_univ a₀)]
            have hrest : ∑ a ∈ Finset.univ.erase a₀, m' a = ∑ a ∈ Finset.univ.erase a₀, m a := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              simp [m', Function.update, (Finset.mem_erase.mp ha).1]
            rw [hrest]
            simp only [m', Function.update_self]
            omega
          omega
        let T : Finset (Fin k → α) := (Finset.univ : Finset (Fin k → α)).filter
          (fun w => ∀ a : α, (Finset.univ.filter (fun i : Fin k => w i = a)).card = m' a)
        have hcard_eq : (S.filter (fun v => v (Fin.last k) = a₀)).card = T.card := by
          refine Finset.card_bij (fun v _ => fun i : Fin k => v i.castSucc) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter] at hv
            have hvS := (Finset.mem_filter.mp hv.1).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun a => ?_⟩
            have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => v i = a)).card =
                (Finset.univ.filter (fun i : Fin k => v i.castSucc = a)).card +
                (if a₀ = a then 1 else 0) := by
              have hsum1 : (Finset.univ.filter (fun i : Fin (k + 1) => v i = a)).card =
                  ∑ i : Fin (k + 1), if v i = a then 1 else 0 := by simp
              have hsum2 : (Finset.univ.filter (fun i : Fin k => v i.castSucc = a)).card =
                  ∑ i : Fin k, if v i.castSucc = a then 1 else 0 := by simp
              rw [hsum1, hsum2, Fin.sum_univ_castSucc, hv.2]
            have hva := hvS a
            by_cases haa : a = a₀
            · subst haa
              simp only [m', Function.update_self]
              simp only [↓reduceIte] at hsplit
              omega
            · have hne : a₀ ≠ a := Ne.symm haa
              simp only [m', Function.update_of_ne haa]
              simp only [hne, ↓reduceIte, add_zero] at hsplit
              omega
          · intro v₁ hv₁ v₂ hv₂ heq
            rw [Finset.mem_filter] at hv₁ hv₂
            funext i
            refine Fin.lastCases ?_ ?_ i
            · rw [hv₁.2, hv₂.2]
            · intro j; exact congrFun heq j
          · intro w hw
            rw [Finset.mem_filter] at hw
            refine ⟨Fin.snoc (α := fun _ => α) w a₀, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨?_, by simp⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun a => ?_⟩
              have hsum1 : (Finset.univ.filter (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => α) w a₀ i = a)).card =
                  ∑ i : Fin (k + 1), if Fin.snoc (α := fun _ => α) w a₀ i = a then 1 else 0 := by simp
              have hsum2 : (Finset.univ.filter (fun i : Fin k => w i = a)).card =
                  ∑ i : Fin k, if w i = a then 1 else 0 := by simp
              rw [hsum1, Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              rw [← hsum2, hw.2 a]
              by_cases haa : a = a₀
              · subst haa; simp only [m', Function.update_self, ↓reduceIte]; omega
              · have hne : a₀ ≠ a := Ne.symm haa
                simp only [m', Function.update_of_ne haa, hne, ↓reduceIte, add_zero]
            · funext i; simp
        have hprod_eq : (∏ a : α, Nat.factorial (m a)) =
            m a₀ * (∏ a : α, Nat.factorial (m' a)) := by
          rw [← Finset.mul_prod_erase _ (fun a => Nat.factorial (m a)) (Finset.mem_univ a₀),
              ← Finset.mul_prod_erase _ (fun a => Nat.factorial (m' a)) (Finset.mem_univ a₀)]
          have hrest : (∏ a ∈ Finset.univ.erase a₀, Nat.factorial (m a)) =
              ∏ a ∈ Finset.univ.erase a₀, Nat.factorial (m' a) := by
            refine Finset.prod_congr rfl (fun a ha => ?_)
            simp [m', Function.update, (Finset.mem_erase.mp ha).1]
          rw [hrest, ← mul_assoc]
          congr 1
          simp only [m', Function.update_self]
          exact (Nat.mul_factorial_pred hma).symm
        have hih := card_fiber_profile k m' hm'_sum
        rw [hcard_eq, hprod_eq]
        calc T.card * (m a₀ * ∏ a : α, Nat.factorial (m' a))
            = m a₀ * (T.card * ∏ a : α, Nat.factorial (m' a)) := by ring
          _ = m a₀ * Nat.factorial k := by rw [hih]
    rw [hpart, Finset.sum_mul]
    calc (∑ a₀ : α, (S.filter (fun v => v (Fin.last k) = a₀)).card * ∏ a : α, Nat.factorial (m a))
        = ∑ a₀ : α, m a₀ * Nat.factorial k := Finset.sum_congr rfl (fun a₀ _ => hterm a₀)
      _ = (∑ a₀ : α, m a₀) * Nat.factorial k := (Finset.sum_mul _ _ _).symm
      _ = (k + 1) * Nat.factorial k := by rw [hm]
      _ = Nat.factorial (k + 1) := (Nat.factorial_succ k).symm

private lemma noSingles_sum_le {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (ω : DualGroup G → ℝ) (hω : ∀ γ, 0 ≤ ω γ) :
    letI : Fintype (DualGroup G) := dualFintype G
    (∑ v ∈ (Finset.univ : Finset (Fin k → DualGroup G)).filter
        (fun v => ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ v j = v i),
      ∏ i : Fin k, ω (v i)) ≤
      (Nat.factorial k : ℝ) * (Real.sqrt (2 * Real.exp 1)) ^ k /
        Real.sqrt (Nat.factorial k : ℝ) * (l2NormDual G ω) ^ k := by
  letI : Fintype (DualGroup G) := dualFintype G
  by_cases hk0 : k = 0
  · subst hk0
    have hfilt : ((Finset.univ : Finset (Fin 0 → DualGroup G)).filter
        (fun v => ∀ i : Fin 0, ∃ j : Fin 0, j ≠ i ∧ v j = v i)) = Finset.univ := by
      ext v; simp
    rw [hfilt]
    simp
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hW_nn : 0 ≤ l2NormDual G ω := Real.sqrt_nonneg _
  by_cases hW0 : l2NormDual G ω = 0
  · have hω0 : ∀ γ : DualGroup G, ω γ = 0 := by
      intro γ
      have hsq : ∑ γ' : DualGroup G, (ω γ') ^ 2 = 0 := by
        have h1 : Real.sqrt (∑ γ' : DualGroup G, (ω γ') ^ 2) = 0 := hW0
        have hnn : 0 ≤ ∑ γ' : DualGroup G, (ω γ') ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rwa [Real.sqrt_eq_zero hnn] at h1
      have hterm0 : (ω γ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq γ (Finset.mem_univ γ)
      exact sq_eq_zero_iff.mp hterm0
    have hsum0 : (∑ v ∈ (Finset.univ : Finset (Fin k → DualGroup G)).filter
        (fun v => ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ v j = v i),
        ∏ i : Fin k, ω (v i)) = 0 := by
      refine Finset.sum_eq_zero (fun v _ => ?_)
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk_pos⟩ : Fin k)) (hω0 _)
    rw [hsum0, hW0, zero_pow hk0, mul_zero]
  have hW_pos : 0 < l2NormDual G ω := lt_of_le_of_ne hW_nn (Ne.symm hW0)
  have hW_sq : (l2NormDual G ω) ^ 2 = ∑ γ : DualGroup G, (ω γ) ^ 2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  -- Truncated EGF at t = √k / (√2 * W)
  set W : ℝ := l2NormDual G ω
  set t : ℝ := Real.sqrt (k : ℝ) / (Real.sqrt 2 * W)
  have ht_pos : 0 < t := by positivity
  let J : Finset ℕ := (Finset.range (k + 1)).erase 1
  have h0J : 0 ∈ J := by simp [J]
  have hfactor : ∀ γ : DualGroup G,
      (∑ j ∈ J, (t * ω γ) ^ j / (Nat.factorial j : ℝ)) ≤ Real.exp ((t * ω γ) ^ 2) := by
    intro γ
    have hx : 0 ≤ t * ω γ := mul_nonneg ht_pos.le (hω γ)
    have hsum_le : (∑ j ∈ Finset.range (k + 1), (t * ω γ) ^ j / (Nat.factorial j : ℝ)) ≤
        Real.exp (t * ω γ) := Real.sum_le_exp_of_nonneg hx (k + 1)
    have h1_mem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsplit : (∑ j ∈ J, (t * ω γ) ^ j / (Nat.factorial j : ℝ)) + (t * ω γ) =
        ∑ j ∈ Finset.range (k + 1), (t * ω γ) ^ j / (Nat.factorial j : ℝ) := by
      have h := Finset.add_sum_erase (Finset.range (k + 1))
        (fun j => (t * ω γ) ^ j / (Nat.factorial j : ℝ)) h1_mem
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
      linarith
    linarith [exp_sub_self_le_exp_sq hx]
  have hprod_le : (∏ γ : DualGroup G, ∑ j ∈ J, (t * ω γ) ^ j / (Nat.factorial j : ℝ)) ≤
      Real.exp (t ^ 2 * W ^ 2) := by
    calc (∏ γ : DualGroup G, ∑ j ∈ J, (t * ω γ) ^ j / (Nat.factorial j : ℝ))
        ≤ ∏ γ : DualGroup G, Real.exp ((t * ω γ) ^ 2) := by
          have hind : ∀ s : Finset (DualGroup G),
              (∏ γ ∈ s, ∑ j ∈ J, (t * ω γ) ^ j / (Nat.factorial j : ℝ)) ≤
                ∏ γ ∈ s, Real.exp ((t * ω γ) ^ 2) := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hfactor a) ih
                (Finset.prod_nonneg (fun γ _ => Finset.sum_nonneg (fun j _ =>
                  div_nonneg (pow_nonneg (mul_nonneg ht_pos.le (hω γ)) j) (Nat.cast_nonneg _))))
                (Real.exp_pos _).le
          exact hind Finset.univ
      _ = Real.exp (∑ γ : DualGroup G, (t * ω γ) ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (t ^ 2 * W ^ 2) := by
          congr 1
          rw [hW_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun γ _ => by ring)
  -- Expand LHS via Finset.prod_univ_sum and restrict to profile sums = k
  let AllM : Finset (DualGroup G → ℕ) := Fintype.piFinset (fun _ : DualGroup G => J)
  let Pk : Finset (DualGroup G → ℕ) := AllM.filter (fun m => ∑ γ : DualGroup G, m γ = k)
  have hexpand : (∑ m ∈ Pk, ∏ γ : DualGroup G, (t * ω γ) ^ (m γ) / (Nat.factorial (m γ) : ℝ)) ≤
      Real.exp (t ^ 2 * W ^ 2) := by
    calc (∑ m ∈ Pk, ∏ γ : DualGroup G, (t * ω γ) ^ (m γ) / (Nat.factorial (m γ) : ℝ))
        ≤ ∑ m ∈ AllM, ∏ γ : DualGroup G, (t * ω γ) ^ (m γ) / (Nat.factorial (m γ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m _ _ => Finset.prod_nonneg (fun γ _ =>
              div_nonneg (pow_nonneg (mul_nonneg ht_pos.le (hω γ)) _) (Nat.cast_nonneg _)))
      _ = ∏ γ : DualGroup G, ∑ j ∈ J, (t * ω γ) ^ j / (Nat.factorial j : ℝ) :=
          (Finset.prod_univ_sum (t := fun _ : DualGroup G => J)
            (f := fun γ j => (t * ω γ) ^ j / (Nat.factorial j : ℝ))).symm
      _ ≤ Real.exp (t ^ 2 * W ^ 2) := hprod_le
  -- Relate Pk sum to NoSingles sum
  let NoS : Finset (Fin k → DualGroup G) := (Finset.univ : Finset (Fin k → DualGroup G)).filter
    (fun v => ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ v j = v i)
  let prof : (Fin k → DualGroup G) → (DualGroup G → ℕ) :=
    fun v γ => (Finset.univ.filter (fun i : Fin k => v i = γ)).card
  have hprof_mem : ∀ v ∈ NoS, prof v ∈ Pk := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro γ
      rw [Finset.mem_erase, Finset.mem_range]
      constructor
      · intro h1
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin k => v j = γ) := by rw [hi]; simp
        have hvi : v i = γ := (Finset.mem_filter.mp hi_mem).2
        obtain ⟨j, hji, hvj⟩ := hv' i
        have hj_mem : j ∈ Finset.univ.filter (fun l : Fin k => v l = γ) := by
          simp [hvj, hvi]
        rw [hi, Finset.mem_singleton] at hj_mem
        exact hji hj_mem
      · have hle : prof v γ ≤ k := by
          calc prof v γ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = k := by simp
        omega
    · have hcard := Finset.card_eq_sum_card_fiberwise (f := v) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [prof] using hcard.symm
  have hprod_v : ∀ v : Fin k → DualGroup G, (∏ i : Fin k, ω (v i)) = ∏ γ : DualGroup G, (ω γ) ^ (prof v γ) := by
    intro v
    rw [← Finset.prod_fiberwise_of_maps_to (g := v) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl (fun γ _ => ?_)
    trans ∏ _i ∈ Finset.univ.filter (fun i : Fin k => v i = γ), ω γ
    · refine Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
    · rw [Finset.prod_const]
  have hNoS_eq : (t ^ k / (Nat.factorial k : ℝ)) * (∑ v ∈ NoS, ∏ i : Fin k, ω (v i)) =
      ∑ m ∈ Pk, ∏ γ : DualGroup G, (t * ω γ) ^ (m γ) / (Nat.factorial (m γ) : ℝ) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (t := Pk) hprof_mem]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_all := (Finset.mem_filter.mp hm).1
    have hm_sum := (Finset.mem_filter.mp hm).2
    have hfib_eq : NoS.filter (fun v => prof v = m) =
        (Finset.univ : Finset (Fin k → DualGroup G)).filter (fun v => ∀ γ, prof v γ = m γ) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, NoS]
      constructor
      · rintro ⟨_, hpm⟩ γ; exact congrFun hpm γ
      · intro hpm
        refine ⟨fun i => ?_, funext hpm⟩
        have hne1 : m (v i) ≠ 1 := (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hm_all (v i))).1
        have hmem_i : i ∈ Finset.univ.filter (fun j : Fin k => v j = v i) := by simp
        have hpos_c : 1 ≤ prof v (v i) := Finset.card_pos.mpr ⟨i, hmem_i⟩
        have hge2 : 1 < (Finset.univ.filter (fun j : Fin k => v j = v i)).card := by
          have heq : prof v (v i) = m (v i) := hpm (v i)
          dsimp [prof] at hpos_c heq
          omega
        obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hge2 i
        exact ⟨j, hji, (Finset.mem_filter.mp hj).2⟩
    rw [hfib_eq]
    have hconst : ∀ v ∈ (Finset.univ : Finset (Fin k → DualGroup G)).filter (fun v => ∀ γ, prof v γ = m γ),
        t ^ k / (Nat.factorial k : ℝ) * (∏ i : Fin k, ω (v i)) =
          t ^ k / (Nat.factorial k : ℝ) * (∏ γ : DualGroup G, (ω γ) ^ (m γ)) := by
      intro v hv
      rw [hprod_v v]
      congr 1
      refine Finset.prod_congr rfl (fun γ _ => by rw [(Finset.mem_filter.mp hv).2 γ])
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_nat := card_fiber_profile k m hm_sum
    have hcard_R : (((Finset.univ : Finset (Fin k → DualGroup G)).filter
        (fun v => ∀ γ, prof v γ = m γ)).card : ℝ) * (∏ γ : DualGroup G, (Nat.factorial (m γ) : ℝ)) =
        (Nat.factorial k : ℝ) := by exact_mod_cast hcard_nat
    have hprod_fac_pos : (0 : ℝ) < ∏ γ : DualGroup G, (Nat.factorial (m γ) : ℝ) :=
      Finset.prod_pos (fun γ _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hfac_k_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcard_div : (((Finset.univ : Finset (Fin k → DualGroup G)).filter
        (fun v => ∀ γ, prof v γ = m γ)).card : ℝ) / (Nat.factorial k : ℝ) =
        (∏ γ : DualGroup G, (Nat.factorial (m γ) : ℝ))⁻¹ := by
      rw [div_eq_iff hfac_k_pos.ne', ← hcard_R]
      field_simp [hprod_fac_pos.ne']
    have htk : t ^ k = ∏ γ : DualGroup G, t ^ (m γ) := by
      rw [Finset.prod_pow_eq_pow_sum, hm_sum]
    calc (((Finset.univ : Finset (Fin k → DualGroup G)).filter
            (fun v => ∀ γ, prof v γ = m γ)).card : ℝ) *
          (t ^ k / (Nat.factorial k : ℝ) * ∏ γ : DualGroup G, (ω γ) ^ (m γ))
        = ((((Finset.univ : Finset (Fin k → DualGroup G)).filter
            (fun v => ∀ γ, prof v γ = m γ)).card : ℝ) / (Nat.factorial k : ℝ)) *
          (t ^ k * ∏ γ : DualGroup G, (ω γ) ^ (m γ)) := by ring
      _ = (∏ γ : DualGroup G, (Nat.factorial (m γ) : ℝ))⁻¹ *
          ((∏ γ : DualGroup G, t ^ (m γ)) * ∏ γ : DualGroup G, (ω γ) ^ (m γ)) := by
          rw [hcard_div, htk]
      _ = ∏ γ : DualGroup G, (t * ω γ) ^ (m γ) / (Nat.factorial (m γ) : ℝ) := by
          rw [← Finset.prod_mul_distrib, Finset.prod_div_distrib, div_eq_inv_mul]
          congr 1
          refine Finset.prod_congr rfl (fun γ _ => by rw [mul_pow])
  -- Solve for ∑ v ∈ NoS, ∏ ω (v i)
  have hmain : (t ^ k / (Nat.factorial k : ℝ)) * (∑ v ∈ NoS, ∏ i : Fin k, ω (v i)) ≤
      Real.exp (t ^ 2 * W ^ 2) := by
    rw [hNoS_eq]; exact hexpand
  have ht2W2 : t ^ 2 * W ^ 2 = (k : ℝ) / 2 := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp only [t, div_pow, mul_pow, Real.sq_sqrt hk_nn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hW_pos.ne']
  rw [ht2W2] at hmain
  have hexp_eq : Real.exp ((k : ℝ) / 2) = (Real.sqrt (Real.exp 1)) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos 1).le,
      ← Real.exp_mul, one_mul]
    congr 1; ring
  have hfac_le_pow : Real.sqrt (Nat.factorial k : ℝ) ≤ (Real.sqrt (k : ℝ)) ^ k := by
    have hnat : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc Real.sqrt (Nat.factorial k : ℝ)
        ≤ Real.sqrt ((k : ℝ) ^ k) := Real.sqrt_le_sqrt hnat
      _ = (Real.sqrt (k : ℝ)) ^ k := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
            mul_comm, Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsqfac_pos : (0 : ℝ) < Real.sqrt (Nat.factorial k : ℝ) := Real.sqrt_pos.mpr hfac_pos
  have htk_pos : 0 < t ^ k := pow_pos ht_pos k
  have h1 : (∑ v ∈ NoS, ∏ i : Fin k, ω (v i)) ≤
      (Nat.factorial k : ℝ) * Real.exp ((k : ℝ) / 2) / t ^ k := by
    rw [le_div_iff₀ htk_pos]
    have hmul := mul_le_mul_of_nonneg_left hmain hfac_pos.le
    have hsimp : (Nat.factorial k : ℝ) * (t ^ k / (Nat.factorial k : ℝ) * ∑ v ∈ NoS, ∏ i : Fin k, ω (v i)) =
        (∑ v ∈ NoS, ∏ i : Fin k, ω (v i)) * t ^ k := by field_simp [hfac_pos.ne']
    linarith
  have h2 : (Nat.factorial k : ℝ) * Real.exp ((k : ℝ) / 2) / t ^ k =
      (Nat.factorial k : ℝ) * (Real.sqrt (2 * Real.exp 1)) ^ k / (Real.sqrt (k : ℝ)) ^ k * W ^ k := by
    rw [hexp_eq]
    have hrt : Real.sqrt (2 * Real.exp 1) = Real.sqrt 2 * Real.sqrt (Real.exp 1) :=
      Real.sqrt_mul (by norm_num) _
    rw [hrt, mul_pow]
    simp only [t, div_pow, mul_pow]
    have hsk : (Real.sqrt (k : ℝ)) ^ k ≠ 0 := pow_ne_zero k (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)).ne'
    have hs2 : (Real.sqrt 2) ^ k ≠ 0 := pow_ne_zero k (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hWk : W ^ k ≠ 0 := pow_ne_zero k hW_pos.ne'
    field_simp [hsk, hs2, hWk]
  have h3 : (Nat.factorial k : ℝ) * (Real.sqrt (2 * Real.exp 1)) ^ k / (Real.sqrt (k : ℝ)) ^ k * W ^ k ≤
      (Nat.factorial k : ℝ) * (Real.sqrt (2 * Real.exp 1)) ^ k / Real.sqrt (Nat.factorial k : ℝ) * W ^ k := by
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hW_pos.le k)
    exact div_le_div_of_nonneg_left (by positivity) hsqfac_pos hfac_le_pow
  exact le_trans h1 (by rw [h2]; exact h3)

private lemma ESharp_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (t₁ t₂ : ℕ) (ω : DualGroup G → ℝ) (hω : ∀ γ, 0 ≤ ω γ) (Γ : Finset (DualGroup G)) :
    0 ≤ ESharp G t₁ t₂ ω Γ := by
  unfold ESharp
  split_ifs
  · norm_num
  · refine Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_))
    split_ifs
    · exact Finset.prod_nonneg (fun γ _ => hω γ)
    · rfl

private lemma card_inj_with_image {G : Type*} [AddCommGroup G] [Fintype G]
    (l : ℕ) (A : Finset (DualGroup G)) (hAl : A.card = l) :
    letI : Fintype (DualGroup G) := dualFintype G
    (Finset.univ.filter (fun u : Fin l → DualGroup G => Function.Injective u ∧ Finset.univ.image u = A)).card =
      Nat.factorial l := by
  letI : Fintype (DualGroup G) := dualFintype G
  have hbij : (Finset.univ.filter (fun u : Fin l → DualGroup G => Function.Injective u ∧ Finset.univ.image u = A)).card =
      Fintype.card (Fin l ≃ A) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (u : Fin l → DualGroup G) hu =>
      Equiv.ofBijective (fun i => ⟨u i, by
        have h := (Finset.mem_filter.mp hu).2.2
        rw [← h]; exact Finset.mem_image_of_mem u (Finset.mem_univ i)⟩)
        ⟨fun i j hij => (Finset.mem_filter.mp hu).2.1 (congrArg Subtype.val hij),
         fun ⟨y, hy⟩ => by
           rw [← (Finset.mem_filter.mp hu).2.2, Finset.mem_image] at hy
           obtain ⟨i, _, rfl⟩ := hy
           exact ⟨i, rfl⟩⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ heq
      funext i
      exact congrArg (fun e : Fin l ≃ A => (e i).val) heq
    · intro e _
      refine ⟨fun i => (e i).val, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i j hij => e.injective (Subtype.ext hij), ?_⟩
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).prop
        · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
      · ext i; rfl
  rw [hbij, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin l))
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAl]))), Fintype.card_perm, Fintype.card_fin]

private lemma inj_pairs_fiber_le {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (DualGroup G)) (ω : DualGroup G → ℝ) (hω : ∀ γ, 0 ≤ ω γ)
    (l₁ l₂ i : ℕ) (lam : DualGroup G) :
    letI : Fintype (DualGroup G) := dualFintype G
    let P := (Finset.univ : Finset (DualGroup G)).powersetCard l₁ ×ˢ
             (Finset.univ : Finset (DualGroup G)).powersetCard l₂
    (∑ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i),
      if (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam) then
        (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) else 0) ≤
      (∑ C ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i, ∏ γ ∈ C, (ω γ) ^ 2) *
        ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam)) := by
  letI : Fintype (DualGroup G) := dualFintype G
  intro P
  let Tri := (Finset.univ : Finset (DualGroup G)).powersetCard i ×ˢ
             ((Finset.univ : Finset (DualGroup G)).powersetCard (l₁ - i) ×ˢ
              (Finset.univ : Finset (DualGroup G)).powersetCard (l₂ - i))
  let φ : Finset (DualGroup G) × Finset (DualGroup G) →
      Finset (DualGroup G) × (Finset (DualGroup G) × Finset (DualGroup G)) :=
    fun p => (p.1 ∩ p.2, (p.1 \ p.2, p.2 \ p.1))
  let termQ : Finset (DualGroup G) × (Finset (DualGroup G) × Finset (DualGroup G)) → ℝ :=
    fun q => (∏ γ ∈ q.1, (ω γ) ^ 2) *
      (if Disjoint q.2.1 q.2.2 ∧ (∑ γ ∈ q.2.1, γ) - (∑ γ ∈ q.2.2, γ) ∈ Γ.image (· + lam) then
        ∏ γ ∈ q.2.1 ∪ q.2.2, ω γ else 0)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    have hC : p₁.1 ∩ p₁.2 = p₂.1 ∩ p₂.2 := congrArg Prod.fst heq
    have hD1 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg (fun x => x.2.1) heq
    have hD2 : p₁.2 \ p₁.1 = p₂.2 \ p₂.1 := congrArg (fun x => x.2.2) heq
    apply Prod.ext
    · rw [← Finset.sdiff_union_inter p₁.1 p₁.2, hD1, hC, Finset.sdiff_union_inter]
    · rw [← Finset.sdiff_union_inter p₁.2 p₁.1, Finset.inter_comm p₁.2 p₁.1, hD2, hC,
          Finset.inter_comm p₂.1 p₂.2, Finset.sdiff_union_inter]
  have hφ_mem : (P.filter (fun p => (p.1 ∩ p.2).card = i)).image φ ⊆ Tri := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter] at hp
    obtain ⟨hpP, hpI⟩ := hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpP
    simp only [Tri, φ, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hpI⟩, ⟨Finset.subset_univ _, ?_⟩, ⟨Finset.subset_univ _, ?_⟩⟩
    · have h := Finset.card_sdiff_add_card_inter p.1 p.2
      omega
    · have h := Finset.card_sdiff_add_card_inter p.2 p.1
      rw [Finset.inter_comm p.2 p.1] at h
      omega
  have hterm_eq : ∀ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i),
      (if (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam) then
        (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) else 0) = termQ (φ p) := by
    intro p _
    have hdisj : Disjoint (p.1 \ p.2) (p.2 \ p.1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hsum1 : (∑ γ ∈ p.1, γ) = (∑ γ ∈ p.1 ∩ p.2, γ) + (∑ γ ∈ p.1 \ p.2, γ) := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter p.1 p.2),
          Finset.sdiff_union_inter]
    have hsum2 : (∑ γ ∈ p.2, γ) = (∑ γ ∈ p.1 ∩ p.2, γ) + (∑ γ ∈ p.2 \ p.1, γ) := by
      rw [add_comm, Finset.inter_comm p.1 p.2,
          ← Finset.sum_union (Finset.disjoint_sdiff_inter p.2 p.1), Finset.sdiff_union_inter]
    have hdiff_eq : (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) =
        (∑ γ ∈ p.1 \ p.2, γ) - (∑ γ ∈ p.2 \ p.1, γ) := by
      rw [hsum1, hsum2]; abel
    have hprod1 : (∏ γ ∈ p.1, ω γ) = (∏ γ ∈ p.1 ∩ p.2, ω γ) * (∏ γ ∈ p.1 \ p.2, ω γ) := by
      rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter p.1 p.2),
          Finset.sdiff_union_inter]
    have hprod2 : (∏ γ ∈ p.2, ω γ) = (∏ γ ∈ p.1 ∩ p.2, ω γ) * (∏ γ ∈ p.2 \ p.1, ω γ) := by
      rw [mul_comm, Finset.inter_comm p.1 p.2,
          ← Finset.prod_union (Finset.disjoint_sdiff_inter p.2 p.1), Finset.sdiff_union_inter]
    have hprod_eq : (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) =
        (∏ γ ∈ p.1 ∩ p.2, (ω γ) ^ 2) * (∏ γ ∈ (p.1 \ p.2) ∪ (p.2 \ p.1), ω γ) := by
      rw [hprod1, hprod2, Finset.prod_union hdisj, Finset.prod_pow]
      ring
    simp only [termQ, φ, hdisj, true_and, hdiff_eq]
    split_ifs
    · exact hprod_eq
    · ring
  have hmap : (∑ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i),
      if (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam) then
        (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) else 0) ≤ ∑ q ∈ Tri, termQ q := by
    calc (∑ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i),
            if (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam) then
              (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) else 0)
        = ∑ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i), termQ (φ p) :=
            Finset.sum_congr rfl hterm_eq
      _ = ∑ q ∈ (P.filter (fun p => (p.1 ∩ p.2).card = i)).image φ, termQ q :=
            (Finset.sum_image (fun _ _ _ _ h => hφ_inj h)).symm
      _ ≤ ∑ q ∈ Tri, termQ q :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_mem (fun q _ _ => by
              simp only [termQ]
              refine mul_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) ?_
              split_ifs
              · exact Finset.prod_nonneg (fun γ _ => hω γ)
              · rfl)
  have htri_eq : (∑ q ∈ Tri, termQ q) =
      (∑ C ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i, ∏ γ ∈ C, (ω γ) ^ 2) *
        (∑ Δ₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard (l₁ - i),
          ∑ Δ₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard (l₂ - i),
            if Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ.image (· + lam) then
              ∏ γ ∈ Δ₁ ∪ Δ₂, ω γ else 0) := by
    simp only [Tri, termQ, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  have hesharp_le : (∑ Δ₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard (l₁ - i),
      ∑ Δ₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard (l₂ - i),
        if Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ.image (· + lam) then
          ∏ γ ∈ Δ₁ ∪ Δ₂, ω γ else 0) ≤
      ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam)) := by
    unfold ESharp
    split_ifs with h00
    · rcases h00 with ⟨h01, h02⟩
      rw [h01, h02]
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.disjoint_empty_left,
        true_and, Finset.union_empty, Finset.prod_empty]
      split_ifs <;> norm_num
    · exact le_rfl
  exact le_trans hmap (by
    rw [htri_eq]
    exact mul_le_mul_of_nonneg_left hesharp_le
      (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))))

private lemma inj_pairs_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (DualGroup G)) (ω : DualGroup G → ℝ) (hω : ∀ γ, 0 ≤ ω γ)
    (l₁ l₂ : ℕ) (lam : DualGroup G) :
    letI : Fintype (DualGroup G) := dualFintype G
    (∑ u₁ ∈ (Finset.univ : Finset (Fin l₁ → DualGroup G)).filter Function.Injective,
      ∑ u₂ ∈ (Finset.univ : Finset (Fin l₂ → DualGroup G)).filter Function.Injective,
        if (∑ i : Fin l₁, u₁ i) - (∑ j : Fin l₂, u₂ j) ∈ Γ.image (· + lam) then
          (∏ i : Fin l₁, ω (u₁ i)) * (∏ j : Fin l₂, ω (u₂ j))
        else 0) ≤
      ∑ i ∈ Finset.range (min l₁ l₂ + 1),
        ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
          (l2NormDual G ω) ^ (2 * i) *
          ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam)) := by
  letI : Fintype (DualGroup G) := dualFintype G
  let Inj₁ : Finset (Fin l₁ → DualGroup G) := Finset.univ.filter Function.Injective
  let Inj₂ : Finset (Fin l₂ → DualGroup G) := Finset.univ.filter Function.Injective
  have hcard_inj := @card_inj_with_image G _ _
  have hstep1 : (∑ u₁ ∈ Inj₁, ∑ u₂ ∈ Inj₂,
        if (∑ i : Fin l₁, u₁ i) - (∑ j : Fin l₂, u₂ j) ∈ Γ.image (· + lam) then
          (∏ i : Fin l₁, ω (u₁ i)) * (∏ j : Fin l₂, ω (u₂ j))
        else 0) =
      (Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) *
        ∑ A₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₁,
          ∑ A₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₂,
            if (∑ γ ∈ A₁, γ) - (∑ γ ∈ A₂, γ) ∈ Γ.image (· + lam) then
              (∏ γ ∈ A₁, ω γ) * (∏ γ ∈ A₂, ω γ)
            else 0 := by
    have hmap1 : ∀ u₁ ∈ Inj₁, Finset.univ.image u₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₁ := by
      intro u₁ hu₁
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hu₁).2, Finset.card_univ, Fintype.card_fin]
    have hmap2 : ∀ u₂ ∈ Inj₂, Finset.univ.image u₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₂ := by
      intro u₂ hu₂
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hu₂).2, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u₁ => Finset.univ.image u₁) hmap1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A₁ hA₁ => ?_)
    have hA₁c : A₁.card = l₁ := (Finset.mem_powersetCard.mp hA₁).2
    have hinner1 : ∀ u₁ ∈ Inj₁.filter (fun u => Finset.univ.image u = A₁),
        (∑ u₂ ∈ Inj₂, if (∑ i : Fin l₁, u₁ i) - (∑ j : Fin l₂, u₂ j) ∈ Γ.image (· + lam) then
          (∏ i : Fin l₁, ω (u₁ i)) * (∏ j : Fin l₂, ω (u₂ j)) else 0) =
        (Nat.factorial l₂ : ℝ) * ∑ A₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₂,
          if (∑ γ ∈ A₁, γ) - (∑ γ ∈ A₂, γ) ∈ Γ.image (· + lam) then
            (∏ γ ∈ A₁, ω γ) * (∏ γ ∈ A₂, ω γ) else 0 := by
      intro u₁ hu₁
      have hu₁inj : Function.Injective u₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
      have hu₁im : Finset.univ.image u₁ = A₁ := (Finset.mem_filter.mp hu₁).2
      have hsum1 : (∑ i : Fin l₁, u₁ i) = ∑ γ ∈ A₁, γ := by
        rw [← hu₁im, Finset.sum_image (fun _ _ _ _ h => hu₁inj h)]
      have hprod1 : (∏ i : Fin l₁, ω (u₁ i)) = ∏ γ ∈ A₁, ω γ := by
        rw [← hu₁im, Finset.prod_image (fun _ _ _ _ h => hu₁inj h)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u₂ => Finset.univ.image u₂) hmap2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A₂ hA₂ => ?_)
      have hA₂c : A₂.card = l₂ := (Finset.mem_powersetCard.mp hA₂).2
      have hconst2 : ∀ u₂ ∈ Inj₂.filter (fun u => Finset.univ.image u = A₂),
          (if (∑ i : Fin l₁, u₁ i) - (∑ j : Fin l₂, u₂ j) ∈ Γ.image (· + lam) then
            (∏ i : Fin l₁, ω (u₁ i)) * (∏ j : Fin l₂, ω (u₂ j)) else 0) =
          (if (∑ γ ∈ A₁, γ) - (∑ γ ∈ A₂, γ) ∈ Γ.image (· + lam) then
            (∏ γ ∈ A₁, ω γ) * (∏ γ ∈ A₂, ω γ) else 0) := by
        intro u₂ hu₂
        have hu₂inj : Function.Injective u₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
        have hu₂im : Finset.univ.image u₂ = A₂ := (Finset.mem_filter.mp hu₂).2
        have hsum2 : (∑ j : Fin l₂, u₂ j) = ∑ γ ∈ A₂, γ := by
          rw [← hu₂im, Finset.sum_image (fun _ _ _ _ h => hu₂inj h)]
        have hprod2 : (∏ j : Fin l₂, ω (u₂ j)) = ∏ γ ∈ A₂, ω γ := by
          rw [← hu₂im, Finset.prod_image (fun _ _ _ _ h => hu₂inj h)]
        rw [hsum1, hsum2, hprod1, hprod2]
      rw [Finset.sum_congr rfl hconst2, Finset.sum_const, nsmul_eq_mul]
      have hc2 : (Inj₂.filter (fun u => Finset.univ.image u = A₂)).card = Nat.factorial l₂ := by
        convert hcard_inj l₂ A₂ hA₂c using 2
        ext u; simp [Inj₂]
      rw [hc2]
    rw [Finset.sum_congr rfl hinner1, Finset.sum_const, nsmul_eq_mul]
    have hc1 : (Inj₁.filter (fun u => Finset.univ.image u = A₁)).card = Nat.factorial l₁ := by
      convert hcard_inj l₁ A₁ hA₁c using 2
      ext u; simp [Inj₁]
    rw [hc1, mul_assoc]
  rw [hstep1]
  -- Step 2: Partition pairs (A₁, A₂) by i = (A₁ ∩ A₂).card
  have hpow_sum : ∀ (i : ℕ),
      (∑ C ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i, ∏ γ ∈ C, (ω γ) ^ 2) ≤
        ((Nat.factorial i : ℝ)⁻¹) * (l2NormDual G ω) ^ (2 * i) := by
    intro i
    have hfac_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
    have hmul : (Nat.factorial i : ℝ) *
        (∑ C ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i, ∏ γ ∈ C, (ω γ) ^ 2) ≤
        (l2NormDual G ω) ^ (2 * i) := by
      have hWsq : (l2NormDual G ω) ^ (2 * i) = (∑ γ : DualGroup G, (ω γ) ^ 2) ^ i := by
        unfold l2NormDual
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      rw [hWsq]
      have hpow_eq : (∑ γ : DualGroup G, (ω γ) ^ 2) ^ i =
          ∑ u : Fin i → DualGroup G, ∏ j : Fin i, (ω (u j)) ^ 2 := by
        rw [Fintype.sum_pow]
      rw [hpow_eq]
      let InjI : Finset (Fin i → DualGroup G) := Finset.univ.filter Function.Injective
      have hle_all : (∑ u ∈ InjI, ∏ j : Fin i, (ω (u j)) ^ 2) ≤
          ∑ u : Fin i → DualGroup G, ∏ j : Fin i, (ω (u j)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun u => Finset.prod_nonneg (fun j _ => sq_nonneg _))
      have heq_inj : (∑ u ∈ InjI, ∏ j : Fin i, (ω (u j)) ^ 2) =
          (Nat.factorial i : ℝ) *
            ∑ C ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i, ∏ γ ∈ C, (ω γ) ^ 2 := by
        have hmapI : ∀ u ∈ InjI, Finset.univ.image u ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i := by
          intro u hu
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hu).2, Finset.card_univ, Fintype.card_fin]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => Finset.univ.image u) hmapI, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun C hC => ?_)
        have hCc : C.card = i := (Finset.mem_powersetCard.mp hC).2
        have hconst : ∀ u ∈ InjI.filter (fun u => Finset.univ.image u = C),
            (∏ j : Fin i, (ω (u j)) ^ 2) = ∏ γ ∈ C, (ω γ) ^ 2 := by
          intro u hu
          have huinj : Function.Injective u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have huim : Finset.univ.image u = C := (Finset.mem_filter.mp hu).2
          rw [← huim, Finset.prod_image (fun _ _ _ _ h => huinj h)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcI : (InjI.filter (fun u => Finset.univ.image u = C)).card = Nat.factorial i := by
          convert hcard_inj i C hCc using 2
          ext u; simp [InjI]
        rw [hcI]
      linarith
    rw [inv_mul_eq_div, le_div_iff₀ hfac_pos]
    linarith
  -- Group (A₁, A₂) by i = (A₁ ∩ A₂).card
  let P := (Finset.univ : Finset (DualGroup G)).powersetCard l₁ ×ˢ
           (Finset.univ : Finset (DualGroup G)).powersetCard l₂
  have hprod_sum : (∑ A₁ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₁,
      ∑ A₂ ∈ (Finset.univ : Finset (DualGroup G)).powersetCard l₂,
        if (∑ γ ∈ A₁, γ) - (∑ γ ∈ A₂, γ) ∈ Γ.image (· + lam) then
          (∏ γ ∈ A₁, ω γ) * (∏ γ ∈ A₂, ω γ) else 0) =
      ∑ i ∈ Finset.range (min l₁ l₂ + 1),
        ∑ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i),
          if (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam) then
            (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) else 0 := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Finset (DualGroup G) × Finset (DualGroup G) => (p.1 ∩ p.2).card)
      (t := Finset.range (min l₁ l₂ + 1))]
    intro p hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rw [Finset.mem_range]
    have h1 : (p.1 ∩ p.2).card ≤ l₁ := le_trans (Finset.card_le_card Finset.inter_subset_left) hp.1.2.le
    have h2 : (p.1 ∩ p.2).card ≤ l₂ := le_trans (Finset.card_le_card Finset.inter_subset_right) hp.2.2.le
    omega
  rw [hprod_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hfib_le := inj_pairs_fiber_le Γ ω hω l₁ l₂ i lam
  calc (Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) *
        (∑ p ∈ P.filter (fun p => (p.1 ∩ p.2).card = i),
          if (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam) then
            (∏ γ ∈ p.1, ω γ) * (∏ γ ∈ p.2, ω γ) else 0)
      ≤ (Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) *
        ((∑ C ∈ (Finset.univ : Finset (DualGroup G)).powersetCard i, ∏ γ ∈ C, (ω γ) ^ 2) *
          ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam))) :=
        mul_le_mul_of_nonneg_left hfib_le (by positivity)
    _ ≤ (Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) *
        (((Nat.factorial i : ℝ)⁻¹ * (l2NormDual G ω) ^ (2 * i)) *
          ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hpow_sum i) (ESharp_nonneg _ _ ω hω _)) (by positivity)
    _ = ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
          (l2NormDual G ω) ^ (2 * i) *
          ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam)) := by
        rw [div_eq_mul_inv]; ring

private lemma claim_12_inner_cs (m t₁ t₂ : ℕ) (ht₁ : t₁ ≤ m) (ht₂ : t₂ ≤ m) :
    let α : ℝ := Real.sqrt (2 * Real.exp 1)
    (∑ i ∈ Finset.range (min (m - t₁) (m - t₂) + 1),
      α ^ (m - t₁ - i) * α ^ (m - t₂ - i) /
        ((Nat.factorial i : ℝ) *
          Real.sqrt (Nat.factorial (m - t₁ - i) : ℝ) *
          Real.sqrt (Nat.factorial (m - t₂ - i) : ℝ))) ≤
      (2 : ℝ) ^ (4 * m) /
        Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ)) := by
  intro α
  set a : ℕ := m - t₁
  set b : ℕ := m - t₂
  have ha_le : a ≤ m := Nat.sub_le m t₁
  have hb_le : b ≤ m := Nat.sub_le m t₂
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hα_sq : α ^ 2 = 2 * Real.exp 1 := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < Real.sqrt ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  rw [le_div_iff₀ hden_pos, Finset.sum_mul]
  -- Rewrite each term as (√(C(a,i)) * α^(a-i)) * (√(C(b,i)) * α^(b-i))
  have hterm : ∀ i ∈ Finset.range (min a b + 1),
      α ^ (a - i) * α ^ (b - i) /
        ((Nat.factorial i : ℝ) * Real.sqrt (Nat.factorial (a - i) : ℝ) *
          Real.sqrt (Nat.factorial (b - i) : ℝ)) *
        Real.sqrt ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) =
      (Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i)) *
        (Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i)) := by
    intro i hi
    have hi_le : i ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hia : i ≤ a := le_trans hi_le (min_le_left _ _)
    have hib : i ≤ b := le_trans hi_le (min_le_right _ _)
    have hca : (Nat.choose a i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (a - i) : ℝ) =
        (Nat.factorial a : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hia
    have hcb : (Nat.choose b i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (b - i) : ℝ) =
        (Nat.factorial b : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hib
    have hsqa : Real.sqrt (Nat.factorial a : ℝ) =
        Real.sqrt (Nat.choose a i : ℝ) * Real.sqrt (Nat.factorial i : ℝ) *
          Real.sqrt (Nat.factorial (a - i) : ℝ) := by
      rw [← hca, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsqb : Real.sqrt (Nat.factorial b : ℝ) =
        Real.sqrt (Nat.choose b i : ℝ) * Real.sqrt (Nat.factorial i : ℝ) *
          Real.sqrt (Nat.factorial (b - i) : ℝ) := by
      rw [← hcb, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsq_ab : Real.sqrt ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) =
        Real.sqrt (Nat.factorial a : ℝ) * Real.sqrt (Nat.factorial b : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hsqi_sq : Real.sqrt (Nat.factorial i : ℝ) * Real.sqrt (Nat.factorial i : ℝ) =
        (Nat.factorial i : ℝ) := Real.mul_self_sqrt (by positivity)
    have hfi_ne : (Nat.factorial i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos i)).ne'
    have hfai_ne : Real.sqrt (Nat.factorial (a - i) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have hfbi_ne : Real.sqrt (Nat.factorial (b - i) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    rw [hsq_ab, hsqa, hsqb]
    field_simp [hfi_ne, hfai_ne, hfbi_ne]
    rw [sq, hsqi_sq]
    ring
  rw [Finset.sum_congr rfl hterm]
  -- Apply Cauchy-Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (min a b + 1))
    (fun i => Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i))
    (fun i => Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i))
  have hsum_a : (∑ i ∈ Finset.range (min a b + 1),
      (Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i)) ^ 2) ≤ (16 : ℝ) ^ m := by
    have hsub : Finset.range (min a b + 1) ⊆ Finset.range (a + 1) :=
      Finset.range_mono (by omega)
    calc (∑ i ∈ Finset.range (min a b + 1), (Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i)) ^ 2)
        ≤ ∑ i ∈ Finset.range (a + 1), (Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ i ∈ Finset.range (a + 1), (1 : ℝ) ^ i * (α ^ 2) ^ (a - i) * (Nat.choose a i : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (a - i) 2, pow_mul,
            one_pow, one_mul, mul_comm]
      _ = (1 + α ^ 2) ^ a := (add_pow (1 : ℝ) (α ^ 2) a).symm
      _ ≤ (16 : ℝ) ^ a := by
          have h1 : 1 + α ^ 2 ≤ 16 := by
            rw [hα_sq]; linarith [Real.exp_one_lt_d9]
          exact pow_le_pow_left₀ (by positivity) h1 a
      _ ≤ (16 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) ha_le
  have hsum_b : (∑ i ∈ Finset.range (min a b + 1),
      (Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i)) ^ 2) ≤ (16 : ℝ) ^ m := by
    have hsub : Finset.range (min a b + 1) ⊆ Finset.range (b + 1) :=
      Finset.range_mono (by omega)
    calc (∑ i ∈ Finset.range (min a b + 1), (Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i)) ^ 2)
        ≤ ∑ i ∈ Finset.range (b + 1), (Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ i ∈ Finset.range (b + 1), (1 : ℝ) ^ i * (α ^ 2) ^ (b - i) * (Nat.choose b i : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (b - i) 2, pow_mul,
            one_pow, one_mul, mul_comm]
      _ = (1 + α ^ 2) ^ b := (add_pow (1 : ℝ) (α ^ 2) b).symm
      _ ≤ (16 : ℝ) ^ b := by
          have h1 : 1 + α ^ 2 ≤ 16 := by
            rw [hα_sq]; linarith [Real.exp_one_lt_d9]
          exact pow_le_pow_left₀ (by positivity) h1 b
      _ ≤ (16 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hb_le
  have h16 : (16 : ℝ) ^ m = (2 : ℝ) ^ (4 * m) := by
    rw [pow_mul]; norm_num
  have hsq_le : (∑ i ∈ Finset.range (min a b + 1),
      (Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i)) *
        (Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i))) ^ 2 ≤ ((2 : ℝ) ^ (4 * m)) ^ 2 := by
    calc _ ≤ (16 : ℝ) ^ m * (16 : ℝ) ^ m :=
            le_trans hcs (mul_le_mul hsum_a hsum_b
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
      _ = ((2 : ℝ) ^ (4 * m)) ^ 2 := by rw [h16, sq]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (min a b + 1),
      (Real.sqrt (Nat.choose a i : ℝ) * α ^ (a - i)) *
        (Real.sqrt (Nat.choose b i : ℝ) * α ^ (b - i)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * m)]

theorem prove_claim_12 : claim_12 := by
  intro G _ _ Γ ω hω _hωne m hm
  letI : Fintype (DualGroup G) := dualFintype G
  have hW_nn : 0 ≤ l2NormDual G ω := Real.sqrt_nonneg _
  by_cases hW0 : l2NormDual G ω = 0
  · have hω0 : ∀ γ : DualGroup G, ω γ = 0 := by
      intro γ
      have hsq : ∑ γ' : DualGroup G, (ω γ') ^ 2 = 0 := by
        have h1 : Real.sqrt (∑ γ' : DualGroup G, (ω γ') ^ 2) = 0 := hW0
        rwa [Real.sqrt_eq_zero (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h1
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq γ (Finset.mem_univ γ))
    have hE0 : E2m G m ω Γ = 0 := by
      unfold E2m
      refine Finset.sum_eq_zero (fun γ _ => Finset.sum_eq_zero (fun γ' _ => ?_))
      split_ifs
      · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m)) (hω0 _), zero_mul]
      · rfl
    rw [hE0, hW0, zero_pow (by omega : 2 * m ≠ 0), mul_zero, zero_mul]
  have hW_pos : 0 < l2NormDual G ω := lt_of_le_of_ne hW_nn (Ne.symm hW0)
  set W : ℝ := l2NormDual G ω
  set α : ℝ := Real.sqrt (2 * Real.exp 1)
  let supE : ℕ → ℕ → ℝ := fun t₁ t₂ => ⨆ lam : DualGroup G, ESharp G t₁ t₂ ω (Γ.image (· + lam))
  have hsupE_nn : ∀ t₁ t₂, 0 ≤ supE t₁ t₂ := fun t₁ t₂ => by
    have h0 := ESharp_nonneg t₁ t₂ ω hω (Γ.image (· + (0 : DualGroup G)))
    exact le_trans h0 (le_ciSup (f := fun lam : DualGroup G => ESharp G t₁ t₂ ω (Γ.image (· + lam)))
      (Set.finite_range _).bddAbove (0 : DualGroup G))
  -- Multiplicity-1 index set of u : Fin m → DualGroup G
  let sIdx : (Fin m → DualGroup G) → Finset (Fin m) :=
    fun u => Finset.univ.filter (fun i : Fin m => ∀ j : Fin m, u j = u i → j = i)
  -- Step 1: Bound the fiber of E2m over fixed (I₁, I₂) with |I₁| = l₁, |I₂| = l₂
  have hfiber_bound : ∀ (I₁ I₂ : Finset (Fin m)),
      (∑ γ ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₁),
        ∑ γ' ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₂),
          if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
            (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0) ≤
        ((Nat.factorial (m - I₁.card) : ℝ) * α ^ (m - I₁.card) /
          Real.sqrt (Nat.factorial (m - I₁.card) : ℝ) * W ^ (m - I₁.card)) *
        ((Nat.factorial (m - I₂.card) : ℝ) * α ^ (m - I₂.card) /
          Real.sqrt (Nat.factorial (m - I₂.card) : ℝ) * W ^ (m - I₂.card)) *
        ∑ i ∈ Finset.range (min I₁.card I₂.card + 1),
          ((Nat.factorial I₁.card : ℝ) * (Nat.factorial I₂.card : ℝ) / (Nat.factorial i : ℝ)) *
            W ^ (2 * i) * supE (I₁.card - i) (I₂.card - i) := by
    intro I₁ I₂
    set l₁ := I₁.card
    set l₂ := I₂.card
    let R₁ : Finset (Fin m) := Finset.univ \ I₁
    let R₂ : Finset (Fin m) := Finset.univ \ I₂
    have hR₁c : R₁.card = m - l₁ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₁), Finset.card_univ, Fintype.card_fin]
    have hR₂c : R₂.card = m - l₂ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₂), Finset.card_univ, Fintype.card_fin]
    let eI₁ : Fin l₁ ≃ {x : Fin m // x ∈ I₁} := (Fintype.equivFinOfCardEq (by simp [l₁])).symm
    let eR₁ : Fin (m - l₁) ≃ {x : Fin m // x ∈ R₁} := (Fintype.equivFinOfCardEq (by simp [hR₁c])).symm
    let eI₂ : Fin l₂ ≃ {x : Fin m // x ∈ I₂} := (Fintype.equivFinOfCardEq (by simp [l₂])).symm
    let eR₂ : Fin (m - l₂) ≃ {x : Fin m // x ∈ R₂} := (Fintype.equivFinOfCardEq (by simp [hR₂c])).symm
    let Inj₁ : Finset (Fin l₁ → DualGroup G) := Finset.univ.filter Function.Injective
    let Inj₂ : Finset (Fin l₂ → DualGroup G) := Finset.univ.filter Function.Injective
    let NoS₁ : Finset (Fin (m - l₁) → DualGroup G) :=
      Finset.univ.filter (fun v => ∀ i : Fin (m - l₁), ∃ j : Fin (m - l₁), j ≠ i ∧ v j = v i)
    let NoS₂ : Finset (Fin (m - l₂) → DualGroup G) :=
      Finset.univ.filter (fun v => ∀ i : Fin (m - l₂), ∃ j : Fin (m - l₂), j ≠ i ∧ v j = v i)
    let split₁ : (Fin m → DualGroup G) → (Fin l₁ → DualGroup G) × (Fin (m - l₁) → DualGroup G) :=
      fun γ => (fun k => γ (eI₁ k).val, fun k => γ (eR₁ k).val)
    let split₂ : (Fin m → DualGroup G) → (Fin l₂ → DualGroup G) × (Fin (m - l₂) → DualGroup G) :=
      fun γ' => (fun k => γ' (eI₂ k).val, fun k => γ' (eR₂ k).val)
    have hsplit₁_inj : Function.Injective split₁ := by
      intro γ₁ γ₂ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext x
      by_cases hx : x ∈ I₁
      · have := congrFun h1 (eI₁.symm ⟨x, hx⟩); simpa [split₁] using this
      · have hxR : x ∈ R₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have := congrFun h2 (eR₁.symm ⟨x, hxR⟩); simpa [split₁] using this
    have hsplit₂_inj : Function.Injective split₂ := by
      intro γ₁ γ₂ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext x
      by_cases hx : x ∈ I₂
      · have := congrFun h1 (eI₂.symm ⟨x, hx⟩); simpa [split₂] using this
      · have hxR : x ∈ R₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have := congrFun h2 (eR₂.symm ⟨x, hxR⟩); simpa [split₂] using this
    have hsplit₁_mem : ∀ γ, sIdx γ = I₁ → split₁ γ ∈ Inj₁ ×ˢ NoS₁ := by
      intro γ hγ
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
        have haI : (eI₁ a).val ∈ sIdx γ := by rw [hγ]; exact (eI₁ a).prop
        have huniq := (Finset.mem_filter.mp haI).2 (eI₁ b).val hab.symm
        exact eI₁.injective (Subtype.ext huniq.symm)
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a => ?_⟩
        have haR : (eR₁ a).val ∉ sIdx γ := by rw [hγ]; exact (Finset.mem_sdiff.mp (eR₁ a).prop).2
        simp only [sIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at haR
        obtain ⟨j, hjeq, hjne⟩ := haR
        have hjR : j ∈ R₁ := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ j, fun hjI => ?_⟩
          rw [← hγ] at hjI
          have := (Finset.mem_filter.mp hjI).2 (eR₁ a).val hjeq.symm
          exact hjne this.symm
        refine ⟨eR₁.symm ⟨j, hjR⟩, ?_, by simpa [split₁] using hjeq⟩
        intro heq
        have := congrArg (fun k => (eR₁ k).val) heq
        simp only [Equiv.apply_symm_apply] at this
        exact hjne this
    have hsplit₂_mem : ∀ γ', sIdx γ' = I₂ → split₂ γ' ∈ Inj₂ ×ˢ NoS₂ := by
      intro γ' hγ'
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
        have haI : (eI₂ a).val ∈ sIdx γ' := by rw [hγ']; exact (eI₂ a).prop
        have huniq := (Finset.mem_filter.mp haI).2 (eI₂ b).val hab.symm
        exact eI₂.injective (Subtype.ext huniq.symm)
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a => ?_⟩
        have haR : (eR₂ a).val ∉ sIdx γ' := by rw [hγ']; exact (Finset.mem_sdiff.mp (eR₂ a).prop).2
        simp only [sIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at haR
        obtain ⟨j, hjeq, hjne⟩ := haR
        have hjR : j ∈ R₂ := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ j, fun hjI => ?_⟩
          rw [← hγ'] at hjI
          have := (Finset.mem_filter.mp hjI).2 (eR₂ a).val hjeq.symm
          exact hjne this.symm
        refine ⟨eR₂.symm ⟨j, hjR⟩, ?_, by simpa [split₂] using hjeq⟩
        intro heq
        have := congrArg (fun k => (eR₂ k).val) heq
        simp only [Equiv.apply_symm_apply] at this
        exact hjne this
    have hsum_split₁ : ∀ γ : Fin m → DualGroup G,
        (∑ i : Fin m, γ i) = (∑ k : Fin l₁, (split₁ γ).1 k) + (∑ k : Fin (m - l₁), (split₁ γ).2 k) := by
      intro γ
      have hpart : (∑ i : Fin m, γ i) = (∑ i ∈ I₁, γ i) + (∑ i ∈ R₁, γ i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I₁)]
      rw [hpart]
      congr 1
      · rw [← Finset.sum_attach I₁]
        exact (Equiv.sum_comp eI₁ (fun x : {x : Fin m // x ∈ I₁} => γ x.val)).symm
      · rw [← Finset.sum_attach R₁]
        exact (Equiv.sum_comp eR₁ (fun x : {x : Fin m // x ∈ R₁} => γ x.val)).symm
    have hsum_split₂ : ∀ γ' : Fin m → DualGroup G,
        (∑ i : Fin m, γ' i) = (∑ k : Fin l₂, (split₂ γ').1 k) + (∑ k : Fin (m - l₂), (split₂ γ').2 k) := by
      intro γ'
      have hpart : (∑ i : Fin m, γ' i) = (∑ i ∈ I₂, γ' i) + (∑ i ∈ R₂, γ' i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I₂)]
      rw [hpart]
      congr 1
      · rw [← Finset.sum_attach I₂]
        exact (Equiv.sum_comp eI₂ (fun x : {x : Fin m // x ∈ I₂} => γ' x.val)).symm
      · rw [← Finset.sum_attach R₂]
        exact (Equiv.sum_comp eR₂ (fun x : {x : Fin m // x ∈ R₂} => γ' x.val)).symm
    have hprod_split₁ : ∀ γ : Fin m → DualGroup G,
        (∏ i : Fin m, ω (γ i)) = (∏ k : Fin l₁, ω ((split₁ γ).1 k)) * (∏ k : Fin (m - l₁), ω ((split₁ γ).2 k)) := by
      intro γ
      have hpart : (∏ i : Fin m, ω (γ i)) = (∏ i ∈ I₁, ω (γ i)) * (∏ i ∈ R₁, ω (γ i)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I₁)]
      rw [hpart]
      congr 1
      · rw [← Finset.prod_attach I₁]
        exact (Equiv.prod_comp eI₁ (fun x : {x : Fin m // x ∈ I₁} => ω (γ x.val))).symm
      · rw [← Finset.prod_attach R₁]
        exact (Equiv.prod_comp eR₁ (fun x : {x : Fin m // x ∈ R₁} => ω (γ x.val))).symm
    have hprod_split₂ : ∀ γ' : Fin m → DualGroup G,
        (∏ i : Fin m, ω (γ' i)) = (∏ k : Fin l₂, ω ((split₂ γ').1 k)) * (∏ k : Fin (m - l₂), ω ((split₂ γ').2 k)) := by
      intro γ'
      have hpart : (∏ i : Fin m, ω (γ' i)) = (∏ i ∈ I₂, ω (γ' i)) * (∏ i ∈ R₂, ω (γ' i)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I₂)]
      rw [hpart]
      congr 1
      · rw [← Finset.prod_attach I₂]
        exact (Equiv.prod_comp eI₂ (fun x : {x : Fin m // x ∈ I₂} => ω (γ' x.val))).symm
      · rw [← Finset.prod_attach R₂]
        exact (Equiv.prod_comp eR₂ (fun x : {x : Fin m // x ∈ R₂} => ω (γ' x.val))).symm
    -- Bound by summing over (NoS₁ × NoS₂) and (Inj₁ × Inj₂)
    have hsplit_le : (∑ γ ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₁),
        ∑ γ' ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₂),
          if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
            (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0) ≤
        ∑ v₁ ∈ NoS₁, ∑ v₂ ∈ NoS₂,
          (∏ k : Fin (m - l₁), ω (v₁ k)) * (∏ k : Fin (m - l₂), ω (v₂ k)) *
            (∑ u₁ ∈ Inj₁, ∑ u₂ ∈ Inj₂,
              if (∑ k : Fin l₁, u₁ k) - (∑ k : Fin l₂, u₂ k) ∈
                  Γ.image (· + ((∑ k : Fin (m - l₂), v₂ k) - (∑ k : Fin (m - l₁), v₁ k))) then
                (∏ k : Fin l₁, ω (u₁ k)) * (∏ k : Fin l₂, ω (u₂ k)) else 0) := by
      let F₁ := (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₁)
      let F₂ := (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₂)
      let Ψ : (Fin m → DualGroup G) × (Fin m → DualGroup G) →
          ((Fin (m - l₁) → DualGroup G) × (Fin (m - l₂) → DualGroup G)) ×
          ((Fin l₁ → DualGroup G) × (Fin l₂ → DualGroup G)) :=
        fun p => (((split₁ p.1).2, (split₂ p.2).2), ((split₁ p.1).1, (split₂ p.2).1))
      have hΨ_inj : Function.Injective Ψ := by
        intro p₁ p₂ h
        have hv1 : (split₁ p₁.1).2 = (split₁ p₂.1).2 := congrArg (fun q => q.1.1) h
        have hv2 : (split₂ p₁.2).2 = (split₂ p₂.2).2 := congrArg (fun q => q.1.2) h
        have hu1 : (split₁ p₁.1).1 = (split₁ p₂.1).1 := congrArg (fun q => q.2.1) h
        have hu2 : (split₂ p₁.2).1 = (split₂ p₂.2).1 := congrArg (fun q => q.2.2) h
        exact Prod.ext (hsplit₁_inj (Prod.ext hu1 hv1)) (hsplit₂_inj (Prod.ext hu2 hv2))
      have hΨ_sub : (F₁ ×ˢ F₂).image Ψ ⊆ (NoS₁ ×ˢ NoS₂) ×ˢ (Inj₁ ×ˢ Inj₂) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_product] at hp
        have h1 := Finset.mem_product.mp (hsplit₁_mem p.1 (Finset.mem_filter.mp hp.1).2)
        have h2 := Finset.mem_product.mp (hsplit₂_mem p.2 (Finset.mem_filter.mp hp.2).2)
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h2.2⟩,
          Finset.mem_product.mpr ⟨h1.1, h2.1⟩⟩
      let gTerm : ((Fin (m - l₁) → DualGroup G) × (Fin (m - l₂) → DualGroup G)) ×
          ((Fin l₁ → DualGroup G) × (Fin l₂ → DualGroup G)) → ℝ :=
        fun q => (∏ k : Fin (m - l₁), ω (q.1.1 k)) * (∏ k : Fin (m - l₂), ω (q.1.2 k)) *
          (if (∑ k : Fin l₁, q.2.1 k) - (∑ k : Fin l₂, q.2.2 k) ∈
              Γ.image (· + ((∑ k : Fin (m - l₂), q.1.2 k) - (∑ k : Fin (m - l₁), q.1.1 k))) then
            (∏ k : Fin l₁, ω (q.2.1 k)) * (∏ k : Fin l₂, ω (q.2.2 k)) else 0)
      have hterm_eq : ∀ p : (Fin m → DualGroup G) × (Fin m → DualGroup G),
          (if (∑ i : Fin m, p.1 i) - (∑ j : Fin m, p.2 j) ∈ Γ then
            (∏ i : Fin m, ω (p.1 i)) * (∏ j : Fin m, ω (p.2 j)) else 0) = gTerm (Ψ p) := by
        intro p
        have hiff : ((∑ i : Fin m, p.1 i) - (∑ j : Fin m, p.2 j) ∈ Γ) ↔
            ((∑ k : Fin l₁, (split₁ p.1).1 k) - (∑ k : Fin l₂, (split₂ p.2).1 k) ∈
              Γ.image (· + ((∑ k : Fin (m - l₂), (split₂ p.2).2 k) - (∑ k : Fin (m - l₁), (split₁ p.1).2 k)))) := by
          rw [Finset.mem_image, hsum_split₁ p.1, hsum_split₂ p.2]
          constructor
          · intro hmem
            refine ⟨_, hmem, by abel⟩
          · rintro ⟨g, hg, heq⟩
            have hge : ((∑ k : Fin l₁, (split₁ p.1).1 k) + ∑ k : Fin (m - l₁), (split₁ p.1).2 k) -
                ((∑ k : Fin l₂, (split₂ p.2).1 k) + ∑ k : Fin (m - l₂), (split₂ p.2).2 k) = g := by
              calc ((∑ k : Fin l₁, (split₁ p.1).1 k) + ∑ k : Fin (m - l₁), (split₁ p.1).2 k) -
                    ((∑ k : Fin l₂, (split₂ p.2).1 k) + ∑ k : Fin (m - l₂), (split₂ p.2).2 k)
                  = ((∑ k : Fin l₁, (split₁ p.1).1 k) - (∑ k : Fin l₂, (split₂ p.2).1 k)) -
                    ((∑ k : Fin (m - l₂), (split₂ p.2).2 k) - (∑ k : Fin (m - l₁), (split₁ p.1).2 k)) := by abel
                _ = (g + ((∑ k : Fin (m - l₂), (split₂ p.2).2 k) - (∑ k : Fin (m - l₁), (split₁ p.1).2 k))) -
                    ((∑ k : Fin (m - l₂), (split₂ p.2).2 k) - (∑ k : Fin (m - l₁), (split₁ p.1).2 k)) := by rw [← heq]
                _ = g := by abel
            rwa [hge]
        simp only [gTerm, Ψ]
        by_cases hc : (∑ i : Fin m, p.1 i) - (∑ j : Fin m, p.2 j) ∈ Γ
        · rw [if_pos hc, if_pos (hiff.mp hc), hprod_split₁ p.1, hprod_split₂ p.2]; ring
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero]
      calc (∑ γ ∈ F₁, ∑ γ' ∈ F₂,
              if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
                (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0)
          = ∑ p ∈ F₁ ×ˢ F₂, gTerm (Ψ p) := by
              rw [← Finset.sum_product']; exact Finset.sum_congr rfl (fun p _ => hterm_eq p)
        _ = ∑ q ∈ (F₁ ×ˢ F₂).image Ψ, gTerm q :=
              (Finset.sum_image (fun _ _ _ _ h => hΨ_inj h)).symm
        _ ≤ ∑ q ∈ (NoS₁ ×ˢ NoS₂) ×ˢ (Inj₁ ×ˢ Inj₂), gTerm q :=
              Finset.sum_le_sum_of_subset_of_nonneg hΨ_sub (fun q _ _ => by
                simp only [gTerm]
                refine mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => hω _))
                  (Finset.prod_nonneg (fun _ _ => hω _))) ?_
                split_ifs
                · exact mul_nonneg (Finset.prod_nonneg (fun _ _ => hω _))
                    (Finset.prod_nonneg (fun _ _ => hω _))
                · rfl)
        _ = ∑ v₁ ∈ NoS₁, ∑ v₂ ∈ NoS₂,
              (∏ k : Fin (m - l₁), ω (v₁ k)) * (∏ k : Fin (m - l₂), ω (v₂ k)) *
                (∑ u₁ ∈ Inj₁, ∑ u₂ ∈ Inj₂,
                  if (∑ k : Fin l₁, u₁ k) - (∑ k : Fin l₂, u₂ k) ∈
                      Γ.image (· + ((∑ k : Fin (m - l₂), v₂ k) - (∑ k : Fin (m - l₁), v₁ k))) then
                    (∏ k : Fin l₁, ω (u₁ k)) * (∏ k : Fin l₂, ω (u₂ k)) else 0) := by
              simp only [gTerm, Finset.sum_product, ← Finset.mul_sum]
    -- Apply inj_pairs_bound and supE to inner sum, then noSingles_sum_le to outer sums
    have hinner_bd : ∀ (v₁ : Fin (m - l₁) → DualGroup G) (v₂ : Fin (m - l₂) → DualGroup G),
        (∑ u₁ ∈ Inj₁, ∑ u₂ ∈ Inj₂,
          if (∑ k : Fin l₁, u₁ k) - (∑ k : Fin l₂, u₂ k) ∈
              Γ.image (· + ((∑ k : Fin (m - l₂), v₂ k) - (∑ k : Fin (m - l₁), v₁ k))) then
            (∏ k : Fin l₁, ω (u₁ k)) * (∏ k : Fin l₂, ω (u₂ k)) else 0) ≤
        ∑ i ∈ Finset.range (min l₁ l₂ + 1),
          ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
            W ^ (2 * i) * supE (l₁ - i) (l₂ - i) := by
      intro v₁ v₂
      set lam : DualGroup G := (∑ k : Fin (m - l₂), v₂ k) - (∑ k : Fin (m - l₁), v₁ k)
      refine le_trans (inj_pairs_bound Γ ω hω l₁ l₂ lam) ?_
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_ciSup (Set.finite_range (fun lam' : DualGroup G =>
        ESharp G (l₁ - i) (l₂ - i) ω (Γ.image (· + lam')))).bddAbove lam
    have hstep2 : (∑ v₁ ∈ NoS₁, ∑ v₂ ∈ NoS₂,
        (∏ k : Fin (m - l₁), ω (v₁ k)) * (∏ k : Fin (m - l₂), ω (v₂ k)) *
          (∑ u₁ ∈ Inj₁, ∑ u₂ ∈ Inj₂,
            if (∑ k : Fin l₁, u₁ k) - (∑ k : Fin l₂, u₂ k) ∈
                Γ.image (· + ((∑ k : Fin (m - l₂), v₂ k) - (∑ k : Fin (m - l₁), v₁ k))) then
              (∏ k : Fin l₁, ω (u₁ k)) * (∏ k : Fin l₂, ω (u₂ k)) else 0)) ≤
        (∑ v₁ ∈ NoS₁, ∏ k : Fin (m - l₁), ω (v₁ k)) *
        (∑ v₂ ∈ NoS₂, ∏ k : Fin (m - l₂), ω (v₂ k)) *
        (∑ i ∈ Finset.range (min l₁ l₂ + 1),
          ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
            W ^ (2 * i) * supE (l₁ - i) (l₂ - i)) := by
      calc _ ≤ ∑ v₁ ∈ NoS₁, ∑ v₂ ∈ NoS₂,
              (∏ k : Fin (m - l₁), ω (v₁ k)) * (∏ k : Fin (m - l₂), ω (v₂ k)) *
                (∑ i ∈ Finset.range (min l₁ l₂ + 1),
                  ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
                    W ^ (2 * i) * supE (l₁ - i) (l₂ - i)) :=
            Finset.sum_le_sum (fun v₁ _ => Finset.sum_le_sum (fun v₂ _ =>
              mul_le_mul_of_nonneg_left (hinner_bd v₁ v₂)
                (mul_nonneg (Finset.prod_nonneg (fun _ _ => hω _))
                  (Finset.prod_nonneg (fun _ _ => hω _)))))
        _ = (∑ v₁ ∈ NoS₁, ∏ k : Fin (m - l₁), ω (v₁ k)) *
            (∑ v₂ ∈ NoS₂, ∏ k : Fin (m - l₂), ω (v₂ k)) *
            (∑ i ∈ Finset.range (min l₁ l₂ + 1),
              ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
                W ^ (2 * i) * supE (l₁ - i) (l₂ - i)) := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
    have hG1 := noSingles_sum_le (m - l₁) ω hω
    have hG2 := noSingles_sum_le (m - l₂) ω hω
    have hG1_nn : 0 ≤ ∑ v₁ ∈ NoS₁, ∏ k : Fin (m - l₁), ω (v₁ k) :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hω _))
    have hG2_nn : 0 ≤ ∑ v₂ ∈ NoS₂, ∏ k : Fin (m - l₂), ω (v₂ k) :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hω _))
    have hsum_i_nn : 0 ≤ ∑ i ∈ Finset.range (min l₁ l₂ + 1),
        ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
          W ^ (2 * i) * supE (l₁ - i) (l₂ - i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hsupE_nn _ _))
    exact le_trans hsplit_le (le_trans hstep2
      (mul_le_mul_of_nonneg_right (mul_le_mul hG1 hG2 hG2_nn (by positivity)) hsum_i_nn))
  -- Step 2: Sum over all (I₁, I₂) grouped by (l₁, l₂)
  have hE2m_le : E2m G m ω Γ ≤
      (Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m) *
        ∑ l₁ ∈ Finset.range (m + 1), ∑ l₂ ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (min l₁ l₂ + 1),
            (α ^ (m - l₁) * α ^ (m - l₂) /
              ((Nat.factorial i : ℝ) *
                Real.sqrt (Nat.factorial (m - l₁) : ℝ) *
                Real.sqrt (Nat.factorial (m - l₂) : ℝ))) *
            W ^ (-(((l₁ - i) + (l₂ - i) : ℕ) : ℤ)) *
            supE (l₁ - i) (l₂ - i) := by
    have hdecomp : E2m G m ω Γ =
        ∑ l₁ ∈ Finset.range (m + 1), ∑ l₂ ∈ Finset.range (m + 1),
          ∑ I₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₁,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₂,
              ∑ γ ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₁),
                ∑ γ' ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₂),
                  if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
                    (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0 := by
      unfold E2m
      rw [← Finset.sum_fiberwise_of_maps_to (g := sIdx) (t := (Finset.univ : Finset (Finset (Fin m))))
        (fun _ _ => Finset.mem_univ _)]
      have hpart_I : ∀ (f : Finset (Fin m) → ℝ),
          (∑ I : Finset (Fin m), f I) =
          ∑ l ∈ Finset.range (m + 1), ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard l, f I := by
        intro f
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
          (fun I _ => Finset.mem_range.mpr (by
            have hle : I.card ≤ m := by
              calc I.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ I)
                _ = m := by simp
            omega))]
        refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr (by
          ext I; simp [Finset.mem_powersetCard]) (fun _ _ => rfl))
      rw [hpart_I]
      refine Finset.sum_congr rfl (fun l₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun I₁ _ => ?_)
      have hinner : ∀ γ ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₁),
          (∑ γ' : Fin m → DualGroup G,
            if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
              (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0) =
          ∑ l₂ ∈ Finset.range (m + 1), ∑ I₂ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₂,
            ∑ γ' ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₂),
              if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
                (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0 := by
        intro γ _
        rw [← Finset.sum_fiberwise_of_maps_to (g := sIdx) (t := (Finset.univ : Finset (Finset (Fin m))))
          (fun _ _ => Finset.mem_univ _), hpart_I]
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l₂ _ => ?_)
      rw [Finset.sum_comm]
    rw [hdecomp, Finset.mul_sum]
    refine Finset.sum_le_sum (fun l₁ hl₁ => ?_)
    have hl₁m : l₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun l₂ hl₂ => ?_)
    have hl₂m : l₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
    calc (∑ I₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₁,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₂,
              ∑ γ ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₁),
                ∑ γ' ∈ (Finset.univ : Finset (Fin m → DualGroup G)).filter (fun u => sIdx u = I₂),
                  if (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ Γ then
                    (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) else 0)
        ≤ ∑ I₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₁,
            ∑ I₂ ∈ (Finset.univ : Finset (Fin m)).powersetCard l₂,
              ((Nat.factorial (m - l₁) : ℝ) * α ^ (m - l₁) /
                Real.sqrt (Nat.factorial (m - l₁) : ℝ) * W ^ (m - l₁)) *
              ((Nat.factorial (m - l₂) : ℝ) * α ^ (m - l₂) /
                Real.sqrt (Nat.factorial (m - l₂) : ℝ) * W ^ (m - l₂)) *
              ∑ i ∈ Finset.range (min l₁ l₂ + 1),
                ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
                  W ^ (2 * i) * supE (l₁ - i) (l₂ - i) := by
          refine Finset.sum_le_sum (fun I₁ hI₁ => Finset.sum_le_sum (fun I₂ hI₂ => ?_))
          have h1c := (Finset.mem_powersetCard.mp hI₁).2
          have h2c := (Finset.mem_powersetCard.mp hI₂).2
          simpa only [h1c, h2c] using hfiber_bound I₁ I₂
      _ = (Nat.choose m l₁ : ℝ) * (Nat.choose m l₂ : ℝ) *
            (((Nat.factorial (m - l₁) : ℝ) * α ^ (m - l₁) /
              Real.sqrt (Nat.factorial (m - l₁) : ℝ) * W ^ (m - l₁)) *
            ((Nat.factorial (m - l₂) : ℝ) * α ^ (m - l₂) /
              Real.sqrt (Nat.factorial (m - l₂) : ℝ) * W ^ (m - l₂)) *
            ∑ i ∈ Finset.range (min l₁ l₂ + 1),
              ((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
                W ^ (2 * i) * supE (l₁ - i) (l₂ - i)) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ = (Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m) *
            ∑ i ∈ Finset.range (min l₁ l₂ + 1),
              (α ^ (m - l₁) * α ^ (m - l₂) /
                ((Nat.factorial i : ℝ) *
                  Real.sqrt (Nat.factorial (m - l₁) : ℝ) *
                  Real.sqrt (Nat.factorial (m - l₂) : ℝ))) *
              W ^ (-(((l₁ - i) + (l₂ - i) : ℕ) : ℤ)) *
              supE (l₁ - i) (l₂ - i) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi_le : i ≤ min l₁ l₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hi1 : i ≤ l₁ := le_trans hi_le (min_le_left _ _)
          have hi2 : i ≤ l₂ := le_trans hi_le (min_le_right _ _)
          have hc1 : (Nat.choose m l₁ : ℝ) * (Nat.factorial l₁ : ℝ) * (Nat.factorial (m - l₁) : ℝ) =
              (Nat.factorial m : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl₁m
          have hc2 : (Nat.choose m l₂ : ℝ) * (Nat.factorial l₂ : ℝ) * (Nat.factorial (m - l₂) : ℝ) =
              (Nat.factorial m : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl₂m
          have hWpow : W ^ (m - l₁) * W ^ (m - l₂) * W ^ (2 * i) =
              W ^ (2 * m) * W ^ (-(((l₁ - i) + (l₂ - i) : ℕ) : ℤ)) := by
            rw [← pow_add, ← pow_add, zpow_neg, zpow_natCast]
            have hexp : (m - l₁) + (m - l₂) + 2 * i + ((l₁ - i) + (l₂ - i)) = 2 * m := by omega
            have hne : W ^ ((l₁ - i) + (l₂ - i)) ≠ 0 := pow_ne_zero _ hW_pos.ne'
            rw [eq_mul_inv_iff_mul_eq₀ hne, ← pow_add, hexp]
          have hfi_ne : (Nat.factorial i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos i)).ne'
          have hsq1_ne : Real.sqrt (Nat.factorial (m - l₁) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
          have hsq2_ne : Real.sqrt (Nat.factorial (m - l₂) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
          have hleft : (Nat.choose m l₁ : ℝ) * (Nat.choose m l₂ : ℝ) *
              (((Nat.factorial (m - l₁) : ℝ) * α ^ (m - l₁) /
                Real.sqrt (Nat.factorial (m - l₁) : ℝ) * W ^ (m - l₁)) *
              ((Nat.factorial (m - l₂) : ℝ) * α ^ (m - l₂) /
                Real.sqrt (Nat.factorial (m - l₂) : ℝ) * W ^ (m - l₂)) *
              (((Nat.factorial l₁ : ℝ) * (Nat.factorial l₂ : ℝ) / (Nat.factorial i : ℝ)) *
                W ^ (2 * i) * supE (l₁ - i) (l₂ - i))) =
              ((Nat.choose m l₁ : ℝ) * (Nat.factorial l₁ : ℝ) * (Nat.factorial (m - l₁) : ℝ)) *
              ((Nat.choose m l₂ : ℝ) * (Nat.factorial l₂ : ℝ) * (Nat.factorial (m - l₂) : ℝ)) *
              (W ^ (m - l₁) * W ^ (m - l₂) * W ^ (2 * i)) *
              (α ^ (m - l₁) * α ^ (m - l₂) /
                ((Nat.factorial i : ℝ) * Real.sqrt (Nat.factorial (m - l₁) : ℝ) *
                  Real.sqrt (Nat.factorial (m - l₂) : ℝ))) *
              supE (l₁ - i) (l₂ - i) := by
            field_simp [hfi_ne, hsq1_ne, hsq2_ne]
          rw [hleft, hc1, hc2, hWpow]
          ring
  -- Step 3: Reindex (l₁, l₂, i) ↦ (t₁ = l₁ - i, t₂ = l₂ - i, i) and apply claim_12_inner_cs
  have hreindex : (∑ l₁ ∈ Finset.range (m + 1), ∑ l₂ ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (min l₁ l₂ + 1),
          (α ^ (m - l₁) * α ^ (m - l₂) /
            ((Nat.factorial i : ℝ) *
              Real.sqrt (Nat.factorial (m - l₁) : ℝ) *
              Real.sqrt (Nat.factorial (m - l₂) : ℝ))) *
          W ^ (-(((l₁ - i) + (l₂ - i) : ℕ) : ℤ)) *
          supE (l₁ - i) (l₂ - i)) =
      ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
        W ^ (-((t₁ + t₂ : ℕ) : ℤ)) * supE t₁ t₂ *
          ∑ i ∈ Finset.range (min (m - t₁) (m - t₂) + 1),
            α ^ (m - t₁ - i) * α ^ (m - t₂ - i) /
              ((Nat.factorial i : ℝ) *
                Real.sqrt (Nat.factorial (m - t₁ - i) : ℝ) *
                Real.sqrt (Nat.factorial (m - t₂ - i) : ℝ)) := by
    let S₁ : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).filter
        (fun x => x.2.2 ≤ x.1 ∧ x.2.2 ≤ x.2.1)
    let S₂ : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).filter
        (fun y => y.1 + y.2.2 ≤ m ∧ y.2.1 + y.2.2 ≤ m)
    have hL : (∑ l₁ ∈ Finset.range (m + 1), ∑ l₂ ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (min l₁ l₂ + 1),
          (α ^ (m - l₁) * α ^ (m - l₂) /
            ((Nat.factorial i : ℝ) *
              Real.sqrt (Nat.factorial (m - l₁) : ℝ) *
              Real.sqrt (Nat.factorial (m - l₂) : ℝ))) *
          W ^ (-(((l₁ - i) + (l₂ - i) : ℕ) : ℤ)) *
          supE (l₁ - i) (l₂ - i)) =
        ∑ x ∈ S₁,
          (α ^ (m - x.1) * α ^ (m - x.2.1) /
            ((Nat.factorial x.2.2 : ℝ) *
              Real.sqrt (Nat.factorial (m - x.1) : ℝ) *
              Real.sqrt (Nat.factorial (m - x.2.1) : ℝ))) *
          W ^ (-(((x.1 - x.2.2) + (x.2.1 - x.2.2) : ℕ) : ℤ)) *
          supE (x.1 - x.2.2) (x.2.1 - x.2.2) := by
      rw [Finset.sum_filter]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl (fun l₁ hl₁ => Finset.sum_congr rfl (fun l₂ hl₂ => ?_))
      have hl₁m : l₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
      have hl₂m : l₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    have hR : (∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
        W ^ (-((t₁ + t₂ : ℕ) : ℤ)) * supE t₁ t₂ *
          ∑ i ∈ Finset.range (min (m - t₁) (m - t₂) + 1),
            α ^ (m - t₁ - i) * α ^ (m - t₂ - i) /
              ((Nat.factorial i : ℝ) *
                Real.sqrt (Nat.factorial (m - t₁ - i) : ℝ) *
                Real.sqrt (Nat.factorial (m - t₂ - i) : ℝ))) =
        ∑ y ∈ S₂,
          (α ^ (m - y.1 - y.2.2) * α ^ (m - y.2.1 - y.2.2) /
            ((Nat.factorial y.2.2 : ℝ) *
              Real.sqrt (Nat.factorial (m - y.1 - y.2.2) : ℝ) *
              Real.sqrt (Nat.factorial (m - y.2.1 - y.2.2) : ℝ))) *
          W ^ (-((y.1 + y.2.1 : ℕ) : ℤ)) *
          supE y.1 y.2.1 := by
      rw [Finset.sum_filter]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl (fun t₁ ht₁ => Finset.sum_congr rfl (fun t₂ ht₂ => ?_))
      have ht₁m : t₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
      have ht₂m : t₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun i _ => by ring)
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => (x.1 - x.2.2, (x.2.1 - x.2.2, x.2.2))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
      have h1 : x₁.1 - x₁.2.2 = x₂.1 - x₂.2.2 := congrArg Prod.fst heq
      have h2 : x₁.2.1 - x₁.2.2 = x₂.2.1 - x₂.2.2 := congrArg (fun p => p.2.1) heq
      have h3 : x₁.2.2 = x₂.2.2 := congrArg (fun p => p.2.2) heq
      exact Prod.ext (by omega) (Prod.ext (by omega) h3)
    · rintro ⟨t₁, t₂, i⟩ hy
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy ⊢
      refine ⟨(t₁ + i, (t₂ + i, i)), ?_, ?_⟩
      · dsimp only; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · dsimp only; simp
    · intro x hx
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      have h1 : m - (x.1 - x.2.2) - x.2.2 = m - x.1 := by omega
      have h2 : m - (x.2.1 - x.2.2) - x.2.2 = m - x.2.1 := by omega
      rw [h1, h2]
  -- Combine Step 2, Step 3, and claim_12_inner_cs
  calc E2m G m ω Γ
      ≤ (Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m) *
          ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
            W ^ (-((t₁ + t₂ : ℕ) : ℤ)) * supE t₁ t₂ *
              ∑ i ∈ Finset.range (min (m - t₁) (m - t₂) + 1),
                α ^ (m - t₁ - i) * α ^ (m - t₂ - i) /
                  ((Nat.factorial i : ℝ) *
                    Real.sqrt (Nat.factorial (m - t₁ - i) : ℝ) *
                    Real.sqrt (Nat.factorial (m - t₂ - i) : ℝ)) := by
        rw [← hreindex]; exact hE2m_le
    _ ≤ (Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m) *
          ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
            W ^ (-((t₁ + t₂ : ℕ) : ℤ)) * supE t₁ t₂ *
              ((2 : ℝ) ^ (4 * m) /
                Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => ?_))
        have ht₁m : t₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
        have ht₂m : t₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)
        exact mul_le_mul_of_nonneg_left (claim_12_inner_cs m t₁ t₂ ht₁m ht₂m)
          (mul_nonneg (zpow_nonneg hW_pos.le _) (hsupE_nn t₁ t₂))
    _ = (2 : ℝ) ^ (4 * m) * ((Nat.factorial m : ℝ) ^ 2) * W ^ (2 * m) *
          ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
            (W ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
              Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ))) *
              supE t₁ t₂ := by
        rw [show (2 : ℝ) ^ (4 * m) * (Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m) =
              (Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m) * (2 : ℝ) ^ (4 * m) by ring,
            mul_assoc ((Nat.factorial m : ℝ) ^ 2 * W ^ (2 * m))]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t₂ _ => by ring)


-- ============================================================
-- Proof of claim_13 (Theorem 3.1: hereditary additive energy vs covering)
-- ============================================================

private lemma spanSigned_mono {G : Type*} [AddCommGroup G]
    {S T : Finset (DualGroup G)} (hST : S ⊆ T) :
    spanSigned S ⊆ spanSigned T := by
  intro x hx
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun l => if l ∈ S then c l else 0, ?_, ?_⟩
  · intro l _
    dsimp only
    split_ifs with hl
    · exact hc l hl
    · exact Or.inr (Or.inl rfl)
  · rw [← Finset.sum_subset hST (fun l _ hl => by simp [hl])]
    refine Finset.sum_congr rfl (fun l hl => by simp [hl])

private lemma spanSigned_neg {G : Type*} [AddCommGroup G]
    {S : Finset (DualGroup G)} {u : DualGroup G} (hu : u ∈ spanSigned S) :
    -u ∈ spanSigned S := by
  rcases hu with ⟨c, hc, rfl⟩
  refine ⟨fun l => -c l, fun l hl => ?_, ?_⟩
  · rcases hc l hl with h | h | h <;> simp [h]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => by rw [neg_smul])

private lemma spanSigned_add_step_minus {G : Type*} [AddCommGroup G]
    (S : Finset (DualGroup G)) (x : DualGroup G)
    (k₀ : ℕ) (hk₀_not : (2 ^ k₀ : ℕ) • x ∉ S)
    (hk₀_min : ∀ r < k₀, (2 ^ r : ℕ) • x ∈ S)
    (u : DualGroup G) (hu : u ∈ spanSigned S) :
    u + (-1 : ℤ) • x ∈ spanSigned (insert ((2 ^ k₀ : ℕ) • x) S) := by
  let xk : ℕ → DualGroup G := fun k => (2 ^ k : ℕ) • x
  have hk₀_not' : xk k₀ ∉ S := hk₀_not
  rcases hu with ⟨c, hc, rfl⟩
  let P : ℕ → Prop := fun k => xk k ∉ S ∨ c (xk k) ≠ (-1 : ℤ) ∨ ∃ i < k, xk i = xk k
  have hP_ex : ∃ k, P k := ⟨k₀, Or.inl hk₀_not⟩
  let k : ℕ := Nat.find hP_ex
  have hk_spec : P k := Nat.find_spec hP_ex
  have hk_lt : ∀ r < k, xk r ∈ S ∧ c (xk r) = (-1 : ℤ) ∧ ∀ i < r, xk i ≠ xk r := by
    intro r hr
    have hnr := Nat.find_min hP_ex hr
    simp only [P, not_or, not_not, not_exists, not_and] at hnr
    exact ⟨hnr.1, hnr.2.1, hnr.2.2⟩
  have hinj : Set.InjOn xk (Finset.range k : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim ((hk_lt b hb).2.2 a hlt hab)
    · rfl
    · exact False.elim ((hk_lt a ha).2.2 b hgt hab.symm)
  let T : Finset (DualGroup G) := (Finset.range k).image xk
  have hT_sub : T ⊆ S := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    exact (hk_lt r (Finset.mem_range.mp hr)).1
  have hT_sum : (∑ a ∈ T, c a • a) + (-1 : ℤ) • x = (-1 : ℤ) • xk k := by
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    have h1 : (∑ r ∈ Finset.range k, c (xk r) • xk r) = ∑ r ∈ Finset.range k, (-1 : ℤ) • xk r :=
      Finset.sum_congr rfl (fun r hr => by rw [(hk_lt r (Finset.mem_range.mp hr)).2.1])
    rw [h1]
    have hgeom : ∀ n : ℕ, (∑ r ∈ Finset.range n, (-1 : ℤ) • xk r) + (-1 : ℤ) • x = (-1 : ℤ) • xk n := by
      intro n
      induction n with
      | zero => simp [xk]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : (-1 : ℤ) • xk m + (-1 : ℤ) • xk m = (-1 : ℤ) • xk (m + 1) := by
          simp only [xk, neg_smul, one_smul, pow_succ, mul_two, add_nsmul, neg_add]
        calc (∑ r ∈ Finset.range m, (-1 : ℤ) • xk r) + (-1 : ℤ) • xk m + (-1 : ℤ) • x
            = ((∑ r ∈ Finset.range m, (-1 : ℤ) • xk r) + (-1 : ℤ) • x) + (-1 : ℤ) • xk m := by abel
          _ = (-1 : ℤ) • xk m + (-1 : ℤ) • xk m := by rw [ih]
          _ = (-1 : ℤ) • xk (m + 1) := hstep
    exact hgeom k
  have hS_split : (∑ a ∈ S, c a • a) = (∑ a ∈ S \ T, c a • a) + (∑ a ∈ T, c a • a) :=
    (Finset.sum_sdiff hT_sub).symm
  have hcase_notS : xk k ∉ S →
      (∑ a ∈ S, c a • a) + (-1 : ℤ) • x ∈ spanSigned (insert (xk k₀) S) := by
    intro hnotS
    have hk_eq : k = k₀ := by
      have h1 : k ≤ k₀ := Nat.find_min' hP_ex (Or.inl hk₀_not)
      have h2 : k₀ ≤ k := by by_contra hlt; exact hnotS (hk₀_min k (not_le.mp hlt))
      omega
    have hT_sum' : (∑ a ∈ T, c a • a) + (-1 : ℤ) • x = (-1 : ℤ) • xk k₀ := by
      simpa [hk_eq] using hT_sum
    refine ⟨fun a => if a = xk k₀ then -1 else if a ∈ T then 0 else c a, ?_, ?_⟩
    · intro a ha
      dsimp only
      split_ifs with h1 h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact hc a ((Finset.mem_insert.mp ha).resolve_left h1)
    · rw [Finset.sum_insert hk₀_not']
      dsimp only
      rw [if_pos rfl]
      conv_rhs => rw [← Finset.sum_sdiff hT_sub]
      have hT0 : (∑ a ∈ T, (if a = xk k₀ then (-1 : ℤ) else if a ∈ T then 0 else c a) • a) = 0 :=
        Finset.sum_eq_zero (fun a ha => by
          have hne : a ≠ xk k₀ := fun h => hk₀_not' (h ▸ hT_sub ha)
          simp [hne, ha])
      have hST : (∑ a ∈ S \ T, (if a = xk k₀ then (-1 : ℤ) else if a ∈ T then 0 else c a) • a) =
          ∑ a ∈ S \ T, c a • a :=
        Finset.sum_congr rfl (fun a ha => by
          have hne : a ≠ xk k₀ := fun h => hk₀_not' (h ▸ (Finset.mem_sdiff.mp ha).1)
          simp [hne, (Finset.mem_sdiff.mp ha).2])
      rw [hT0, hST, add_zero, hS_split, ← hT_sum']; abel
  rcases hk_spec with hnotS | hneS | ⟨i, hi, heq_i⟩
  · exact hcase_notS hnotS
  · by_cases hmemT : xk k ∈ T
    · obtain ⟨i, hi, heq_i⟩ := Finset.mem_image.mp hmemT
      exact False.elim (hneS (heq_i ▸ (hk_lt i (Finset.mem_range.mp hi)).2.1))
    · by_cases hkS : xk k ∈ S
      · have hc_val : c (xk k) + (-1 : ℤ) = -1 ∨ c (xk k) + (-1 : ℤ) = 0 ∨ c (xk k) + (-1 : ℤ) = 1 := by
          rcases hc (xk k) hkS with h1 | h0 | h2
          · exact False.elim (hneS h1)
          · rw [h0]; exact Or.inl rfl
          · rw [h2]; exact Or.inr (Or.inl rfl)
        refine ⟨fun a => if a = xk k then c (xk k) + (-1) else if a ∈ T ∨ a = xk k₀ then 0 else c a, ?_, ?_⟩
        · intro a ha
          dsimp only
          split_ifs with h1 h2
          · exact hc_val
          · exact Or.inr (Or.inl rfl)
          · push Not at h2
            exact hc a ((Finset.mem_insert.mp ha).resolve_left h2.2)
        · have hne0 : xk k₀ ≠ xk k := fun h => hk₀_not' (h ▸ hkS)
          rw [Finset.sum_insert hk₀_not']
          dsimp only
          rw [if_neg hne0, if_pos (Or.inr rfl), zero_zsmul, zero_add]
          conv_rhs => rw [← Finset.sum_sdiff hT_sub]
          have hT0 : (∑ a ∈ T, (if a = xk k then c (xk k) + (-1 : ℤ) else if a ∈ T ∨ a = xk k₀ then 0 else c a) • a) = 0 :=
            Finset.sum_eq_zero (fun a ha => by
              have hne : a ≠ xk k := fun h => hmemT (h ▸ ha)
              simp [hne, ha])
          rw [hT0, add_zero]
          have hmemST : xk k ∈ S \ T := Finset.mem_sdiff.mpr ⟨hkS, hmemT⟩
          conv_rhs => rw [← Finset.add_sum_erase (S \ T) _ hmemST]
          rw [if_pos rfl]
          have herase : (∑ a ∈ (S \ T).erase (xk k),
              (if a = xk k then c (xk k) + (-1 : ℤ) else if a ∈ T ∨ a = xk k₀ then 0 else c a) • a) =
              ∑ a ∈ (S \ T).erase (xk k), c a • a :=
            Finset.sum_congr rfl (fun a ha => by
              have hne1 : a ≠ xk k := (Finset.mem_erase.mp ha).1
              have haST := Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2
              have hne2 : a ≠ xk k₀ := fun h => hk₀_not' (h ▸ haST.1)
              simp [hne1, haST.2, hne2])
          rw [herase, hS_split, ← Finset.add_sum_erase (S \ T) (fun a => c a • a) hmemST, add_zsmul]
          calc c (xk k) • xk k + (∑ a ∈ (S \ T).erase (xk k), c a • a) + (∑ a ∈ T, c a • a) + (-1 : ℤ) • x
              = c (xk k) • xk k + ((∑ a ∈ T, c a • a) + (-1 : ℤ) • x) + ∑ a ∈ (S \ T).erase (xk k), c a • a := by abel
            _ = c (xk k) • xk k + (-1 : ℤ) • xk k + ∑ a ∈ (S \ T).erase (xk k), c a • a := by rw [hT_sum]
      · exact hcase_notS hkS
  · have hxiT : xk i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hxiS : xk i ∈ S := hT_sub hxiT
    have hne0 : xk k₀ ≠ xk i := fun h => hk₀_not' (h ▸ hxiS)
    refine ⟨fun a => if a = xk i then -1 else if a ∈ T ∨ a = xk k₀ then 0 else c a, ?_, ?_⟩
    · intro a ha
      dsimp only
      split_ifs with h1 h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · push Not at h2
        exact hc a ((Finset.mem_insert.mp ha).resolve_left h2.2)
    · rw [Finset.sum_insert hk₀_not']
      dsimp only
      rw [if_neg hne0, if_pos (Or.inr rfl), zero_zsmul, zero_add]
      conv_rhs => rw [← Finset.sum_sdiff hT_sub]
      have hT_val : (∑ a ∈ T, (if a = xk i then (-1 : ℤ) else if a ∈ T ∨ a = xk k₀ then 0 else c a) • a) =
          (-1 : ℤ) • xk i := by
        rw [← Finset.add_sum_erase T _ hxiT]
        rw [if_pos rfl]
        have hz : (∑ a ∈ T.erase (xk i),
            (if a = xk i then (-1 : ℤ) else if a ∈ T ∨ a = xk k₀ then 0 else c a) • a) = 0 :=
          Finset.sum_eq_zero (fun a ha => by simp [(Finset.mem_erase.mp ha).1, Finset.mem_of_mem_erase ha])
        rw [hz, add_zero]
      have hST_val : (∑ a ∈ S \ T, (if a = xk i then (-1 : ℤ) else if a ∈ T ∨ a = xk k₀ then 0 else c a) • a) =
          ∑ a ∈ S \ T, c a • a :=
        Finset.sum_congr rfl (fun a ha => by
          have haST := Finset.mem_sdiff.mp ha
          have hne1 : a ≠ xk i := fun h => haST.2 (h ▸ hxiT)
          have hne2 : a ≠ xk k₀ := fun h => hk₀_not' (h ▸ haST.1)
          simp [hne1, haST.2, hne2])
      rw [hT_val, hST_val, heq_i, hS_split, ← hT_sum]; abel

private lemma spanSigned_add_step {G : Type*} [AddCommGroup G]
    (S : Finset (DualGroup G)) (x : DualGroup G) :
    ∃ S' : Finset (DualGroup G), S ⊆ S' ∧ S'.card ≤ S.card + 1 ∧
      ∀ u ∈ spanSigned S, ∀ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) →
        u + s • x ∈ spanSigned S' := by
  let xk : ℕ → DualGroup G := fun k => (2 ^ k : ℕ) • x
  by_cases hex : ∃ k : ℕ, xk k ∉ S
  · let k₀ : ℕ := Nat.find hex
    have hk₀_not : xk k₀ ∉ S := Nat.find_spec hex
    have hk₀_min : ∀ r < k₀, xk r ∈ S := fun r hr => by
      by_contra hnot; exact Nat.find_min hex hr hnot
    refine ⟨insert (xk k₀) S, Finset.subset_insert _ _, by
      rw [Finset.card_insert_of_notMem hk₀_not], ?_⟩
    intro u hu s hs
    rcases hs with rfl | rfl | rfl
    · exact spanSigned_add_step_minus S x k₀ hk₀_not hk₀_min u hu
    · simpa using spanSigned_mono (Finset.subset_insert (xk k₀) S) hu
    · have h1 := spanSigned_neg (spanSigned_add_step_minus S x k₀ hk₀_not hk₀_min (-u) (spanSigned_neg hu))
      have heq : -((-u) + (-1 : ℤ) • x) = u + (1 : ℤ) • x := by
        simp only [neg_add, neg_neg, one_smul, neg_smul, neg_neg]
      rwa [heq] at h1
  · push Not at hex
    refine ⟨S, Finset.Subset.refl S, Nat.le_succ _, ?_⟩
    have hstep_minus : ∀ u ∈ spanSigned S, u + (-1 : ℤ) • x ∈ spanSigned S := by
      intro u hu
      rcases hu with ⟨c, hc, rfl⟩
      let P : ℕ → Prop := fun k => c (xk k) ≠ (-1 : ℤ) ∨ ∃ i < k, xk i = xk k
      have hP_ex : ∃ k, P k := by
        let f : Fin (S.card + 1) → S := fun j => ⟨xk j.val, hex j.val⟩
        have hlt : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by
          rw [Fintype.card_coe, Fintype.card_fin]; omega
        obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
        have heq : xk a.val = xk b.val := congrArg Subtype.val hfab
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
        · exact ⟨b.val, Or.inr ⟨a.val, hlt', heq⟩⟩
        · exact ⟨a.val, Or.inr ⟨b.val, hgt', heq.symm⟩⟩
      let k : ℕ := Nat.find hP_ex
      have hk_spec : P k := Nat.find_spec hP_ex
      have hk_lt : ∀ r < k, c (xk r) = (-1 : ℤ) ∧ ∀ i < r, xk i ≠ xk r := by
        intro r hr
        have hnr := Nat.find_min hP_ex hr
        simp only [P, not_or, not_not, not_exists, not_and] at hnr
        exact ⟨hnr.1, hnr.2⟩
      have hinj : Set.InjOn xk (Finset.range k : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact False.elim ((hk_lt b hb).2 a hlt hab)
        · rfl
        · exact False.elim ((hk_lt a ha).2 b hgt hab.symm)
      let T : Finset (DualGroup G) := (Finset.range k).image xk
      have hT_sub : T ⊆ S := by
        intro y hy
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
        exact hex r
      have hT_sum : (∑ a ∈ T, c a • a) + (-1 : ℤ) • x = (-1 : ℤ) • xk k := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        have h1 : (∑ r ∈ Finset.range k, c (xk r) • xk r) = ∑ r ∈ Finset.range k, (-1 : ℤ) • xk r :=
          Finset.sum_congr rfl (fun r hr => by rw [(hk_lt r (Finset.mem_range.mp hr)).1])
        rw [h1]
        have hgeom : ∀ n : ℕ, (∑ r ∈ Finset.range n, (-1 : ℤ) • xk r) + (-1 : ℤ) • x = (-1 : ℤ) • xk n := by
          intro n
          induction n with
          | zero => simp [xk]
          | succ m ih =>
            rw [Finset.sum_range_succ]
            have hstep : (-1 : ℤ) • xk m + (-1 : ℤ) • xk m = (-1 : ℤ) • xk (m + 1) := by
              simp only [xk, neg_smul, one_smul, pow_succ, mul_two, add_nsmul, neg_add]
            calc (∑ r ∈ Finset.range m, (-1 : ℤ) • xk r) + (-1 : ℤ) • xk m + (-1 : ℤ) • x
                = ((∑ r ∈ Finset.range m, (-1 : ℤ) • xk r) + (-1 : ℤ) • x) + (-1 : ℤ) • xk m := by abel
              _ = (-1 : ℤ) • xk m + (-1 : ℤ) • xk m := by rw [ih]
              _ = (-1 : ℤ) • xk (m + 1) := hstep
        exact hgeom k
      have hS_split : (∑ a ∈ S, c a • a) = (∑ a ∈ S \ T, c a • a) + (∑ a ∈ T, c a • a) :=
        (Finset.sum_sdiff hT_sub).symm
      rcases hk_spec with hneS | ⟨i, hi, heq_i⟩
      · have hmemT : xk k ∉ T := by
          intro hm
          obtain ⟨i, hi, heq_i⟩ := Finset.mem_image.mp hm
          exact hneS (heq_i ▸ (hk_lt i (Finset.mem_range.mp hi)).1)
        have hc_val : c (xk k) + (-1 : ℤ) = -1 ∨ c (xk k) + (-1 : ℤ) = 0 ∨ c (xk k) + (-1 : ℤ) = 1 := by
          rcases hc (xk k) (hex k) with h1 | h0 | h2
          · exact False.elim (hneS h1)
          · rw [h0]; exact Or.inl rfl
          · rw [h2]; exact Or.inr (Or.inl rfl)
        refine ⟨fun a => if a = xk k then c (xk k) + (-1) else if a ∈ T then 0 else c a, ?_, ?_⟩
        · intro a ha; dsimp only; split_ifs with h1 h2
          · exact hc_val
          · exact Or.inr (Or.inl rfl)
          · exact hc a ha
        · conv_rhs => rw [← Finset.sum_sdiff hT_sub]
          dsimp only
          have hT0 : (∑ a ∈ T, (if a = xk k then c (xk k) + (-1 : ℤ) else if a ∈ T then 0 else c a) • a) = 0 :=
            Finset.sum_eq_zero (fun a ha => by simp [show a ≠ xk k from fun h => hmemT (h ▸ ha), ha])
          rw [hT0, add_zero]
          have hmemST : xk k ∈ S \ T := Finset.mem_sdiff.mpr ⟨hex k, hmemT⟩
          conv_rhs => rw [← Finset.add_sum_erase (S \ T) _ hmemST]
          rw [if_pos rfl]
          have herase : (∑ a ∈ (S \ T).erase (xk k),
              (if a = xk k then c (xk k) + (-1 : ℤ) else if a ∈ T then 0 else c a) • a) =
              ∑ a ∈ (S \ T).erase (xk k), c a • a :=
            Finset.sum_congr rfl (fun a ha => by
              simp [(Finset.mem_erase.mp ha).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).2])
          rw [herase, hS_split, ← Finset.add_sum_erase (S \ T) (fun a => c a • a) hmemST, add_zsmul]
          calc c (xk k) • xk k + (∑ a ∈ (S \ T).erase (xk k), c a • a) + (∑ a ∈ T, c a • a) + (-1 : ℤ) • x
              = c (xk k) • xk k + ((∑ a ∈ T, c a • a) + (-1 : ℤ) • x) + ∑ a ∈ (S \ T).erase (xk k), c a • a := by abel
            _ = c (xk k) • xk k + (-1 : ℤ) • xk k + ∑ a ∈ (S \ T).erase (xk k), c a • a := by rw [hT_sum]
      · have hxiT : xk i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        refine ⟨fun a => if a = xk i then -1 else if a ∈ T then 0 else c a, ?_, ?_⟩
        · intro a ha; dsimp only; split_ifs with h1 h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact hc a ha
        · conv_rhs => rw [← Finset.sum_sdiff hT_sub]
          dsimp only
          have hT_val : (∑ a ∈ T, (if a = xk i then (-1 : ℤ) else if a ∈ T then 0 else c a) • a) =
              (-1 : ℤ) • xk i := by
            rw [← Finset.add_sum_erase T _ hxiT]
            rw [if_pos rfl]
            have hz : (∑ a ∈ T.erase (xk i),
                (if a = xk i then (-1 : ℤ) else if a ∈ T then 0 else c a) • a) = 0 :=
              Finset.sum_eq_zero (fun a ha => by simp [(Finset.mem_erase.mp ha).1, Finset.mem_of_mem_erase ha])
            rw [hz, add_zero]
          have hST_val : (∑ a ∈ S \ T, (if a = xk i then (-1 : ℤ) else if a ∈ T then 0 else c a) • a) =
              ∑ a ∈ S \ T, c a • a :=
            Finset.sum_congr rfl (fun a ha => by
              have haST := Finset.mem_sdiff.mp ha
              simp [show a ≠ xk i from fun h => haST.2 (h ▸ hxiT), haST.2])
          rw [hT_val, hST_val, heq_i, hS_split, ← hT_sum]; abel
    intro u hu s hs
    rcases hs with rfl | rfl | rfl
    · exact hstep_minus u hu
    · simpa using hu
    · have h1 := spanSigned_neg (hstep_minus (-u) (spanSigned_neg hu))
      have heq : -((-u) + (-1 : ℤ) • x) = u + (1 : ℤ) • x := by
        simp only [neg_add, neg_neg, one_smul, neg_smul, neg_neg]
      rwa [heq] at h1

private lemma spanSigned_add_finset {G : Type*} [AddCommGroup G]
    (S L : Finset (DualGroup G)) :
    ∃ Λ : Finset (DualGroup G), S ⊆ Λ ∧ Λ.card ≤ S.card + L.card ∧
      ∀ u ∈ spanSigned S, ∀ v ∈ spanSigned L, u + v ∈ spanSigned Λ := by
  induction L using Finset.induction with
  | empty =>
    refine ⟨S, Finset.Subset.refl S, by simp, fun u hu v hv => ?_⟩
    rcases hv with ⟨_, _, rfl⟩
    simpa using hu
  | @insert a L ha ih =>
    obtain ⟨Λ₁, hSΛ₁, hcard₁, hsum₁⟩ := ih
    obtain ⟨Λ₂, hΛ₁Λ₂, hcard₂, hstep₂⟩ := spanSigned_add_step Λ₁ a
    refine ⟨Λ₂, Finset.Subset.trans hSΛ₁ hΛ₁Λ₂, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha]; omega
    · intro u hu v hv
      rcases hv with ⟨c, hc, rfl⟩
      rw [Finset.sum_insert ha]
      have hv' : (∑ l ∈ L, c l • l) ∈ spanSigned L :=
        ⟨c, fun l hl => hc l (Finset.mem_insert_of_mem hl), rfl⟩
      have hu1 : u + (∑ l ∈ L, c l • l) ∈ spanSigned Λ₁ := hsum₁ u hu _ hv'
      have hres := hstep₂ (u + ∑ l ∈ L, c l • l) hu1 (c a) (hc a (Finset.mem_insert_self a L))
      have heq : u + (c a • a + ∑ l ∈ L, c l • l) = (u + ∑ l ∈ L, c l • l) + c a • a := by abel
      rwa [heq]

private lemma isGammaDissociated_empty {G : Type*} [AddCommGroup G] (Γ : Finset (DualGroup G)) :
    IsGammaDissociated Γ ∅ := by
  intro k hk lam
  have hempty : (((∅ : Finset (DualGroup G)).powerset ×ˢ (∅ : Finset (DualGroup G)).powerset).filter
      (fun p => Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
        (∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) ∈ Γ.image (· + lam))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    have h1 : p.1 = ∅ := Finset.subset_empty.mp hp.1.1
    have h2 : p.2 = ∅ := Finset.subset_empty.mp hp.1.2
    rw [h1, h2, Finset.union_empty, Finset.card_empty] at hp
    omega
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

private lemma isGammaDissociated_subset {G : Type*} [AddCommGroup G]
    {Γ S T : Finset (DualGroup G)} (hST : S ⊆ T) (hT : IsGammaDissociated Γ T) :
    IsGammaDissociated Γ S := by
  intro k hk lam
  refine le_trans (Finset.card_le_card ?_) (hT k hk lam)
  intro p hp
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp ⊢
  exact ⟨⟨Finset.Subset.trans hp.1.1 hST, Finset.Subset.trans hp.1.2 hST⟩, hp.2⟩

private lemma isGammaDissociated_translate {G : Type*} [AddCommGroup G]
    (Γ T : Finset (DualGroup G)) (lam₀ : DualGroup G) :
    IsGammaDissociated (Γ.image (· + lam₀)) T ↔ IsGammaDissociated Γ T := by
  have him : ∀ lam : DualGroup G, (Γ.image (· + lam₀)).image (· + lam) = Γ.image (· + (lam₀ + lam)) := by
    intro lam; ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, by abel⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g + lam₀, ⟨g, hg, rfl⟩, by abel⟩
  constructor
  · intro h k hk lam
    have h1 := h k hk (lam - lam₀)
    rw [him] at h1
    have heq : lam₀ + (lam - lam₀) = lam := by abel
    rwa [heq] at h1
  · intro h k hk lam
    rw [him]
    exact h k hk (lam₀ + lam)

private noncomputable def gammaDim {G : Type*} [AddCommGroup G]
    (Γ T : Finset (DualGroup G)) : ℕ :=
  (T.powerset.filter (IsGammaDissociated Γ)).sup Finset.card

private lemma hasGammaDim_gammaDim {G : Type*} [AddCommGroup G]
    (Γ T : Finset (DualGroup G)) :
    HasGammaDim Γ T (gammaDim Γ T) := by
  let F := T.powerset.filter (IsGammaDissociated Γ)
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    isGammaDissociated_empty Γ⟩⟩
  constructor
  · obtain ⟨S₀, hS₀F, hS₀eq⟩ := Finset.exists_mem_eq_sup F hne Finset.card
    rw [Finset.mem_filter, Finset.mem_powerset] at hS₀F
    exact ⟨S₀, hS₀F.1, hS₀F.2, hS₀eq.symm⟩
  · intro S hST hSdiss
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hST, hSdiss⟩)

private lemma hasGammaDim_unique {G : Type*} [AddCommGroup G]
    {Γ T : Finset (DualGroup G)} {d₁ d₂ : ℕ}
    (h1 : HasGammaDim Γ T d₁) (h2 : HasGammaDim Γ T d₂) : d₁ = d₂ := by
  obtain ⟨S₁, hS₁sub, hS₁diss, hS₁c⟩ := h1.1
  obtain ⟨S₂, hS₂sub, hS₂diss, hS₂c⟩ := h2.1
  have hle1 : d₁ ≤ d₂ := hS₁c ▸ h2.2 S₁ hS₁sub hS₁diss
  have hle2 : d₂ ≤ d₁ := hS₂c ▸ h1.2 S₂ hS₂sub hS₂diss
  omega

private lemma gammaDim_empty {G : Type*} [AddCommGroup G] (Γ : Finset (DualGroup G)) :
    gammaDim Γ ∅ = 0 := by
  have h := hasGammaDim_gammaDim Γ ∅
  obtain ⟨S₀, hS₀sub, _, hS₀c⟩ := h.1
  rw [Finset.subset_empty.mp hS₀sub, Finset.card_empty] at hS₀c
  exact hS₀c.symm

private lemma gammaDim_le_card {G : Type*} [AddCommGroup G] (Γ T : Finset (DualGroup G)) :
    gammaDim Γ T ≤ T.card := by
  obtain ⟨S₀, hS₀sub, _, hS₀c⟩ := (hasGammaDim_gammaDim Γ T).1
  rw [← hS₀c]; exact Finset.card_le_card hS₀sub

private lemma gammaDim_mono {G : Type*} [AddCommGroup G]
    {Γ S T : Finset (DualGroup G)} (hST : S ⊆ T) :
    gammaDim Γ S ≤ gammaDim Γ T := by
  obtain ⟨S₀, hS₀sub, hS₀diss, hS₀c⟩ := (hasGammaDim_gammaDim Γ S).1
  rw [← hS₀c]
  exact (hasGammaDim_gammaDim Γ T).2 S₀ (Finset.Subset.trans hS₀sub hST) hS₀diss

private lemma gammaDim_insert_le {G : Type*} [AddCommGroup G]
    (Γ T : Finset (DualGroup G)) (γ : DualGroup G) :
    gammaDim Γ (insert γ T) ≤ gammaDim Γ T + 1 := by
  obtain ⟨S₀, hS₀sub, hS₀diss, hS₀c⟩ := (hasGammaDim_gammaDim Γ (insert γ T)).1
  have herase_sub : S₀.erase γ ⊆ T := by
    intro x hx
    have hmem := hS₀sub (Finset.mem_of_mem_erase hx)
    exact (Finset.mem_insert.mp hmem).resolve_left (Finset.mem_erase.mp hx).1
  have herase_diss : IsGammaDissociated Γ (S₀.erase γ) :=
    isGammaDissociated_subset (Finset.erase_subset γ S₀) hS₀diss
  have hle := (hasGammaDim_gammaDim Γ T).2 (S₀.erase γ) herase_sub herase_diss
  have hcard : S₀.card ≤ (S₀.erase γ).card + 1 := by
    by_cases hγ : γ ∈ S₀
    · rw [Finset.card_erase_of_mem hγ]; have := Finset.card_pos.mpr ⟨γ, hγ⟩; omega
    · rw [Finset.erase_eq_of_notMem hγ]; omega
  omega

private lemma lemma_3_3_nonempty {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ Δ : Finset (DualGroup G)) (r : ℕ)
    (hΓsym : IsSymmetric Γ) (hΓne : Γ.Nonempty) (hdim : HasGammaDim Γ Δ r) :
    letI : Fintype (DualGroup G) := dualFintype G
    ∃ (Λ₀ Λ₁ : Finset (DualGroup G)),
      Disjoint Λ₀ Λ₁ ∧
      Λ₀ ∪ Λ₁ = Finset.univ ∧
      IsCoveredBy (2 * (r : ℝ)) Γ Λ₀ ∧
      ∀ γ ∈ Λ₁, HasGammaDim Γ (insert γ Δ) (r + 1) := by
  letI : Fintype (DualGroup G) := dualFintype G
  obtain ⟨Δ₀, hΔ₀sub, hΔ₀diss, hΔ₀card⟩ := hdim.1
  let Λ₀ : Finset (DualGroup G) :=
    Finset.univ.filter (fun γ => γ ∈ Δ₀ ∨ ¬ IsGammaDissociated Γ (insert γ Δ₀))
  let Λ₁ : Finset (DualGroup G) := Finset.univ \ Λ₀
  refine ⟨Λ₀, Λ₁, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _), ?_, ?_⟩
  · -- IsCoveredBy (2 * r) Γ Λ₀ via spanSigned_add_finset Δ₀ Δ₀
    obtain ⟨Λ, hΔ₀Λ, hΛcard, hΛsum⟩ := spanSigned_add_finset Δ₀ Δ₀
    refine ⟨Λ, by exact_mod_cast (by omega : Λ.card ≤ 2 * r), ?_⟩
    intro γ hγ
    have hγ' := (Finset.mem_filter.mp hγ).2
    obtain ⟨g₀, hg₀⟩ := hΓne
    rcases hγ' with hγΔ₀ | hnotdiss
    · have hγ_span : γ ∈ spanSigned Δ₀ := by
        refine ⟨fun l => if l = γ then 1 else 0, fun l _ => by dsimp only; split_ifs <;> simp, ?_⟩
        rw [← Finset.add_sum_erase Δ₀ _ hγΔ₀]
        dsimp only
        rw [if_pos rfl, one_smul]
        have hz : (∑ l ∈ Δ₀.erase γ, (if l = γ then (1 : ℤ) else 0) • l) = 0 :=
          Finset.sum_eq_zero (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
        rw [hz, add_zero]
      have h0_span : (0 : DualGroup G) ∈ spanSigned Δ₀ :=
        ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl rfl), by simp⟩
      refine ⟨g₀, hg₀, g₀, hg₀, γ + 0, hΛsum γ hγ_span 0 h0_span, by abel⟩
    · -- ¬ IsGammaDissociated Γ (insert γ Δ₀), and γ ∉ Δ₀ (else insert γ Δ₀ = Δ₀, contradicting hΔ₀diss)
      have hγ_not : γ ∉ Δ₀ := by
        intro hmem; apply hnotdiss; rwa [Finset.insert_eq_of_mem hmem]
      unfold IsGammaDissociated at hnotdiss
      push Not at hnotdiss
      obtain ⟨k, hk1, lam, hcard_gt⟩ := hnotdiss
      let S := ((insert γ Δ₀).powerset ×ˢ (insert γ Δ₀).powerset).filter (fun p =>
        Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
        (∑ x ∈ p.1, x) - (∑ x ∈ p.2, x) ∈ Γ.image (· + lam))
      let S₀ := S.filter (fun p => γ ∉ p.1 ∧ γ ∉ p.2)
      let Spos := S.filter (fun p => γ ∈ p.1)
      let Sneg := S.filter (fun p => γ ∈ p.2)
      have hS_sub : S ⊆ S₀ ∪ Spos ∪ Sneg := by
        intro p hp
        by_cases h1 : γ ∈ p.1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
        · by_cases h2 : γ ∈ p.2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
      -- Bound |S₀| ≤ 2^k from hΔ₀diss
      have hS₀_le : S₀.card ≤ 2 ^ k := by
        refine le_trans (Finset.card_le_card ?_) (hΔ₀diss k hk1 lam)
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpS, h1, h2⟩ := hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpS ⊢
        refine ⟨⟨fun x hx => (Finset.mem_insert.mp (hpS.1.1 hx)).resolve_left (fun h => h1 (h ▸ hx)),
                 fun x hx => (Finset.mem_insert.mp (hpS.1.2 hx)).resolve_left (fun h => h2 (h ▸ hx))⟩, hpS.2⟩
      -- If S₀ is empty, then Spos ∪ Sneg has card > 2^k, so one of Spos, Sneg has card > 2^(k-1)
      have hSpos_le : Spos.card ≤ if k = 1 then 1 else 2 ^ (k - 1) := by
        by_cases hk_eq : k = 1
        · subst hk_eq
          have hsub : Spos ⊆ {({γ}, ∅)} := by
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hpS, hγ1⟩ := hp
            rw [Finset.mem_filter] at hpS
            have hdisj := hpS.2.1
            have hc1 := hpS.2.2.1
            have hsub1 : ({γ} : Finset (DualGroup G)) ⊆ p.1 ∪ p.2 :=
              Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hγ1)
            have heq_u : p.1 ∪ p.2 = {γ} :=
              (Finset.eq_of_subset_of_card_le hsub1 (by simp [hc1])).symm
            have hp2 : p.2 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have hx_u : x ∈ p.1 ∪ p.2 := Finset.mem_union_right _ hx
              rw [heq_u, Finset.mem_singleton] at hx_u
              subst hx_u
              exact Finset.disjoint_left.mp hdisj hγ1 hx
            rw [hp2, Finset.union_empty] at heq_u
            rw [Finset.mem_singleton]
            exact Prod.ext heq_u hp2
          simpa using Finset.card_le_card hsub
        · rw [if_neg hk_eq]
          have hk2 : 1 ≤ k - 1 := by omega
          let φ : Finset (DualGroup G) × Finset (DualGroup G) →
              Finset (DualGroup G) × Finset (DualGroup G) := fun p => (p.1.erase γ, p.2)
          have hφ_inj : Set.InjOn φ Spos := by
            intro p₁ hp₁ p₂ hp₂ heq
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            have hg1 : γ ∈ p₁.1 := (Finset.mem_filter.mp hp₁).2
            have hg2 : γ ∈ p₂.1 := (Finset.mem_filter.mp hp₂).2
            apply Prod.ext
            · rw [← Finset.insert_erase hg1, ← Finset.insert_erase hg2, h1]
            · exact h2
          have hφ_sub : Spos.image φ ⊆
              (Δ₀.powerset ×ˢ Δ₀.powerset).filter (fun q =>
                Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card = k - 1 ∧
                (∑ x ∈ q.1, x) - (∑ x ∈ q.2, x) ∈ Γ.image (· + (lam - γ))) := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_filter] at hp
            obtain ⟨hpS, hγ1⟩ := hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpS
            have hγ2 : γ ∉ p.2 := Finset.disjoint_left.mp hpS.2.1 hγ1
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
            refine ⟨⟨fun x hx => (Finset.mem_insert.mp (hpS.1.1 (Finset.mem_of_mem_erase hx))).resolve_left
                      (Finset.mem_erase.mp hx).1,
                     fun x hx => (Finset.mem_insert.mp (hpS.1.2 hx)).resolve_left (fun h => hγ2 (h ▸ hx))⟩,
                    Finset.disjoint_of_subset_left (Finset.erase_subset γ p.1) hpS.2.1, ?_, ?_⟩
            · have hu : p.1.erase γ ∪ p.2 = (p.1 ∪ p.2).erase γ := by
                ext x; simp only [Finset.mem_union, Finset.mem_erase]
                constructor
                · rintro (⟨h1, h2⟩ | h3)
                  · exact ⟨h1, Or.inl h2⟩
                  · exact ⟨fun h => hγ2 (h ▸ h3), Or.inr h3⟩
                · rintro ⟨h1, h2 | h3⟩
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr h3
              rw [hu, Finset.card_erase_of_mem (Finset.mem_union_left _ hγ1), hpS.2.2.1]
            · obtain ⟨g, hg, hsum⟩ := Finset.mem_image.mp hpS.2.2.2
              rw [Finset.mem_image]
              refine ⟨g, hg, ?_⟩
              have hsum1 : (∑ x ∈ p.1, x) = γ + ∑ x ∈ p.1.erase γ, x :=
                (Finset.add_sum_erase p.1 id hγ1).symm
              rw [hsum1] at hsum
              calc g + (lam - γ) = (g + lam) - γ := by abel
                _ = (γ + (∑ x ∈ p.1.erase γ, x) - ∑ x ∈ p.2, x) - γ := by rw [← hsum]
                _ = (∑ x ∈ p.1.erase γ, x) - ∑ x ∈ p.2, x := by abel
          calc Spos.card = (Spos.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
            _ ≤ _ := Finset.card_le_card hφ_sub
            _ ≤ 2 ^ (k - 1) := hΔ₀diss (k - 1) hk2 (lam - γ)
      have hSneg_le : Sneg.card ≤ if k = 1 then 1 else 2 ^ (k - 1) := by
        by_cases hk_eq : k = 1
        · subst hk_eq
          have hsub : Sneg ⊆ {(∅, {γ})} := by
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hpS, hγ2⟩ := hp
            rw [Finset.mem_filter] at hpS
            have hdisj := hpS.2.1
            have hc1 := hpS.2.2.1
            have hsub2 : ({γ} : Finset (DualGroup G)) ⊆ p.1 ∪ p.2 :=
              Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hγ2)
            have heq_u : p.1 ∪ p.2 = {γ} :=
              (Finset.eq_of_subset_of_card_le hsub2 (by simp [hc1])).symm
            have hp1 : p.1 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have hx_u : x ∈ p.1 ∪ p.2 := Finset.mem_union_left _ hx
              rw [heq_u, Finset.mem_singleton] at hx_u
              subst hx_u
              exact Finset.disjoint_left.mp hdisj hx hγ2
            rw [hp1, Finset.empty_union] at heq_u
            rw [Finset.mem_singleton]
            exact Prod.ext hp1 heq_u
          simpa using Finset.card_le_card hsub
        · rw [if_neg hk_eq]
          have hk2 : 1 ≤ k - 1 := by omega
          let φ : Finset (DualGroup G) × Finset (DualGroup G) →
              Finset (DualGroup G) × Finset (DualGroup G) := fun p => (p.1, p.2.erase γ)
          have hφ_inj : Set.InjOn φ Sneg := by
            intro p₁ hp₁ p₂ hp₂ heq
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            have hg1 : γ ∈ p₁.2 := (Finset.mem_filter.mp hp₁).2
            have hg2 : γ ∈ p₂.2 := (Finset.mem_filter.mp hp₂).2
            apply Prod.ext h1
            rw [← Finset.insert_erase hg1, ← Finset.insert_erase hg2, h2]
          have hφ_sub : Sneg.image φ ⊆
              (Δ₀.powerset ×ˢ Δ₀.powerset).filter (fun q =>
                Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card = k - 1 ∧
                (∑ x ∈ q.1, x) - (∑ x ∈ q.2, x) ∈ Γ.image (· + (lam + γ))) := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_filter] at hp
            obtain ⟨hpS, hγ2⟩ := hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpS
            have hγ1 : γ ∉ p.1 := Finset.disjoint_right.mp hpS.2.1 hγ2
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
            refine ⟨⟨fun x hx => (Finset.mem_insert.mp (hpS.1.1 hx)).resolve_left (fun h => hγ1 (h ▸ hx)),
                     fun x hx => (Finset.mem_insert.mp (hpS.1.2 (Finset.mem_of_mem_erase hx))).resolve_left
                      (Finset.mem_erase.mp hx).1⟩,
                    Finset.disjoint_of_subset_right (Finset.erase_subset γ p.2) hpS.2.1, ?_, ?_⟩
            · have hu : p.1 ∪ p.2.erase γ = (p.1 ∪ p.2).erase γ := by
                ext x; simp only [Finset.mem_union, Finset.mem_erase]
                constructor
                · rintro (h3 | ⟨h1, h2⟩)
                  · exact ⟨fun h => hγ1 (h ▸ h3), Or.inl h3⟩
                  · exact ⟨h1, Or.inr h2⟩
                · rintro ⟨h1, h2 | h3⟩
                  · exact Or.inl h2
                  · exact Or.inr ⟨h1, h3⟩
              rw [hu, Finset.card_erase_of_mem (Finset.mem_union_right _ hγ2), hpS.2.2.1]
            · obtain ⟨g, hg, hsum⟩ := Finset.mem_image.mp hpS.2.2.2
              rw [Finset.mem_image]
              refine ⟨g, hg, ?_⟩
              have hsum2 : (∑ x ∈ p.2, x) = γ + ∑ x ∈ p.2.erase γ, x :=
                (Finset.add_sum_erase p.2 id hγ2).symm
              rw [hsum2] at hsum
              calc g + (lam + γ) = (g + lam) + γ := by abel
                _ = ((∑ x ∈ p.1, x) - (γ + ∑ x ∈ p.2.erase γ, x)) + γ := by rw [← hsum]
                _ = (∑ x ∈ p.1, x) - ∑ x ∈ p.2.erase γ, x := by abel
          calc Sneg.card = (Sneg.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
            _ ≤ _ := Finset.card_le_card hφ_sub
            _ ≤ 2 ^ (k - 1) := hΔ₀diss (k - 1) hk2 (lam + γ)
      -- Now S₀ must be nonempty AND (Spos ∪ Sneg) must be nonempty!
      have hcard_u : S.card ≤ S₀.card + Spos.card + Sneg.card :=
        le_trans (Finset.card_le_card hS_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hpos_neg_sum : Spos.card + Sneg.card ≤ 2 ^ k := by
        by_cases hk_eq : k = 1
        · rw [if_pos hk_eq] at hSpos_le hSneg_le; subst hk_eq; omega
        · rw [if_neg hk_eq] at hSpos_le hSneg_le
          have hpow : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
            have : k = (k - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ]
            omega
          omega
      have hS_gt : 2 ^ k < S.card := hcard_gt
      have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
      have hSpm_ne : (Spos ∪ Sneg).Nonempty := by
        have hpos : 0 < Spos.card + Sneg.card := by omega
        by_cases h1 : 0 < Spos.card
        · obtain ⟨p, hp⟩ := Finset.card_pos.mp h1; exact ⟨p, Finset.mem_union_left _ hp⟩
        · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < Sneg.card)
          exact ⟨p, Finset.mem_union_right _ hp⟩
      -- Extract signed sums in spanSigned Δ₀ from p₀ ∈ S₀ and p₁ ∈ Spos ∪ Sneg!
      have hspan_diff : ∀ A B : Finset (DualGroup G), A ⊆ Δ₀ → B ⊆ Δ₀ → Disjoint A B →
          (∑ x ∈ A, x) - (∑ x ∈ B, x) ∈ spanSigned Δ₀ := by
        intro A B hA hB hAB
        refine ⟨fun l => if l ∈ A then 1 else if l ∈ B then -1 else 0, ?_, ?_⟩
        · intro l _; dsimp only; split_ifs <;> simp
        · have hdisj : Disjoint A B := hAB
          have hsub : A ∪ B ⊆ Δ₀ := Finset.union_subset hA hB
          rw [← Finset.sum_subset hsub (fun l _ hl => by
            have h1 : l ∉ A := fun h => hl (Finset.mem_union_left _ h)
            have h2 : l ∉ B := fun h => hl (Finset.mem_union_right _ h)
            simp [h1, h2]), Finset.sum_union hdisj]
          have hsumA : (∑ l ∈ A, (if l ∈ A then (1 : ℤ) else if l ∈ B then -1 else 0) • l) = ∑ l ∈ A, l :=
            Finset.sum_congr rfl (fun l hl => by simp [hl])
          have hsumB : (∑ l ∈ B, (if l ∈ A then (1 : ℤ) else if l ∈ B then -1 else 0) • l) = -∑ l ∈ B, l := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            have hnotA : l ∉ A := Finset.disjoint_right.mp hdisj hl
            simp [hnotA, hl]
          rw [hsumA, hsumB]; abel
      obtain ⟨p₀, hp₀⟩ := hS₀_ne
      rw [Finset.mem_filter] at hp₀
      obtain ⟨hp₀S, h01, h02⟩ := hp₀
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₀S
      have hp₀A : p₀.1 ⊆ Δ₀ := fun x hx => (Finset.mem_insert.mp (hp₀S.1.1 hx)).resolve_left (fun h => h01 (h ▸ hx))
      have hp₀B : p₀.2 ⊆ Δ₀ := fun x hx => (Finset.mem_insert.mp (hp₀S.1.2 hx)).resolve_left (fun h => h02 (h ▸ hx))
      obtain ⟨g₀', hg₀', hsum₀⟩ := Finset.mem_image.mp hp₀S.2.2.2
      obtain ⟨p₁, hp₁⟩ := hSpm_ne
      rcases Finset.mem_union.mp hp₁ with hp₁pos | hp₁neg
      · rw [Finset.mem_filter] at hp₁pos
        obtain ⟨hp₁S, hγ1⟩ := hp₁pos
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁S
        have hγ2 : γ ∉ p₁.2 := Finset.disjoint_left.mp hp₁S.2.1 hγ1
        have hp₁A : p₁.1.erase γ ⊆ Δ₀ := fun x hx =>
          (Finset.mem_insert.mp (hp₁S.1.1 (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
        have hp₁B : p₁.2 ⊆ Δ₀ := fun x hx =>
          (Finset.mem_insert.mp (hp₁S.1.2 hx)).resolve_left (fun h => hγ2 (h ▸ hx))
        obtain ⟨g₁, hg₁, hsum₁⟩ := Finset.mem_image.mp hp₁S.2.2.2
        have hsum1' : (∑ x ∈ p₁.1, x) = γ + ∑ x ∈ p₁.1.erase γ, x :=
          (Finset.add_sum_erase p₁.1 id hγ1).symm
        have hu1 := hspan_diff p₀.1 p₀.2 hp₀A hp₀B hp₀S.2.1
        have hu2 := hspan_diff p₁.2 (p₁.1.erase γ) hp₁B hp₁A
          (Finset.disjoint_of_subset_left (Finset.erase_subset γ p₁.1) hp₁S.2.1).symm
        refine ⟨g₁, hg₁, g₀', hg₀',
          ((∑ x ∈ p₀.1, x) - ∑ x ∈ p₀.2, x) + ((∑ x ∈ p₁.2, x) - ∑ x ∈ p₁.1.erase γ, x),
          hΛsum _ hu1 _ hu2, ?_⟩
        rw [hsum1'] at hsum₁
        calc γ = (γ + (∑ x ∈ p₁.1.erase γ, x) - ∑ x ∈ p₁.2, x) - ((∑ x ∈ p₀.1, x) - ∑ x ∈ p₀.2, x) +
                  (((∑ x ∈ p₀.1, x) - ∑ x ∈ p₀.2, x) + ((∑ x ∈ p₁.2, x) - ∑ x ∈ p₁.1.erase γ, x)) := by abel
          _ = (g₁ + lam) - (g₀' + lam) +
                  (((∑ x ∈ p₀.1, x) - ∑ x ∈ p₀.2, x) + ((∑ x ∈ p₁.2, x) - ∑ x ∈ p₁.1.erase γ, x)) := by
                rw [← hsum₁, ← hsum₀]
          _ = g₁ - g₀' + (((∑ x ∈ p₀.1, x) - ∑ x ∈ p₀.2, x) + ((∑ x ∈ p₁.2, x) - ∑ x ∈ p₁.1.erase γ, x)) := by abel
      · rw [Finset.mem_filter] at hp₁neg
        obtain ⟨hp₁S, hγ2⟩ := hp₁neg
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁S
        have hγ1 : γ ∉ p₁.1 := Finset.disjoint_right.mp hp₁S.2.1 hγ2
        have hp₁A : p₁.1 ⊆ Δ₀ := fun x hx =>
          (Finset.mem_insert.mp (hp₁S.1.1 hx)).resolve_left (fun h => hγ1 (h ▸ hx))
        have hp₁B : p₁.2.erase γ ⊆ Δ₀ := fun x hx =>
          (Finset.mem_insert.mp (hp₁S.1.2 (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
        obtain ⟨g₁, hg₁, hsum₁⟩ := Finset.mem_image.mp hp₁S.2.2.2
        have hsum2' : (∑ x ∈ p₁.2, x) = γ + ∑ x ∈ p₁.2.erase γ, x :=
          (Finset.add_sum_erase p₁.2 id hγ2).symm
        have hu1 := hspan_diff p₀.2 p₀.1 hp₀B hp₀A hp₀S.2.1.symm
        have hu2 := hspan_diff p₁.1 (p₁.2.erase γ) hp₁A hp₁B
          (Finset.disjoint_of_subset_right (Finset.erase_subset γ p₁.2) hp₁S.2.1)
        refine ⟨g₀', hg₀', g₁, hg₁,
          ((∑ x ∈ p₀.2, x) - ∑ x ∈ p₀.1, x) + ((∑ x ∈ p₁.1, x) - ∑ x ∈ p₁.2.erase γ, x),
          hΛsum _ hu1 _ hu2, ?_⟩
        rw [hsum2'] at hsum₁
        calc γ = ((∑ x ∈ p₀.1, x) - ∑ x ∈ p₀.2, x) - ((∑ x ∈ p₁.1, x) - (γ + ∑ x ∈ p₁.2.erase γ, x)) +
                  (((∑ x ∈ p₀.2, x) - ∑ x ∈ p₀.1, x) + ((∑ x ∈ p₁.1, x) - ∑ x ∈ p₁.2.erase γ, x)) := by abel
          _ = (g₀' + lam) - (g₁ + lam) +
                  (((∑ x ∈ p₀.2, x) - ∑ x ∈ p₀.1, x) + ((∑ x ∈ p₁.1, x) - ∑ x ∈ p₁.2.erase γ, x)) := by
                rw [← hsum₀, ← hsum₁]
          _ = g₀' - g₁ + (((∑ x ∈ p₀.2, x) - ∑ x ∈ p₀.1, x) + ((∑ x ∈ p₁.1, x) - ∑ x ∈ p₁.2.erase γ, x)) := by abel
  · -- ∀ γ ∈ Λ₁, HasGammaDim Γ (insert γ Δ) (r + 1)
    intro γ hγ
    have hnot0 : γ ∉ Λ₀ := (Finset.mem_sdiff.mp hγ).2
    simp only [Λ₀, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hnot0
    obtain ⟨hγ_not, hdiss⟩ := hnot0
    constructor
    · refine ⟨insert γ Δ₀, Finset.insert_subset_insert γ hΔ₀sub, hdiss, ?_⟩
      rw [Finset.card_insert_of_notMem hγ_not, hΔ₀card]
    · intro T hTsub hTdiss
      have herase_sub : T.erase γ ⊆ Δ := by
        intro x hx
        exact (Finset.mem_insert.mp (hTsub (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.mem_erase.mp hx).1
      have hle := hdim.2 (T.erase γ) herase_sub (isGammaDissociated_subset (Finset.erase_subset γ T) hTdiss)
      by_cases hγT : γ ∈ T
      · rw [Finset.card_erase_of_mem hγT] at hle
        have := Finset.card_pos.mpr ⟨γ, hγT⟩; omega
      · rw [Finset.erase_eq_of_notMem hγT] at hle; omega

private noncomputable def initSet {G : Type*} [AddCommGroup G] {r : ℕ}
    (s : Fin r → DualGroup G) (j : Fin r) : Finset (DualGroup G) :=
  (Finset.univ.filter (fun i : Fin r => i.val < j.val)).image s

private lemma prob_bad_subset_le {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (DualGroup G)) (p : DualGroup G → ℝ) (d_total : ℕ) (q : ℝ)
    (hΓsym : IsSymmetric Γ) (hΓne : Γ.Nonempty)
    (hp_nn : ∀ γ, 0 ≤ p γ)
    (hp_sum : letI : Fintype (DualGroup G) := dualFintype G; ∑ γ : DualGroup G, p γ = 1)
    (hno_cov : ∀ Δ : Finset (DualGroup G), IsCoveredBy (2 * (d_total : ℝ)) Γ Δ → (∑ γ ∈ Δ, p γ) ≤ q)
    (hq_nn : 0 ≤ q) :
    ∀ (r : ℕ), r ≤ d_total → ∀ (J : Finset (Fin r)),
      letI : Fintype (DualGroup G) := dualFintype G
      (∑ s ∈ (Finset.univ : Finset (Fin r → DualGroup G)).filter
          (fun s => ∀ j ∈ J, gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j)),
        ∏ i : Fin r, p (s i)) ≤ q ^ J.card := by
  letI : Fintype (DualGroup G) := dualFintype G
  intro r
  induction r with
  | zero =>
    intro _ J
    have hJ0 : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hJ0
    simp
  | succ r ih =>
    intro hr J
    -- Split s : Fin (r + 1) → DualGroup G into (w : Fin r → DualGroup G, γ : DualGroup G)
    let e : (Fin (r + 1) → DualGroup G) ≃ (Fin r → DualGroup G) × DualGroup G :=
      { toFun := fun s => (fun i => s i.castSucc, s (Fin.last r))
        invFun := fun p => Fin.snoc (α := fun _ => DualGroup G) p.1 p.2
        left_inv := fun s => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨w, γ⟩ => by ext i <;> simp }
    have hpref_cast : ∀ (w : Fin r → DualGroup G) (γ : DualGroup G) (i : Fin r),
        initSet (e.symm (w, γ)) i.castSucc = initSet w i := by
      intro w γ i
      ext x
      simp only [initSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
        Equiv.coe_fn_symm_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hjl : j.val < r := lt_trans hj i.isLt
        refine ⟨⟨j.val, hjl⟩, hj, ?_⟩
        simp [Fin.snoc, hjl]
        rfl
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.castSucc, hj, by simp [Fin.snoc]⟩
    have hpref_last : ∀ (w : Fin r → DualGroup G) (γ : DualGroup G),
        initSet (e.symm (w, γ)) (Fin.last r) = Finset.univ.image w := by
      intro w γ
      ext x
      simp only [initSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
        Equiv.coe_fn_symm_mk, Fin.val_last]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨j.val, hj⟩, ?_⟩
        simp [Fin.snoc, hj]
        rfl
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, j.isLt, by simp [Fin.snoc]⟩
    let J' : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.castSucc ∈ J)
    have hJ'_img : J'.image Fin.castSucc = J.erase (Fin.last r) := by
      ext j
      simp only [J', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.castSucc_ne_last i, hi⟩
      · rintro ⟨hne, hj⟩
        have hlt : j.val < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hne (Fin.ext h))
        exact ⟨⟨j.val, hlt⟩, hj, Fin.ext rfl⟩
    have hJ'_card : J'.card = (J.erase (Fin.last r)).card := by
      rw [← hJ'_img, Finset.card_image_of_injective _ (Fin.castSucc_injective r)]
    let GoodW : Finset (Fin r → DualGroup G) := Finset.univ.filter
      (fun w => ∀ i ∈ J', gammaDim Γ (insert (w i) (initSet w i)) = gammaDim Γ (initSet w i))
    have hprod_e : ∀ (w : Fin r → DualGroup G) (γ : DualGroup G),
        (∏ i : Fin (r + 1), p (e.symm (w, γ) i)) = (∏ i : Fin r, p (w i)) * p γ := by
      intro w γ
      rw [Fin.prod_univ_castSucc]
      simp [e]
    -- Reindex the sum via e.symm
    have hsum_e : (∑ s ∈ (Finset.univ : Finset (Fin (r + 1) → DualGroup G)).filter
          (fun s => ∀ j ∈ J, gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j)),
        ∏ i : Fin (r + 1), p (s i)) =
        ∑ w ∈ GoodW, (∏ i : Fin r, p (w i)) *
          (∑ γ ∈ (Finset.univ : Finset (DualGroup G)).filter (fun γ =>
              Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w)),
            p γ) := by
      rw [Finset.sum_filter]
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      simp_rw [hprod_e]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have hcond : ∀ γ : DualGroup G,
          (∀ j ∈ J, gammaDim Γ (insert (e.symm (w, γ) j) (initSet (e.symm (w, γ)) j)) =
            gammaDim Γ (initSet (e.symm (w, γ)) j)) ↔
          ((∀ i ∈ J', gammaDim Γ (insert (w i) (initSet w i)) = gammaDim Γ (initSet w i)) ∧
            (Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w))) := by
        intro γ
        constructor
        · intro h
          refine ⟨fun i hi => ?_, fun hlast => ?_⟩
          · have h1 := h i.castSucc (Finset.mem_filter.mp hi).2
            rw [hpref_cast] at h1
            simpa [e] using h1
          · have h1 := h (Fin.last r) hlast
            rw [hpref_last] at h1
            simpa [e] using h1
        · rintro ⟨hw, hl⟩ j hj
          revert hj
          refine Fin.lastCases ?_ ?_ j
          · intro hj; rw [hpref_last]; simpa [e] using hl hj
          · intro i hj
            rw [hpref_cast]
            have hi' : i ∈ J' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩
            simpa [e] using hw i hi'
      by_cases hw : ∀ i ∈ J', gammaDim Γ (insert (w i) (initSet w i)) = gammaDim Γ (initSet w i)
      · rw [if_pos hw, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        by_cases hl : Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w)
        · rw [if_pos ((hcond γ).mpr ⟨hw, hl⟩), if_pos hl]
        · rw [if_neg (fun h => hl ((hcond γ).mp h).2), if_neg hl]
      · rw [if_neg hw]
        refine Finset.sum_eq_zero (fun γ _ => ?_)
        rw [if_neg (fun h => hw ((hcond γ).mp h).1)]
    rw [hsum_e]
    by_cases hlast : Fin.last r ∈ J
    · have hinner_le : ∀ w : Fin r → DualGroup G,
          (∑ γ ∈ (Finset.univ : Finset (DualGroup G)).filter (fun γ =>
              Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w)),
            p γ) ≤ q := by
        intro w
        let S := Finset.univ.image w
        let dimS := gammaDim Γ S
        have hdim_le : dimS ≤ d_total := by
          have h1 : dimS ≤ S.card := gammaDim_le_card Γ S
          have h2 : S.card ≤ r := by
            calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
              _ = r := by simp
          omega
        obtain ⟨Λ₀, Λ₁, _, hunion, hcov, hstep⟩ := lemma_3_3_nonempty Γ S dimS hΓsym hΓne (hasGammaDim_gammaDim Γ S)
        have hsub : (Finset.univ : Finset (DualGroup G)).filter (fun γ =>
            Fin.last r ∈ J → gammaDim Γ (insert γ S) = dimS) ⊆ Λ₀ := by
          intro γ hγ
          have heq := (Finset.mem_filter.mp hγ).2 hlast
          have hmem : γ ∈ Λ₀ ∪ Λ₁ := by rw [hunion]; exact Finset.mem_univ γ
          rcases Finset.mem_union.mp hmem with h0 | h1
          · exact h0
          · have hdim1 := hasGammaDim_unique (hasGammaDim_gammaDim Γ (insert γ S)) (hstep γ h1)
            omega
        have hcov_d : IsCoveredBy (2 * (d_total : ℝ)) Γ Λ₀ := by
          obtain ⟨Λ, hΛc, hΛcov⟩ := hcov
          refine ⟨Λ, le_trans hΛc ?_, hΛcov⟩
          have : (dimS : ℝ) ≤ (d_total : ℝ) := Nat.cast_le.mpr hdim_le
          linarith
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun γ _ _ => hp_nn γ)) (hno_cov Λ₀ hcov_d)
      have hJcard : J.card = J'.card + 1 := by
        rw [hJ'_card, Finset.card_erase_of_mem hlast]
        have := Finset.card_pos.mpr ⟨Fin.last r, hlast⟩; omega
      calc (∑ w ∈ GoodW, (∏ i : Fin r, p (w i)) *
              (∑ γ ∈ (Finset.univ : Finset (DualGroup G)).filter (fun γ =>
                Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w)),
                p γ))
          ≤ ∑ w ∈ GoodW, (∏ i : Fin r, p (w i)) * q :=
            Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hinner_le w)
              (Finset.prod_nonneg (fun _ _ => hp_nn _)))
        _ = (∑ w ∈ GoodW, ∏ i : Fin r, p (w i)) * q := (Finset.sum_mul _ _ _).symm
        _ ≤ q ^ J'.card * q := mul_le_mul_of_nonneg_right (ih (by omega) J') hq_nn
        _ = q ^ J.card := by rw [hJcard, pow_succ]
    · have hJcard : J.card = J'.card := by
        rw [hJ'_card, Finset.erase_eq_of_notMem hlast]
      have hinner_eq : ∀ w : Fin r → DualGroup G,
          (∑ γ ∈ (Finset.univ : Finset (DualGroup G)).filter (fun γ =>
              Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w)),
            p γ) = 1 := by
        intro w
        have hfilt : (Finset.univ : Finset (DualGroup G)).filter (fun γ =>
            Fin.last r ∈ J → gammaDim Γ (insert γ (Finset.univ.image w)) = gammaDim Γ (Finset.univ.image w)) =
            Finset.univ := by
          ext γ; simp [hlast]
        rw [hfilt]; exact hp_sum
      simp_rw [hinner_eq, mul_one]
      rw [hJcard]
      exact ih (by omega) J'

private lemma one_sub_ge_four_rpow_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(Real.log 4) * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hlhs : -(Real.log 4) * x = 2 * x * -Real.log 2 := by rw [hlog4]; ring
  rw [hlhs]
  linarith

private lemma prob_subset_image_ge {G : Type*} [AddCommGroup G] [Fintype G]
    (p : DualGroup G → ℝ) (m d : ℕ)
    (hm : 2 ≤ m) (h4m : 4 * m ≤ d)
    (hp_nn : ∀ γ, 0 ≤ p γ)
    (hp_sum : letI : Fintype (DualGroup G) := dualFintype G; ∑ γ : DualGroup G, p γ = 1)
    (hL2 : l2NormDual G p ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹)
    (U : Finset (DualGroup G)) (hU1 : 1 ≤ U.card) (hU2m : U.card ≤ 2 * m) :
    letI : Fintype (DualGroup G) := dualFintype G
    (2 : ℝ) ^ (-(5 * (m : ℤ))) * (d : ℝ) ^ U.card * (∏ γ ∈ U, p γ) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => U ⊆ Finset.univ.image s),
        ∏ i : Fin d, p (s i) := by
  letI : Fintype (DualGroup G) := dualFintype G
  set k := U.card
  have hkd : 2 * k ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  -- Consider exact-once hits: (ι : Fin k ↪ Fin d, r : Fin d → DualGroup G with support in (range ι)ᶜ → Uᶜ)
  let InjK : Finset (Fin k → Fin d) := Finset.univ.filter Function.Injective
  have hInjK_card : InjK.card = Nat.descFactorial d k := by
    have hbij : InjK.card = Fintype.card (Fin k ↪ Fin d) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ _ f₂ _ h => by funext i; exact congrArg (fun e : Fin k ↪ Fin d => e i) h)
        (fun e _ => ⟨e.toFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  -- Lower bound on sum: keep s hitting every element of U exactly once
  let ExactOnce : Finset (Fin d → DualGroup G) :=
    Finset.univ.filter (fun s => ∀ γ ∈ U, (Finset.univ.filter (fun i : Fin d => s i = γ)).card = 1)
  have hEO_sub : ExactOnce ⊆ Finset.univ.filter (fun s : Fin d → DualGroup G => U ⊆ Finset.univ.image s) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, fun γ hγ => ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hs.2 γ hγ]; omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  -- Fiber ExactOnce over InjK by ι(j) = unique index i with s(i) = eU(j)
  have hEO_sum : (∑ s ∈ ExactOnce, ∏ i : Fin d, p (s i)) =
      (Nat.descFactorial d k : ℝ) * (∏ γ ∈ U, p γ) * (1 - ∑ γ ∈ U, p γ) ^ (d - k) := by
    -- Map (ι ∈ InjK, r : {i // i ∉ image ι univ} → {γ // γ ∉ U}) bijectively to ExactOnce
    have hfib : ∀ ι ∈ InjK,
        (∑ s ∈ ExactOnce.filter (fun s => ∀ j : Fin k, s (ι j) = (eU j).val),
          ∏ i : Fin d, p (s i)) =
        (∏ γ ∈ U, p γ) * (1 - ∑ γ ∈ U, p γ) ^ (d - k) := by
      intro ι hι
      have hι_inj : Function.Injective ι := (Finset.mem_filter.mp hι).2
      let I : Finset (Fin d) := Finset.univ.image ι
      let R : Finset (Fin d) := Finset.univ \ I
      have hIc : I.card = k := by
        rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, Fintype.card_fin]
      have hRc : R.card = d - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIc]
      let Ucomp : Finset (DualGroup G) := Finset.univ \ U
      have hUcomp_sum : (∑ γ ∈ Ucomp, p γ) = 1 - ∑ γ ∈ U, p γ := by
        have h := Finset.sum_sdiff (Finset.subset_univ U) (f := p)
        rw [hp_sum] at h
        linarith
      let eR : Fin (d - k) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRc])).symm
      let build : (Fin (d - k) → DualGroup G) → (Fin d → DualGroup G) := fun r i =>
        if hi : i ∈ I then (eU (Classical.choose (Finset.mem_image.mp hi))).val
        else r (eR.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      let Rest := Fintype.piFinset (fun _ : Fin (d - k) => Ucomp)
      have hbuild_apply_I : ∀ (r : Fin (d - k) → DualGroup G) (j : Fin k), build r (ι j) = (eU j).val := by
        intro r j
        have hm : ι j ∈ I := Finset.mem_image_of_mem ι (Finset.mem_univ j)
        simp only [build, dif_pos hm]
        have hch := (Classical.choose_spec (Finset.mem_image.mp hm)).2
        rw [hι_inj hch]
      have hbuild_apply_R : ∀ (r : Fin (d - k) → DualGroup G) (i : Fin d) (hi : i ∈ R),
          build r i = r (eR.symm ⟨i, hi⟩) := by
        intro r i hi
        have hnotI : i ∉ I := (Finset.mem_sdiff.mp hi).2
        simp only [build, dif_neg hnotI]
      have hbij_sum : (∑ s ∈ ExactOnce.filter (fun s => ∀ j : Fin k, s (ι j) = (eU j).val),
            ∏ i : Fin d, p (s i)) =
          ∑ r ∈ Rest, (∏ γ ∈ U, p γ) * (∏ a : Fin (d - k), p (r a)) := by
        refine Finset.sum_bij (fun s _ => fun a : Fin (d - k) => s (eR a).val) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter] at hs
          obtain ⟨hsEO, hsι⟩ := hs
          rw [Fintype.mem_piFinset]
          intro a
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hmemU => ?_⟩
          have hc1 := (Finset.mem_filter.mp hsEO).2 _ hmemU
          let j := eU.symm ⟨s (eR a).val, hmemU⟩
          have h1 : ι j ∈ Finset.univ.filter (fun i : Fin d => s i = s (eR a).val) := by
            simp [hsι j, j]
          have h2 : (eR a).val ∈ Finset.univ.filter (fun i : Fin d => s i = s (eR a).val) := by simp
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
          rw [hi₀, Finset.mem_singleton] at h1 h2
          have heq : (eR a).val = ι j := h2.trans h1.symm
          exact (Finset.mem_sdiff.mp (eR a).prop).2 (heq ▸ Finset.mem_image_of_mem ι (Finset.mem_univ j))
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter] at hs₁ hs₂
          funext i
          by_cases hi : i ∈ I
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
            rw [hs₁.2 j, hs₂.2 j]
          · have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            have := congrFun heq (eR.symm ⟨i, hiR⟩)
            simpa using this
        · intro r hr
          refine ⟨build r, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨?_, fun j => hbuild_apply_I r j⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun γ hγ => ?_⟩
            let j := eU.symm ⟨γ, hγ⟩
            have hfilt_eq : Finset.univ.filter (fun i : Fin d => build r i = γ) = {ι j} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro heq
                by_cases hi : i ∈ I
                · obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hi
                  rw [hbuild_apply_I] at heq
                  have hj' : j' = j := eU.injective (Subtype.ext (heq.trans (by simp [j])))
                  rw [hj']
                · have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
                  rw [hbuild_apply_R r i hiR] at heq
                  have hnotU := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hr (eR.symm ⟨i, hiR⟩))).2
                  exact False.elim (hnotU (heq.symm ▸ hγ))
              · rintro rfl; rw [hbuild_apply_I]; simp [j]
            rw [hfilt_eq, Finset.card_singleton]
          · funext a
            rw [hbuild_apply_R r (eR a).val (eR a).prop, Equiv.symm_apply_apply]
        · intro s hs
          rw [Finset.mem_filter] at hs
          have hpart : (∏ i : Fin d, p (s i)) = (∏ i ∈ I, p (s i)) * (∏ i ∈ R, p (s i)) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
          rw [hpart]
          congr 1
          · rw [Finset.prod_image (fun _ _ _ _ h => hι_inj h)]
            have h1 : (∏ j : Fin k, p (s (ι j))) = ∏ j : Fin k, p (eU j).val :=
              Finset.prod_congr rfl (fun j _ => by rw [hs.2 j])
            rw [h1, Equiv.prod_comp eU (fun x : U => p x.val), Finset.prod_coe_sort U p]
          · rw [← Finset.prod_attach R (fun i => p (s i))]
            exact (Equiv.prod_comp eR (fun x : R => p (s x.val))).symm
      rw [hbij_sum, ← Finset.mul_sum]
      congr 1
      have hpow : (∑ r ∈ Rest, ∏ a : Fin (d - k), p (r a)) = (∏ _a : Fin (d - k), ∑ γ ∈ Ucomp, p γ) :=
        (Finset.prod_univ_sum (t := fun _ : Fin (d - k) => Ucomp) (f := fun _ γ => p γ)).symm
      rw [hpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hUcomp_sum]
    -- Partition ExactOnce fiberwise by the unique hit map ι_s ∈ InjK
    let hitMap : (Fin d → DualGroup G) → (Fin k → Fin d) := fun s j =>
      if h : ∃ i : Fin d, s i = (eU j).val then Classical.choose h else ⟨0, by omega⟩
    have hhit_mem : ∀ s ∈ ExactOnce, hitMap s ∈ InjK := by
      intro s hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j₁ j₂ heq => ?_⟩
      have h1 : s (hitMap s j₁) = (eU j₁).val := by
        have hex : ∃ i : Fin d, s i = (eU j₁).val := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hs).2 _ (eU j₁).prop]; omega)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        simp only [hitMap, dif_pos hex]; exact Classical.choose_spec hex
      have h2 : s (hitMap s j₂) = (eU j₂).val := by
        have hex : ∃ i : Fin d, s i = (eU j₂).val := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hs).2 _ (eU j₂).prop]; omega)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        simp only [hitMap, dif_pos hex]; exact Classical.choose_spec hex
      rw [heq] at h1
      exact eU.injective (Subtype.ext (h1.symm.trans h2))
    have hhit_fib : ∀ ι ∈ InjK,
        ExactOnce.filter (fun s => hitMap s = ι) =
        ExactOnce.filter (fun s => ∀ j : Fin k, s (ι j) = (eU j).val) := by
      intro ι _
      ext s
      simp only [Finset.mem_filter]
      refine and_congr_right (fun hs => ?_)
      constructor
      · rintro rfl j
        have hex : ∃ i : Fin d, s i = (eU j).val := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hs).2 _ (eU j).prop]; omega)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        simp only [hitMap, dif_pos hex]; exact Classical.choose_spec hex
      · intro h
        funext j
        have hex : ∃ i : Fin d, s i = (eU j).val := ⟨ι j, h j⟩
        simp only [hitMap, dif_pos hex]
        have hc1 := (Finset.mem_filter.mp hs).2 _ (eU j).prop
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
        have hm1 : Classical.choose hex ∈ Finset.univ.filter (fun i : Fin d => s i = (eU j).val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩
        have hm2 : ι j ∈ Finset.univ.filter (fun i : Fin d => s i = (eU j).val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j⟩
        rw [hi₀, Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := hitMap) hhit_mem]
    have hcongr : (∑ ι ∈ InjK, ∑ s ∈ ExactOnce.filter (fun s => hitMap s = ι), ∏ i : Fin d, p (s i)) =
        ∑ ι ∈ InjK, (∏ γ ∈ U, p γ) * (1 - ∑ γ ∈ U, p γ) ^ (d - k) :=
      Finset.sum_congr rfl (fun ι hι => by rw [hhit_fib ι hι, hfib ι hι])
    rw [hcongr, Finset.sum_const, hInjK_card, nsmul_eq_mul, mul_assoc]
  -- Lower bound Nat.descFactorial d k ≥ (d / 2)^k ≥ 2^(-2m) * d^k
  have hdesc_ge : (2 : ℝ) ^ (-(2 * (m : ℤ))) * (d : ℝ) ^ k ≤ (Nat.descFactorial d k : ℝ) := by
    have hnat : (d / 2 : ℝ) ^ k ≤ (Nat.descFactorial d k : ℝ) := by
      have hdesc : ∀ r : ℕ, 2 * r ≤ d → ((d : ℝ) / 2) ^ r ≤ (Nat.descFactorial d r : ℝ) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro h2r
          rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
          have hfac : (d : ℝ) / 2 ≤ ((d - r : ℕ) : ℝ) := by
            have hle : d ≤ 2 * (d - r) := by omega
            have hleR : (d : ℝ) ≤ 2 * ((d - r : ℕ) : ℝ) := by exact_mod_cast hle
            linarith
          have hih := ih (by omega)
          calc ((d : ℝ) / 2) ^ r * ((d : ℝ) / 2)
              ≤ (Nat.descFactorial d r : ℝ) * ((d - r : ℕ) : ℝ) :=
                mul_le_mul hih hfac (by positivity) (Nat.cast_nonneg _)
            _ = ((d - r : ℕ) : ℝ) * (Nat.descFactorial d r : ℝ) := mul_comm _ _
      exact hdesc k hkd
    have hpow2 : (2 : ℝ) ^ (-(2 * (m : ℤ))) * (d : ℝ) ^ k ≤ ((d : ℝ) / 2) ^ k := by
      rw [div_pow, div_eq_mul_inv, mul_comm ((d : ℝ) ^ k), zpow_neg,
        show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hd_pos.le k)
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hU2m
    exact le_trans hpow2 hnat
  -- Lower bound (1 - ∑_U p)^(d - k) ≥ 2^(-3m)
  have hsumU_le : (∑ γ ∈ U, p γ) ≤ Real.sqrt 2 * (m : ℝ) / (d : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) p
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub_sq : (∑ γ ∈ U, (p γ) ^ 2) ≤ (l2NormDual G p) ^ 2 := by
      unfold l2NormDual
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hsq : (∑ γ ∈ U, p γ) ^ 2 ≤ (Real.sqrt 2 * (m : ℝ) / (d : ℝ)) ^ 2 := by
      calc (∑ γ ∈ U, p γ) ^ 2
          ≤ (k : ℝ) * (∑ γ ∈ U, (p γ) ^ 2) := hcs
        _ ≤ (2 * (m : ℝ)) * (l2NormDual G p) ^ 2 :=
            mul_le_mul (by exact_mod_cast hU2m) hsub_sq
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        _ ≤ (2 * (m : ℝ)) * (Real.sqrt (m : ℝ) * (d : ℝ)⁻¹) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hL2 2
        _ = (Real.sqrt 2 * (m : ℝ) / (d : ℝ)) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
            ring
    have hlhs_nn : 0 ≤ ∑ γ ∈ U, p γ := Finset.sum_nonneg (fun γ _ => hp_nn γ)
    have hrhs_nn : 0 ≤ Real.sqrt 2 * (m : ℝ) / (d : ℝ) := by positivity
    nlinarith
  have hsumU_half : (∑ γ ∈ U, p γ) ≤ 1 / 2 := by
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by norm_num
      linarith
    have h4mR : 4 * (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast h4m
    calc (∑ γ ∈ U, p γ) ≤ Real.sqrt 2 * (m : ℝ) / (d : ℝ) := hsumU_le
      _ ≤ 2 * (m : ℝ) / (d : ℝ) := by gcongr
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
  have htail_ge : (2 : ℝ) ^ (-(3 * (m : ℤ))) ≤ (1 - ∑ γ ∈ U, p γ) ^ (d - k) := by
    have h1 := one_sub_ge_four_rpow_neg (Finset.sum_nonneg (fun γ _ => hp_nn γ)) hsumU_half
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 (d - k)
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans ?_ hpow
    have h2eq : (2 : ℝ) ^ (-(3 * (m : ℤ))) = Real.exp (-(3 * (m : ℝ) * Real.log 2)) := by
      rw [zpow_neg, show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Real.exp_neg, mul_comm (3 * (m : ℝ)), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        show (3 * (m : ℝ)) = ((3 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [h2eq]
    apply Real.exp_le_exp.mpr
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have h1 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hdk_le : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
    have hprod_le : ((d - k : ℕ) : ℝ) * (∑ γ ∈ U, p γ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
      calc ((d - k : ℕ) : ℝ) * (∑ γ ∈ U, p γ)
          ≤ (d : ℝ) * (Real.sqrt 2 * (m : ℝ) / (d : ℝ)) :=
            mul_le_mul hdk_le hsumU_le (Finset.sum_nonneg (fun γ _ => hp_nn γ)) hd_pos.le
        _ = Real.sqrt 2 * (m : ℝ) := by field_simp [hd_pos.ne']
        _ ≤ (3 / 2 : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hrt2 (Nat.cast_nonneg m)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hlog4]
    nlinarith
  have hEO_le : (∑ s ∈ ExactOnce, ∏ i : Fin d, p (s i)) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => U ⊆ Finset.univ.image s),
        ∏ i : Fin d, p (s i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hEO_sub (fun s _ _ => Finset.prod_nonneg (fun _ _ => hp_nn _))
  refine le_trans ?_ hEO_le
  rw [hEO_sum]
  have hprod_nn : 0 ≤ ∏ γ ∈ U, p γ := Finset.prod_nonneg (fun γ _ => hp_nn γ)
  have h25 : (2 : ℝ) ^ (-(5 * (m : ℤ))) = (2 : ℝ) ^ (-(2 * (m : ℤ))) * (2 : ℝ) ^ (-(3 * (m : ℤ))) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  calc (2 : ℝ) ^ (-(5 * (m : ℤ))) * (d : ℝ) ^ k * (∏ γ ∈ U, p γ)
      = ((2 : ℝ) ^ (-(2 * (m : ℤ))) * (d : ℝ) ^ k) * (∏ γ ∈ U, p γ) * (2 : ℝ) ^ (-(3 * (m : ℤ))) := by
        rw [h25]; ring
    _ ≤ (Nat.descFactorial d k : ℝ) * (∏ γ ∈ U, p γ) * (1 - ∑ γ ∈ U, p γ) ^ (d - k) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hdesc_ge hprod_nn) htail_ge (by positivity) ?_
        exact mul_nonneg (Nat.cast_nonneg _) hprod_nn

private lemma claim_13_ESharp_bound {G : Type} [AddCommGroup G] [Fintype G]
    (Γ : Finset (DualGroup G)) (p : DualGroup G → ℝ) (m d n : ℕ)
    (hΓsym : IsSymmetric Γ) (hΓne : Γ.Nonempty)
    (hp_nn : ∀ γ, 0 ≤ p γ)
    (hp_sum : letI : Fintype (DualGroup G) := dualFintype G; ∑ γ : DualGroup G, p γ = 1)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hnd : n ≤ d) (h4m : 4 * m ≤ d)
    (hL2 : l2NormDual G p ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹)
    (hno_cov : ∀ Δ : Finset (DualGroup G), IsCoveredBy (2 * (d : ℝ)) Γ Δ → (∑ γ ∈ Δ, p γ) ≤ (n : ℝ) / (d : ℝ))
    (lam : DualGroup G) (t₁ t₂ : ℕ) (ht₁ : t₁ ≤ m) (ht₂ : t₂ ≤ m) :
    ESharp G t₁ t₂ p (Γ.image (· + lam)) ≤
      (2 : ℝ) ^ (7 * m) * Real.exp (4 * (n : ℝ)) * (d : ℝ) ^ (-((t₁ + t₂ : ℕ) : ℤ)) := by
  letI : Fintype (DualGroup G) := dualFintype G
  by_cases h00 : t₁ = 0 ∧ t₂ = 0
  · rcases h00 with ⟨rfl, rfl⟩
    have hE00 : ESharp G 0 0 p (Γ.image (· + lam)) = 1 := by simp [ESharp]
    rw [hE00]; simp only [add_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * m) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp (4 * (n : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Upper bound on expected ESharp(S(s), Γ + lam)
  have hupper : (∑ s : Fin d → DualGroup G, (∏ i : Fin d, p (s i)) *
      ESharp G t₁ t₂ (fun γ => if γ ∈ Finset.univ.image s then 1 else 0) (Γ.image (· + lam))) ≤
      (4 : ℝ) ^ m * Real.exp (4 * (n : ℝ)) := by
    let gdim : (Fin d → DualGroup G) → ℕ := fun s => d - gammaDim Γ (Finset.univ.image s)
    have hmaps : ∀ s : Fin d → DualGroup G, gdim s ∈ Finset.range (d + 1) := fun s =>
      Finset.mem_range.mpr (by dsimp only [gdim]; omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := gdim) (t := Finset.range (d + 1)) (fun s _ => hmaps s)]
    have hfib : ∀ k ∈ Finset.range (d + 1),
        (∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
          (∏ i : Fin d, p (s i)) *
            ESharp G t₁ t₂ (fun γ => if γ ∈ Finset.univ.image s then 1 else 0) (Γ.image (· + lam))) ≤
        (4 : ℝ) ^ m * ((4 * (n : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      -- Each s in fiber has ESharp ≤ 4^(k + m) by prove_claim_1
      have hE_le : ∀ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
          ESharp G t₁ t₂ (fun γ => if γ ∈ Finset.univ.image s then 1 else 0) (Γ.image (· + lam)) ≤
            (4 : ℝ) ^ (k + m) := by
        intro s hs
        have hgk : d - gammaDim Γ (Finset.univ.image s) = k := (Finset.mem_filter.mp hs).2
        let S := Finset.univ.image s
        have hSc : S.card ≤ d := by
          calc S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
            _ = d := by simp
        have hdimS : HasGammaDim (Γ.image (· + lam)) S (gammaDim Γ S) := by
          obtain ⟨⟨S₀, h1, h2, h3⟩, h4⟩ := hasGammaDim_gammaDim Γ S
          exact ⟨⟨S₀, h1, (isGammaDissociated_translate Γ S₀ lam).mpr h2, h3⟩,
            fun T hT hTd => h4 T hT ((isGammaDissociated_translate Γ T lam).mp hTd)⟩
        have hgle : gammaDim Γ S ≤ S.card := gammaDim_le_card Γ S
        let k' := S.card - gammaDim Γ S
        have hk'le : k' ≤ k := by dsimp only [k', S] at *; omega
        have h1 := prove_claim_1 G (Γ.image (· + lam)) S (gammaDim Γ S) k' m t₁ t₂
          hdimS (by dsimp only [k']; omega) ht₁ ht₂
        exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by omega))
      -- Bound probability of fiber {s | gdim s = k} ≤ n^k / k!
      have hprob_k : (∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
          ∏ i : Fin d, p (s i)) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
        -- For every s with gdim s = k, Bad(s) has cardinality ≥ k!
        let Bad : (Fin d → DualGroup G) → Finset (Fin d) := fun s =>
          Finset.univ.filter (fun j : Fin d =>
            gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))
        have hbad_card : ∀ s : Fin d → DualGroup G,
            gammaDim Γ (Finset.univ.image s) + (Bad s).card = d := by
          intro s
          -- Induction on initial length r ≤ d
          have hpref_ind : ∀ r : ℕ, r ≤ d →
              gammaDim Γ ((Finset.univ.filter (fun i : Fin d => i.val < r)).image s) +
              (Finset.univ.filter (fun j : Fin d => j.val < r ∧
                gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))).card = r := by
            intro r
            induction r with
            | zero =>
              intro _
              have h1 : (Finset.univ.filter (fun i : Fin d => i.val < 0)) = ∅ := by ext i; simp
              have h2 : (Finset.univ.filter (fun j : Fin d => j.val < 0 ∧
                  gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) = ∅ := by
                ext j; simp
              rw [h1, Finset.image_empty, gammaDim_empty, h2, Finset.card_empty]
            | succ r ihr =>
              intro hr
              let jr : Fin d := ⟨r, hr⟩
              have hset_eq : (Finset.univ.filter (fun i : Fin d => i.val < r + 1)).image s =
                  insert (s jr) (initSet s jr) := by
                ext x
                simp only [initSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_insert, jr]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
                  · exact Or.inr ⟨i, hlt, rfl⟩
                  · exact Or.inl (congrArg s (Fin.ext heq))
                · rintro (rfl | ⟨i, hi, rfl⟩)
                  · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
                  · exact ⟨i, by omega, rfl⟩
              have hpref_eq : initSet s jr = (Finset.univ.filter (fun i : Fin d => i.val < r)).image s := rfl
              have hmono : gammaDim Γ (initSet s jr) ≤ gammaDim Γ (insert (s jr) (initSet s jr)) :=
                gammaDim_mono (Finset.subset_insert _ _)
              have hstep_le : gammaDim Γ (insert (s jr) (initSet s jr)) ≤ gammaDim Γ (initSet s jr) + 1 :=
                gammaDim_insert_le Γ (initSet s jr) (s jr)
              have hbad_split : (Finset.univ.filter (fun j : Fin d => j.val < r + 1 ∧
                    gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))).card =
                  (Finset.univ.filter (fun j : Fin d => j.val < r ∧
                    gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))).card +
                  if gammaDim Γ (insert (s jr) (initSet s jr)) = gammaDim Γ (initSet s jr) then 1 else 0 := by
                have hsub_r : (Finset.univ.filter (fun j : Fin d => j.val < r ∧
                    gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) ⊆
                  (Finset.univ.filter (fun j : Fin d => j.val < r + 1 ∧
                    gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) := by
                  intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, by omega, hj.2.2⟩
                by_cases hjb : gammaDim Γ (insert (s jr) (initSet s jr)) = gammaDim Γ (initSet s jr)
                · rw [if_pos hjb]
                  have hins : (Finset.univ.filter (fun j : Fin d => j.val < r + 1 ∧
                      gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) =
                    insert jr (Finset.univ.filter (fun j : Fin d => j.val < r ∧
                      gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jr]
                    constructor
                    · rintro ⟨hlt, heq⟩
                      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
                      · exact Or.inr ⟨h1, heq⟩
                      · exact Or.inl (Fin.ext h2)
                    · rintro (rfl | ⟨h1, h2⟩)
                      · exact ⟨Nat.lt_succ_self r, hjb⟩
                      · exact ⟨by omega, h2⟩
                  rw [hins, Finset.card_insert_of_notMem (by simp [jr])]
                · rw [if_neg hjb, add_zero]
                  congr 1; ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hlt, heq⟩
                    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
                    · exact ⟨h1, heq⟩
                    · have : j = jr := Fin.ext h2
                      subst this; exact False.elim (hjb heq)
                  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              have hih := ihr (by omega)
              rw [hset_eq, hbad_split]
              rw [← hpref_eq] at hih
              split_ifs <;> omega
          have hfull := hpref_ind d le_rfl
          have h1 : (Finset.univ.filter (fun i : Fin d => i.val < d)) = Finset.univ := by
            ext i; simp [i.isLt]
          have h2 : (Finset.univ.filter (fun j : Fin d => j.val < d ∧
              gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) = Bad s := by
            ext j; simp [Bad, j.isLt]
          rw [h1, h2] at hfull; exact hfull
        -- Union bound over J ∈ univ.powersetCard k
        have hsub_biUnion : (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k) ⊆
            ((Finset.univ : Finset (Fin d)).powersetCard k).biUnion (fun J =>
              (Finset.univ : Finset (Fin d → DualGroup G)).filter
                (fun s => ∀ j ∈ J, gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))) := by
          intro s hs
          have hgk : d - gammaDim Γ (Finset.univ.image s) = k := (Finset.mem_filter.mp hs).2
          have hbc : (Bad s).card = k := by
            have := hbad_card s; have hle := gammaDim_le_card Γ (Finset.univ.image s)
            have hsc : (Finset.univ.image s).card ≤ d := by
              calc (Finset.univ.image s).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
                _ = d := by simp
            omega
          rw [Finset.mem_biUnion]
          refine ⟨Bad s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hbc⟩, ?_⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ s, fun j hj => (Finset.mem_filter.mp hj).2⟩
        have hchoose_le : (Nat.choose d k : ℝ) * ((n : ℝ) / (d : ℝ)) ^ k ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
          have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          have hdesc : (Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) ≤ (d : ℝ) ^ k := by
            have h1 : Nat.choose d k * Nat.factorial k = Nat.descFactorial d k := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            have h2 : Nat.descFactorial d k ≤ d ^ k := Nat.descFactorial_le_pow d k
            exact_mod_cast (h1 ▸ h2)
          rw [div_pow, le_div_iff₀ hfac_pos]
          have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
          calc (Nat.choose d k : ℝ) * ((n : ℝ) ^ k / (d : ℝ) ^ k) * (Nat.factorial k : ℝ)
              = ((Nat.choose d k : ℝ) * (Nat.factorial k : ℝ)) / (d : ℝ) ^ k * (n : ℝ) ^ k := by ring
            _ ≤ ((d : ℝ) ^ k / (d : ℝ) ^ k) * (n : ℝ) ^ k := by gcongr
            _ = (n : ℝ) ^ k := by rw [div_self hdk_pos.ne', one_mul]
        have hbiUnion_le : ∀ (A : Finset (Finset (Fin d)))
            (F : Finset (Fin d) → Finset (Fin d → DualGroup G)),
            (∑ s ∈ A.biUnion F, ∏ i : Fin d, p (s i)) ≤
              ∑ J ∈ A, ∑ s ∈ F J, ∏ i : Fin d, p (s i) := by
          intro A F
          induction A using Finset.induction with
          | empty => simp
          | @insert J A hJA ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hJA]
            have hu := Finset.sum_union_inter (s₁ := F J) (s₂ := A.biUnion F)
              (f := fun s : Fin d → DualGroup G => ∏ i : Fin d, p (s i))
            have hnn : 0 ≤ ∑ s ∈ F J ∩ A.biUnion F, ∏ i : Fin d, p (s i) :=
              Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hp_nn _))
            linarith
        calc (∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
                ∏ i : Fin d, p (s i))
            ≤ ∑ s ∈ ((Finset.univ : Finset (Fin d)).powersetCard k).biUnion (fun J =>
                (Finset.univ : Finset (Fin d → DualGroup G)).filter
                  (fun s => ∀ j ∈ J, gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j))),
                ∏ i : Fin d, p (s i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hp_nn _))
          _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
                ∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter
                  (fun s => ∀ j ∈ J, gammaDim Γ (insert (s j) (initSet s j)) = gammaDim Γ (initSet s j)),
                  ∏ i : Fin d, p (s i) :=
              hbiUnion_le _ _
          _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ((n : ℝ) / (d : ℝ)) ^ k := by
              refine Finset.sum_le_sum (fun J hJ => ?_)
              have hJc : J.card = k := (Finset.mem_powersetCard.mp hJ).2
              rw [← hJc]
              exact prob_bad_subset_le Γ p d ((n : ℝ) / (d : ℝ)) hΓsym hΓne hp_nn hp_sum hno_cov (by positivity) d le_rfl J
          _ = (Nat.choose d k : ℝ) * ((n : ℝ) / (d : ℝ)) ^ k := by
              simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := hchoose_le
      calc (∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
              (∏ i : Fin d, p (s i)) *
                ESharp G t₁ t₂ (fun γ => if γ ∈ Finset.univ.image s then 1 else 0) (Γ.image (· + lam)))
          ≤ ∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
              (∏ i : Fin d, p (s i)) * (4 : ℝ) ^ (k + m) :=
            Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hE_le s hs)
              (Finset.prod_nonneg (fun _ _ => hp_nn _)))
        _ = (∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
              ∏ i : Fin d, p (s i)) * (4 : ℝ) ^ (k + m) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * (4 : ℝ) ^ (k + m) :=
            mul_le_mul_of_nonneg_right hprob_k (by positivity)
        _ = (4 : ℝ) ^ m * ((4 * (n : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by
            rw [pow_add, mul_pow]; ring
    calc (∑ k ∈ Finset.range (d + 1),
            ∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => gdim s = k),
              (∏ i : Fin d, p (s i)) *
                ESharp G t₁ t₂ (fun γ => if γ ∈ Finset.univ.image s then 1 else 0) (Γ.image (· + lam)))
        ≤ ∑ k ∈ Finset.range (d + 1), (4 : ℝ) ^ m * ((4 * (n : ℝ)) ^ k / (Nat.factorial k : ℝ)) :=
          Finset.sum_le_sum hfib
      _ = (4 : ℝ) ^ m * ∑ k ∈ Finset.range (d + 1), (4 * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 : ℝ) ^ m * Real.exp (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (d + 1)) (by positivity)
  -- Lower bound on expected ESharp(S(s), Γ + lam) by linearity of expectation + prob_subset_image_ge
  have hlower : (2 : ℝ) ^ (-(5 * (m : ℤ))) * (d : ℝ) ^ (t₁ + t₂) * ESharp G t₁ t₂ p (Γ.image (· + lam)) ≤
      ∑ s : Fin d → DualGroup G, (∏ i : Fin d, p (s i)) *
        ESharp G t₁ t₂ (fun γ => if γ ∈ Finset.univ.image s then 1 else 0) (Γ.image (· + lam)) := by
    simp only [ESharp, h00, ↓reduceIte]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun Δ₁ hΔ₁ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun Δ₂ hΔ₂ => ?_)
    by_cases hcond : Disjoint Δ₁ Δ₂ ∧ (∑ γ ∈ Δ₁, γ) - (∑ γ ∈ Δ₂, γ) ∈ Γ.image (· + lam)
    · simp_rw [if_pos hcond]
      let U := Δ₁ ∪ Δ₂
      have hUc : U.card = t₁ + t₂ := by
        rw [Finset.card_union_of_disjoint hcond.1,
          (Finset.mem_powersetCard.mp hΔ₁).2, (Finset.mem_powersetCard.mp hΔ₂).2]
      have hU1 : 1 ≤ U.card := by omega
      have hU2m : U.card ≤ 2 * m := by omega
      have hprod_ind : ∀ s : Fin d → DualGroup G,
          (∏ γ ∈ U, (if γ ∈ Finset.univ.image s then (1 : ℝ) else 0)) =
            if U ⊆ Finset.univ.image s then 1 else 0 := by
        intro s
        by_cases hsub : U ⊆ Finset.univ.image s
        · rw [if_pos hsub]; exact Finset.prod_eq_one (fun γ hγ => if_pos (hsub hγ))
        · rw [if_neg hsub]
          rw [Finset.not_subset] at hsub
          obtain ⟨γ, hγU, hγnot⟩ := hsub
          exact Finset.prod_eq_zero hγU (if_neg hγnot)
      simp_rw [show ∀ s : Fin d → DualGroup G,
        (∏ γ ∈ Δ₁ ∪ Δ₂, if γ ∈ Finset.univ.image s then (1 : ℝ) else 0) =
          if U ⊆ Finset.univ.image s then (1 : ℝ) else 0 from hprod_ind]
      have hsum_filt : (∑ s : Fin d → DualGroup G,
          (∏ i : Fin d, p (s i)) * (if U ⊆ Finset.univ.image s then (1 : ℝ) else 0)) =
          ∑ s ∈ (Finset.univ : Finset (Fin d → DualGroup G)).filter (fun s => U ⊆ Finset.univ.image s),
            ∏ i : Fin d, p (s i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun s _ => by split_ifs <;> ring)
      rw [hsum_filt, ← hUc]
      exact prob_subset_image_ge p m d hm h4m hp_nn hp_sum hL2 U hU1 hU2m
    · simp_rw [if_neg hcond, mul_zero, Finset.sum_const_zero]; exact le_rfl
  -- Combine hlower and hupper
  have hcomb := le_trans hlower hupper
  have h4m_eq : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have hpos_fac : 0 < (2 : ℝ) ^ (-(5 * (m : ℤ))) * (d : ℝ) ^ (t₁ + t₂) := by positivity
  have hdiv : ESharp G t₁ t₂ p (Γ.image (· + lam)) ≤
      ((4 : ℝ) ^ m * Real.exp (4 * (n : ℝ))) / ((2 : ℝ) ^ (-(5 * (m : ℤ))) * (d : ℝ) ^ (t₁ + t₂)) :=
    (le_div_iff₀' hpos_fac).mpr hcomb
  refine le_trans hdiv (le_of_eq ?_)
  rw [h4m_eq, zpow_neg, show (5 * (m : ℤ)) = ((5 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zpow_neg, zpow_natCast]
  have h25 : (2 : ℝ) ^ (5 * m) ≠ 0 := by positivity
  have hdk : (d : ℝ) ^ (t₁ + t₂) ≠ 0 := pow_ne_zero _ hd_pos.ne'
  have h27 : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (5 * m) = (2 : ℝ) ^ (7 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [← h27]
  field_simp [h25, hdk]

theorem prove_claim_13 : claim_13 := by
  intro G _ _ Γ ω hΓsym hω m d n hm hn hnd h4m hL2
  letI : Fintype (DualGroup G) := dualFintype G
  have hL1_nn : 0 ≤ l1NormDual G ω := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hL1_0 : l1NormDual G ω = 0
  · right
    have hω0 : ∀ γ : DualGroup G, ω γ = 0 := fun γ => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hL1_0 γ (Finset.mem_univ γ)
      exact abs_eq_zero.mp h
    have hE0 : E2m G m ω Γ = 0 := by
      unfold E2m
      refine Finset.sum_eq_zero (fun γ _ => Finset.sum_eq_zero (fun γ' _ => ?_))
      split_ifs
      · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m)) (hω0 _), zero_mul]
      · rfl
    rw [hE0, hL1_0, zero_pow (by omega), mul_zero]
  by_cases hΓ0 : Γ = ∅
  · right
    have hE0 : E2m G m ω Γ = 0 := by
      unfold E2m; simp [hΓ0]
    rw [hE0]; positivity
  have hL1_pos : 0 < l1NormDual G ω := lt_of_le_of_ne hL1_nn (Ne.symm hL1_0)
  have hΓne : Γ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΓ0
  -- Normalize p γ = ω γ / ‖ω‖₁
  set L1 : ℝ := l1NormDual G ω
  let p : DualGroup G → ℝ := fun γ => ω γ / L1
  have hp_nn : ∀ γ, 0 ≤ p γ := fun γ => div_nonneg (hω γ) hL1_pos.le
  have hp_sum : ∑ γ : DualGroup G, p γ = 1 := by
    simp only [p, ← Finset.sum_div]
    have hL1_eq : L1 = ∑ γ : DualGroup G, ω γ := by
      unfold L1 l1NormDual
      exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hω γ))
    rw [← hL1_eq, div_self hL1_pos.ne']
  have hL2p : l2NormDual G p ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ := by
    have hscale : l2NormDual G p = l2NormDual G ω / L1 := by
      unfold l2NormDual
      simp only [p, div_pow, ← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
        Real.sqrt_sq hL1_pos.le]
    rw [hscale, div_le_iff₀ hL1_pos]
    exact hL2
  by_cases hcov : ∃ Δ : Finset (DualGroup G),
      (∑ γ ∈ Δ, ω γ) ≥ ((n : ℝ) / (d : ℝ)) * L1 ∧ IsCoveredBy (2 * (d : ℝ)) Γ Δ
  · exact Or.inl hcov
  right
  push Not at hcov
  have hno_cov : ∀ Δ : Finset (DualGroup G), IsCoveredBy (2 * (d : ℝ)) Γ Δ → (∑ γ ∈ Δ, p γ) ≤ (n : ℝ) / (d : ℝ) := by
    intro Δ hΔ
    have hlt := hcov Δ
    simp only [p, ← Finset.sum_div]
    rw [div_le_iff₀ hL1_pos]
    exact (lt_of_not_ge (fun h => hlt h hΔ)).le
  -- Bound E2m G m p Γ via prove_claim_12 + claim_13_ESharp_bound
  have hEp : E2m G m p Γ ≤
      (2 : ℝ) ^ (13 * m + 6 * n) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) := by
    have hW_pos : 0 < l2NormDual G p := by
      by_contra hnot
      have hW0 : l2NormDual G p = 0 := le_antisymm (not_lt.mp hnot) (Real.sqrt_nonneg _)
      have hp0 : ∀ γ, p γ = 0 := fun γ => by
        have hsq : ∑ γ' : DualGroup G, (p γ') ^ 2 = 0 := by
          unfold l2NormDual at hW0
          rwa [Real.sqrt_eq_zero (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hW0
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq γ (Finset.mem_univ _))
      have : (∑ γ : DualGroup G, p γ) = 0 := Finset.sum_eq_zero (fun γ _ => hp0 γ)
      linarith [hp_sum]
    set W : ℝ := l2NormDual G p
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsup_bd : ∀ t₁ ∈ Finset.range (m + 1), ∀ t₂ ∈ Finset.range (m + 1),
        (⨆ lam : DualGroup G, ESharp G t₁ t₂ p (Γ.image (· + lam))) ≤
          (2 : ℝ) ^ (7 * m) * Real.exp (4 * (n : ℝ)) * (d : ℝ) ^ (-((t₁ + t₂ : ℕ) : ℤ)) := by
      intro t₁ ht₁ t₂ ht₂
      refine ciSup_le (fun lam => claim_13_ESharp_bound Γ p m d n hΓsym hΓne hp_nn hp_sum
        hm hn hnd h4m hL2p hno_cov lam t₁ t₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)))
    have hp_ne : ∃ γ, p γ ≠ 0 := by
      by_contra h
      push Not at h
      have : (∑ γ : DualGroup G, p γ) = 0 := Finset.sum_eq_zero (fun γ _ => h γ)
      linarith [hp_sum]
    have h12 := prove_claim_12 G Γ p hp_nn hp_ne m hm
    -- Plug hsup_bd into h12 and factor the double sum as a square
    set r : ℝ := (W * (d : ℝ)) ^ (-(2 : ℤ))
    have hr_pos : 0 < r := by positivity
    have hmr_ge1 : 1 ≤ (m : ℝ) * r := by
      have hWd : W * (d : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hL2p hd_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at this
      have hsq : (W * (d : ℝ)) ^ 2 ≤ (m : ℝ) := by
        calc (W * (d : ℝ)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hWd 2
          _ = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hWd2_pos : 0 < (W * (d : ℝ)) ^ 2 := by positivity
      have hr_eq : r = ((W * (d : ℝ)) ^ 2)⁻¹ := by
        simp only [r, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      rw [hr_eq, ← div_eq_mul_inv, one_le_div hWd2_pos]
      exact hsq
    have hS_sq : (∑ t ∈ Finset.range (m + 1),
        (W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ)) ^ 2 ≤
        ((m + 1 : ℝ) ^ 2 / (Nat.factorial m : ℝ)) * ((m : ℝ) * r) ^ m := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
        (fun _ => (1 : ℝ))
        (fun t => (W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
      have hterm_le : ∀ t ∈ Finset.range (m + 1),
          ((W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ)) ^ 2 ≤
            ((m : ℝ) * r) ^ m / (Nat.factorial m : ℝ) := by
        intro t ht
        have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hfac_mt_pos : (0 : ℝ) < (Nat.factorial (m - t) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hdesc_le : (Nat.factorial m : ℝ) / (Nat.factorial (m - t) : ℝ) ≤ (m : ℝ) ^ t := by
          rw [div_le_iff₀ hfac_mt_pos]
          have hnat : Nat.factorial m = Nat.descFactorial m t * Nat.factorial (m - t) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial t),
              Nat.choose_mul_factorial_mul_factorial htm]
          have hle : Nat.descFactorial m t ≤ m ^ t := Nat.descFactorial_le_pow m t
          have h1 : (Nat.factorial m : ℝ) = (Nat.descFactorial m t : ℝ) * (Nat.factorial (m - t) : ℝ) := by
            exact_mod_cast hnat
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hfac_mt_pos.le
        have hpow_eq : ((W * (d : ℝ)) ^ (-(t : ℤ))) ^ 2 = r ^ t := by
          have hr_eq : r = ((W * (d : ℝ)) ^ 2)⁻¹ := by
            simp only [r, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
          rw [hr_eq, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm t 2]
        rw [div_pow, Real.sq_sqrt hfac_mt_pos.le, hpow_eq]
        rw [div_le_div_iff₀ hfac_mt_pos hfac_m_pos]
        calc r ^ t * (Nat.factorial m : ℝ)
            = r ^ t * ((Nat.factorial m : ℝ) / (Nat.factorial (m - t) : ℝ)) * (Nat.factorial (m - t) : ℝ) := by
              field_simp [hfac_mt_pos.ne']
          _ ≤ r ^ t * (m : ℝ) ^ t * (Nat.factorial (m - t) : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdesc_le (by positivity)) hfac_mt_pos.le
          _ = ((m : ℝ) * r) ^ t * (Nat.factorial (m - t) : ℝ) := by rw [mul_pow]; ring
          _ ≤ ((m : ℝ) * r) ^ m * (Nat.factorial (m - t) : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hmr_ge1 htm) hfac_mt_pos.le
      calc (∑ t ∈ Finset.range (m + 1),
              (W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ)) ^ 2
          ≤ ((m + 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range (m + 1),
              ((W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ)) ^ 2 := hcs
        _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ _t ∈ Finset.range (m + 1), (((m : ℝ) * r) ^ m / (Nat.factorial m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (Nat.cast_nonneg _)
        _ = ((m + 1 : ℝ) ^ 2 / (Nat.factorial m : ℝ)) * ((m : ℝ) * r) ^ m := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    -- Elementary bounds: m! ≤ 2 * (m/2)^m, 2 * (m+1)^2 ≤ 8^m, exp(4n) ≤ 2^(6n)
    have hfac_half : (Nat.factorial m : ℝ) ≤ 2 * ((m : ℝ) / 2) ^ m := by
      have hind : ∀ k : ℕ, 1 ≤ k → (Nat.factorial k : ℝ) ≤ 2 * ((k : ℝ) / 2) ^ k := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro _
          by_cases hk0 : k = 0
          · subst hk0; simp
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hih := ihk hk1
          have hbinom : 2 * (k : ℝ) ^ k ≤ ((k + 1 : ℝ)) ^ k := by
            have h1 : (k + 1 : ℝ) ^ k = ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) :=
              add_pow (k : ℝ) 1 k
            rw [h1]
            have hmem1 : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
            have hmem2 : k - 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
            have hne12 : k ≠ k - 1 := by omega
            have hsub : ({k, k - 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact hmem1
              · rw [Finset.mem_singleton.mp hx2]; exact hmem2
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j => (k : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) hsub
              (fun j _ _ => mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) j)
                (pow_nonneg zero_le_one _)) (Nat.cast_nonneg _))
            rw [Finset.sum_pair hne12] at hle
            have ht1 : (k : ℝ) ^ k * (1 : ℝ) ^ (k - k) * (Nat.choose k k : ℝ) = (k : ℝ) ^ k := by simp
            have ht2 : (k : ℝ) ^ (k - 1) * (1 : ℝ) ^ (k - (k - 1)) * (Nat.choose k (k - 1) : ℝ) = (k : ℝ) ^ k := by
              have hc : Nat.choose k (k - 1) = k := by
                have h := Nat.choose_symm (show k - 1 ≤ k by omega)
                rw [show k - (k - 1) = 1 by omega] at h
                rw [← h, Nat.choose_one_right]
              rw [one_pow, mul_one, hc, ← pow_succ, show k - 1 + 1 = k by omega]
            rw [ht1, ht2] at hle
            linarith
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          calc ((k : ℝ) + 1) * (Nat.factorial k : ℝ)
              ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) / 2) ^ k) := mul_le_mul_of_nonneg_left hih (by positivity)
            _ = ((k : ℝ) + 1) * (2 * (k : ℝ) ^ k) / (2 : ℝ) ^ k := by rw [div_pow]; ring
            _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k / (2 : ℝ) ^ k := by
                refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbinom (by positivity)) (by positivity)
            _ = 2 * (((k : ℝ) + 1) / 2) ^ (k + 1) := by rw [pow_succ, div_pow]; ring
      exact hind m (by omega)
    have hpoly_le : 2 * ((m : ℝ) + 1) ^ 2 ≤ (8 : ℝ) ^ m := by
      have hind : ∀ k : ℕ, 2 ≤ k → 2 * ((k : ℝ) + 1) ^ 2 ≤ (8 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro hk
          by_cases hk2 : k = 1
          · subst hk2; norm_num
          have hk' : 2 ≤ k := by omega
          have hih := ihk hk'
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
          have hstep : 2 * (((k : ℝ) + 1) + 1) ^ 2 ≤ 8 * (2 * ((k : ℝ) + 1) ^ 2) := by nlinarith [hkR]
          rw [Nat.cast_add, Nat.cast_one, pow_succ (8 : ℝ) k]
          nlinarith [hih, hstep]
      exact hind m hm
    have hexp4n : Real.exp (4 * (n : ℝ)) ≤ (2 : ℝ) ^ (6 * n) := by
      have he4 : Real.exp 4 ≤ (2 : ℝ) ^ 6 := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 4
          _ ≤ (2 : ℝ) ^ 6 := by norm_num
      have h1 : Real.exp (4 * (n : ℝ)) = (Real.exp 4) ^ n := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [h1, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 4).le he4 n
    -- Combine everything!
    have hdouble : (∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
        (W ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
          Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ))) *
          (⨆ lam : DualGroup G, ESharp G t₁ t₂ p (Γ.image (· + lam)))) ≤
        (2 : ℝ) ^ (7 * m) * Real.exp (4 * (n : ℝ)) *
          (∑ t ∈ Finset.range (m + 1),
            (W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ)) ^ 2 := by
      have hle_sum : (∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
          (W ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
            Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ))) *
            (⨆ lam : DualGroup G, ESharp G t₁ t₂ p (Γ.image (· + lam)))) ≤
          ∑ t₁ ∈ Finset.range (m + 1), ∑ t₂ ∈ Finset.range (m + 1),
            (2 : ℝ) ^ (7 * m) * Real.exp (4 * (n : ℝ)) *
              (((W * (d : ℝ)) ^ (-(t₁ : ℤ)) / Real.sqrt (Nat.factorial (m - t₁) : ℝ)) *
               ((W * (d : ℝ)) ^ (-(t₂ : ℤ)) / Real.sqrt (Nat.factorial (m - t₂) : ℝ))) := by
        refine Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => ?_))
        have h1 := mul_le_mul_of_nonneg_left (hsup_bd t₁ ht₁ t₂ ht₂)
          (a := W ^ (-((t₁ + t₂ : ℕ) : ℤ)) /
            Real.sqrt ((Nat.factorial (m - t₁) : ℝ) * (Nat.factorial (m - t₂) : ℝ)))
          (div_nonneg (zpow_nonneg hW_pos.le _) (Real.sqrt_nonneg _))
        refine le_trans h1 (le_of_eq ?_)
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_zpow, mul_zpow]
        have hWsplit : W ^ (-((t₁ + t₂ : ℕ) : ℤ)) = W ^ (-(t₁ : ℤ)) * W ^ (-(t₂ : ℤ)) := by
          rw [← zpow_add₀ hW_pos.ne']; congr 1; push_cast; ring
        have hdsplit : (d : ℝ) ^ (-((t₁ + t₂ : ℕ) : ℤ)) = (d : ℝ) ^ (-(t₁ : ℤ)) * (d : ℝ) ^ (-(t₂ : ℤ)) := by
          rw [← zpow_add₀ hd_pos.ne']; congr 1; push_cast; ring
        rw [hWsplit, hdsplit]; ring
      refine le_trans hle_sum (le_of_eq ?_)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hWr : W ^ (2 * m) * r ^ m = (d : ℝ) ^ (-(2 * (m : ℤ))) := by
      have hr_eq : r = ((W * (d : ℝ)) ^ 2)⁻¹ := by
        simp only [r, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      rw [hr_eq, zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        inv_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hW2m : W ^ (2 * m) ≠ 0 := pow_ne_zero _ hW_pos.ne'
      have hd2m : (d : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hd_pos.ne'
      field_simp [hW2m, hd2m]
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc E2m G m p Γ
        ≤ (2 : ℝ) ^ (4 * m) * ((Nat.factorial m : ℝ) ^ 2) * W ^ (2 * m) *
            ((2 : ℝ) ^ (7 * m) * Real.exp (4 * (n : ℝ)) *
              (∑ t ∈ Finset.range (m + 1),
                (W * (d : ℝ)) ^ (-(t : ℤ)) / Real.sqrt (Nat.factorial (m - t) : ℝ)) ^ 2) :=
          le_trans h12 (mul_le_mul_of_nonneg_left hdouble (by positivity))
      _ ≤ (2 : ℝ) ^ (4 * m) * ((Nat.factorial m : ℝ) ^ 2) * W ^ (2 * m) *
            ((2 : ℝ) ^ (7 * m) * Real.exp (4 * (n : ℝ)) *
              (((m + 1 : ℝ) ^ 2 / (Nat.factorial m : ℝ)) * ((m : ℝ) * r) ^ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_sq (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (11 * m) * Real.exp (4 * (n : ℝ)) * ((m + 1 : ℝ) ^ 2 * (Nat.factorial m : ℝ)) *
            ((m : ℝ) ^ m * (W ^ (2 * m) * r ^ m)) := by
          have h211 : (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (7 * m) = (2 : ℝ) ^ (11 * m) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_pow, sq (Nat.factorial m : ℝ), ← h211]
          field_simp [hfac_pos.ne']
      _ ≤ (2 : ℝ) ^ (11 * m) * (2 : ℝ) ^ (6 * n) * ((m + 1 : ℝ) ^ 2 * (2 * ((m : ℝ) / 2) ^ m)) *
            ((m : ℝ) ^ m * (d : ℝ) ^ (-(2 * (m : ℤ)))) := by
          rw [hWr]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp4n (by positivity))
            (mul_le_mul_of_nonneg_left hfac_half (sq_nonneg _)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (11 * m) * (2 : ℝ) ^ (6 * n) * (2 * ((m : ℝ) + 1) ^ 2 / (2 : ℝ) ^ m) *
            ((m : ℝ) ^ (2 * m) * (d : ℝ) ^ (-(2 * (m : ℤ)))) := by
          rw [div_pow, show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
          ring
      _ ≤ (2 : ℝ) ^ (11 * m) * (2 : ℝ) ^ (6 * n) * ((8 : ℝ) ^ m / (2 : ℝ) ^ m) *
            ((m : ℝ) ^ (2 * m) * (d : ℝ) ^ (-(2 * (m : ℤ)))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact div_le_div_of_nonneg_right hpoly_le (by positivity)
      _ = (2 : ℝ) ^ (13 * m + 6 * n) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) := by
          have h8 : (8 : ℝ) ^ m / (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
            rw [← div_pow, show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, ← pow_mul]
          rw [h8, show (2 : ℝ) ^ (13 * m + 6 * n) = (2 : ℝ) ^ (11 * m) * (2 : ℝ) ^ (6 * n) * (2 : ℝ) ^ (2 * m) by
            rw [← pow_add, ← pow_add]; congr 1; omega]
          ring
  -- Rescale E2m G m ω Γ = L1^(2m) * E2m G m p Γ
  have hscale_E : E2m G m ω Γ = L1 ^ (2 * m) * E2m G m p Γ := by
    unfold E2m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ' _ => ?_)
    split_ifs
    · simp only [p, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hL1m : L1 ^ m ≠ 0 := pow_ne_zero m hL1_pos.ne'
      have h2m : L1 ^ (2 * m) = L1 ^ m * L1 ^ m := by rw [← pow_add]; congr 1; omega
      rw [h2m]; field_simp [hL1m]
    · ring
  rw [hscale_E]
  calc L1 ^ (2 * m) * E2m G m p Γ
      ≤ L1 ^ (2 * m) * ((2 : ℝ) ^ (13 * m + 6 * n) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ))))) :=
        mul_le_mul_of_nonneg_left hEp (pow_nonneg hL1_pos.le _)
    _ = (2 : ℝ) ^ (13 * m + 6 * n) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) * L1 ^ (2 * m) := by ring

-- ============================================================
-- Proof of claim_14 (Theorem 4.1: improved relative covering)
-- ============================================================

private lemma DeltaEtaSet_symmetric {G : Type*} [AddCommGroup G] [Fintype G]
    (ε : ℝ) (B : Finset G) :
    IsSymmetric (DeltaEtaSet G ε B) := by
  intro γ hγ
  simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
  have hconj : fourierTransform G (fun x => if x ∈ B then (1 : ℂ) else 0) (-γ) =
      star (fourierTransform G (fun x => if x ∈ B then (1 : ℂ) else 0) γ) := by
    simp only [fourierTransform, star_sum, star_mul']
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hneg : evalChar (-γ) x = star (evalChar γ x) := by
      have h1 : evalChar (-γ) x * evalChar γ x = 1 := by
        rw [← evalChar_add_left, neg_add_cancel, evalChar_zero_left]
      have h2 : star (evalChar γ x) * evalChar γ x = 1 := by
        rw [Complex.star_def, Complex.conj_mul', evalChar_norm]; simp
      have hne : evalChar γ x ≠ 0 := by
        intro h0; have := evalChar_norm γ x; rw [h0, norm_zero] at this; norm_num at this
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    rw [hneg]
    split_ifs <;> simp
  rw [hconj, norm_star]
  exact hγ

private lemma zero_mem_DeltaEtaSet {G : Type*} [AddCommGroup G] [Fintype G]
    {ε : ℝ} (hε : ε ≤ 1) (B : Finset G) :
    (0 : DualGroup G) ∈ DeltaEtaSet G ε B := by
  simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and]
  let fB : G → ℂ := fun x => if x ∈ B then 1 else 0
  have hl1 : l1Norm G fB = (B.card : ℝ) := by
    simp only [l1Norm, fB]
    trans ∑ x : G, if x ∈ B then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have hft0 : fourierTransform G fB 0 = (B.card : ℂ) := by
    simp only [fourierTransform, fB, evalChar_zero_left, mul_one]
    trans ∑ x : G, if x ∈ B then (1 : ℂ) else 0
    · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
  change ε * l1Norm G fB ≤ ‖fourierTransform G fB 0‖
  rw [hl1, hft0, Complex.norm_natCast]
  have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma isCoveredBy_of_card_le {G : Type*} [AddCommGroup G]
    {Γ S : Finset (DualGroup G)} {d : ℝ}
    (h0Γ : (0 : DualGroup G) ∈ Γ) (hcard : (S.card : ℝ) ≤ d) :
    IsCoveredBy d Γ S := by
  refine ⟨S, hcard, fun s hs => ⟨0, h0Γ, 0, h0Γ, s, ?_, by abel⟩⟩
  refine ⟨fun l => if l = s then 1 else 0, fun l _ => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [← Finset.add_sum_erase S _ hs]
  dsimp only
  rw [if_pos rfl, one_smul]
  have hz : (∑ l ∈ S.erase s, (if l = s then (1 : ℤ) else 0) • l) = 0 :=
    Finset.sum_eq_zero (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
  rw [hz, add_zero]

private lemma corrected_lemma_4_1 {G : Type*} [AddCommGroup G] [Fintype G]
    (B : Finset G) (f : B → ℂ) (η ε : ℝ)
    (hBne : B.Nonempty) (hfne : ∃ x : B, f x ≠ 0)
    (hη0 : 0 < η) (hε0 : 0 ≤ ε)
    (ω : DualGroup G → ℝ) (hω_nn : ∀ γ, 0 ≤ ω γ)
    (hω_supp : ∀ γ, ω γ ≠ 0 → γ ∈ DeltaEtaFun G η (extendZero B f))
    (m : ℕ) (hm : 1 ≤ m) :
    let fExt : G → ℂ := extendZero B f
    let α : ℝ := l1Norm B f / (linfNorm B f * (B.card : ℝ))
    E2m G m ω (DeltaEtaSet G ε B) ≥
      (l1NormDual G ω) ^ (2 * m) * (η ^ (2 * m) * α - ε) := by
  letI : Fintype (DualGroup G) := dualFintype G
  intro fExt α
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  obtain ⟨x₀, hx₀⟩ := hfne
  have hl1_pos : 0 < l1Norm B f := by
    unfold l1Norm
    have hlt : 0 < ‖f x₀‖ := norm_pos_iff.mpr hx₀
    have hle : ‖f x₀‖ ≤ ∑ x : B, ‖f x‖ :=
      Finset.single_le_sum (f := fun x : B => ‖f x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x₀)
    linarith
  have hlinf_pos : 0 < linfNorm B f :=
    lt_of_lt_of_le (norm_pos_iff.mpr hx₀) (le_linfNorm f x₀)
  have hl1_ext : l1Norm G fExt = l1Norm B f := by
    unfold l1Norm fExt extendZero
    have h1 : (∑ x : G, ‖if hx : x ∈ B then f ⟨x, hx⟩ else 0‖) =
        ∑ x ∈ B, ‖if hx : x ∈ B then f ⟨x, hx⟩ else 0‖ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => ?_)
      simp [hx]
    rw [h1, ← Finset.sum_coe_sort B (fun x => ‖if hx : x ∈ B then f ⟨x, hx⟩ else 0‖)]
    refine Finset.sum_congr rfl (fun x _ => by simp [x.prop])
  -- Phase alignment c γ * f̂(γ) = |f̂(γ)|, ‖c γ‖ = 1
  let c : DualGroup G → ℂ := fun γ =>
    if fourierTransform G fExt γ = 0 then 1
    else star (fourierTransform G fExt γ) / (‖fourierTransform G fExt γ‖ : ℂ)
  have hc_norm : ∀ γ : DualGroup G, ‖c γ‖ = 1 := by
    intro γ
    simp only [c]
    split_ifs with h0
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_pos_iff.mpr h0).ne']
  have hc_mul : ∀ γ : DualGroup G, c γ * fourierTransform G fExt γ = (‖fourierTransform G fExt γ‖ : ℂ) := by
    intro γ
    simp only [c]
    split_ifs with h0
    · rw [h0, mul_zero, norm_zero, Complex.ofReal_zero]
    · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
        show ((‖fourierTransform G fExt γ‖ : ℂ) ^ 2) =
          (‖fourierTransform G fExt γ‖ : ℂ) * (‖fourierTransform G fExt γ‖ : ℂ) by rw [sq]]
      have hne : (‖fourierTransform G fExt γ‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      exact mul_div_cancel_right₀ _ hne
  let g : G → ℂ := fun x => ∑ γ : DualGroup G, c γ * (ω γ : ℂ) * evalChar γ x
  -- Lower bound ∑ x : B, ‖f x‖ * ‖g x.val‖ ≥ η * l1Norm B f * l1NormDual G ω
  have hinner_ge : η * l1Norm B f * l1NormDual G ω ≤ ∑ x : B, ‖f x‖ * ‖g x.val‖ := by
    have hsum_id : (∑ x : B, f x * g x.val) = ((∑ γ : DualGroup G, ω γ * ‖fourierTransform G fExt γ‖ : ℝ) : ℂ) := by
      have h1 : (∑ x : B, f x * g x.val) = ∑ x : G, fExt x * g x := by
        have hsub : (∑ x : G, fExt x * g x) = ∑ x ∈ B, fExt x * g x := by
          symm; refine Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => by simp [fExt, extendZero, hx])
        rw [hsub, ← Finset.sum_coe_sort B (fun x => fExt x * g x)]
        refine Finset.sum_congr rfl (fun x _ => by simp [fExt, extendZero, x.prop])
      rw [h1]
      calc (∑ x : G, fExt x * ∑ γ : DualGroup G, c γ * (ω γ : ℂ) * evalChar γ x)
          = ∑ x : G, ∑ γ : DualGroup G, (c γ * (ω γ : ℂ)) * (fExt x * evalChar γ x) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun γ _ => by ring)
        _ = ∑ γ : DualGroup G, (c γ * (ω γ : ℂ)) * fourierTransform G fExt γ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun γ _ => by rw [← Finset.mul_sum]; rfl)
        _ = ∑ γ : DualGroup G, ((ω γ * ‖fourierTransform G fExt γ‖ : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl (fun γ _ => ?_)
            rw [mul_comm (c γ), mul_assoc, hc_mul γ, Complex.ofReal_mul]
        _ = ((∑ γ : DualGroup G, ω γ * ‖fourierTransform G fExt γ‖ : ℝ) : ℂ) :=
            (Complex.ofReal_sum _ _).symm
    have hre_ge : η * l1Norm B f * l1NormDual G ω ≤ ∑ γ : DualGroup G, ω γ * ‖fourierTransform G fExt γ‖ := by
      have hl1d : l1NormDual G ω = ∑ γ : DualGroup G, ω γ := by
        unfold l1NormDual; exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hω_nn γ))
      rw [hl1d, Finset.mul_sum]
      refine Finset.sum_le_sum (fun γ _ => ?_)
      by_cases h0 : ω γ = 0
      · rw [h0]; simp
      · have hmem := hω_supp γ h0
        simp only [DeltaEtaFun, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hl1_ext] at hmem
        calc η * l1Norm B f * ω γ = ω γ * (η * l1Norm B f) := by ring
          _ ≤ ω γ * ‖fourierTransform G fExt γ‖ := mul_le_mul_of_nonneg_left hmem (hω_nn γ)
    have hnorm_le : ‖∑ x : B, f x * g x.val‖ ≤ ∑ x : B, ‖f x‖ * ‖g x.val‖ := by
      calc ‖∑ x : B, f x * g x.val‖ ≤ ∑ x : B, ‖f x * g x.val‖ := norm_sum_le _ _
        _ = ∑ x : B, ‖f x‖ * ‖g x.val‖ := Finset.sum_congr rfl (fun x _ => norm_mul _ _)
    rw [hsum_id, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg (fun γ _ => mul_nonneg (hω_nn γ) (norm_nonneg _)))] at hnorm_le
    exact le_trans hre_ge hnorm_le
  -- Jensen with weights w x = ‖f x‖ / l1Norm B f for convex function t ↦ t^(2m)
  have hjensen : (η * l1NormDual G ω) ^ (2 * m) * l1Norm B f ≤
      linfNorm B f * ∑ x : B, ‖g x.val‖ ^ (2 * m) := by
    let w : B → ℝ := fun x => ‖f x‖ / l1Norm B f
    have hw_nn : ∀ x ∈ (Finset.univ : Finset B), 0 ≤ w x := fun x _ => div_nonneg (norm_nonneg _) hl1_pos.le
    have hw_sum : ∑ x ∈ (Finset.univ : Finset B), w x = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hl1_pos.ne'
    have hconv := (convexOn_pow (2 * m)).map_sum_le hw_nn hw_sum (fun x _ => norm_nonneg (g x.val))
    simp only [smul_eq_mul] at hconv
    have hlhs : η * l1NormDual G ω ≤ ∑ x : B, w x * ‖g x.val‖ := by
      have h1 : (∑ x : B, w x * ‖g x.val‖) = (∑ x : B, ‖f x‖ * ‖g x.val‖) / l1Norm B f := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun x _ => by simp only [w]; ring)
      rw [h1, le_div_iff₀ hl1_pos]
      linarith
    have hpow_le : (η * l1NormDual G ω) ^ (2 * m) ≤ ∑ x : B, w x * ‖g x.val‖ ^ (2 * m) :=
      le_trans (pow_le_pow_left₀ (mul_nonneg hη0.le (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) hlhs (2 * m)) hconv
    have hmul := mul_le_mul_of_nonneg_right hpow_le hl1_pos.le
    have hrhs_eq : (∑ x : B, w x * ‖g x.val‖ ^ (2 * m)) * l1Norm B f = ∑ x : B, ‖f x‖ * ‖g x.val‖ ^ (2 * m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => by simp only [w]; field_simp [hl1_pos.ne'])
    rw [hrhs_eq] at hmul
    refine le_trans hmul ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (le_linfNorm f x) (pow_nonneg (norm_nonneg _) _))
  -- Expand ∑ x : B, ‖g x.val‖^(2m) ≤ |B| * E2m + ε * |B| * ‖ω‖₁^(2m)
  have hmoment_le : (∑ x : B, ‖g x.val‖ ^ (2 * m)) ≤
      (B.card : ℝ) * E2m G m ω (DeltaEtaSet G ε B) +
      ε * (B.card : ℝ) * (l1NormDual G ω) ^ (2 * m) := by
    have hC_eq : ((∑ x : B, ‖g x.val‖ ^ (2 * m) : ℝ) : ℂ) =
        ∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
          ((∏ i : Fin m, c (γ i) * (ω (γ i) : ℂ)) * (∏ j : Fin m, star (c (γ' j)) * (ω (γ' j) : ℂ))) *
            fourierTransform G (fun x => if x ∈ B then 1 else 0) ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j)) := by
      have hterm_C : ∀ x : G, ((‖g x‖ ^ (2 * m) : ℝ) : ℂ) = (g x) ^ m * (star (g x)) ^ m := by
        intro x
        rw [pow_mul, Complex.ofReal_pow, ← mul_pow]
        congr 1
        rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
      have hsum_B : ((∑ x : B, ‖g x.val‖ ^ (2 * m) : ℝ) : ℂ) =
          ∑ x : G, (if x ∈ B then (1 : ℂ) else 0) * ((g x) ^ m * (star (g x)) ^ m) := by
        rw [Complex.ofReal_sum]
        simp_rw [hterm_C]
        have hsub : (∑ x : G, (if x ∈ B then (1 : ℂ) else 0) * ((g x) ^ m * (star (g x)) ^ m)) =
            ∑ x ∈ B, (g x) ^ m * (star (g x)) ^ m := by
          trans ∑ x : G, if x ∈ B then (g x) ^ m * (star (g x)) ^ m else 0
          · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsub, ← Finset.sum_coe_sort B (fun x => (g x) ^ m * (star (g x)) ^ m)]
      rw [hsum_B]
      have hgm : ∀ x : G, (g x) ^ m =
          ∑ γ : Fin m → DualGroup G, (∏ i : Fin m, c (γ i) * (ω (γ i) : ℂ)) * evalChar (∑ i : Fin m, γ i) x := by
        intro x
        simp only [g, Fintype.sum_pow]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [Finset.prod_mul_distrib]
        congr 1
        have hprod_eval : ∀ (s : Finset (Fin m)),
            (∏ i ∈ s, evalChar (γ i) x) = evalChar (∑ i ∈ s, γ i) x := by
          intro s
          induction s using Finset.induction with
          | empty => simp [evalChar_zero_left]
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, evalChar_add_left, ih]
        exact hprod_eval Finset.univ
      have hgm_star : ∀ x : G, (star (g x)) ^ m =
          ∑ γ' : Fin m → DualGroup G,
            (∏ j : Fin m, star (c (γ' j)) * (ω (γ' j) : ℂ)) * star (evalChar (∑ j : Fin m, γ' j) x) := by
        intro x
        rw [← star_pow, hgm x, star_sum]
        refine Finset.sum_congr rfl (fun γ' _ => ?_)
        rw [star_mul, mul_comm, star_prod]
        congr 1
        refine Finset.prod_congr rfl (fun j _ => by
          rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal])
      simp_rw [hgm, hgm_star]
      have hrew : ∀ x : G,
          (if x ∈ B then (1 : ℂ) else 0) *
            ((∑ γ : Fin m → DualGroup G, (∏ i : Fin m, c (γ i) * (ω (γ i) : ℂ)) * evalChar (∑ i : Fin m, γ i) x) *
             (∑ γ' : Fin m → DualGroup G, (∏ j : Fin m, star (c (γ' j)) * (ω (γ' j) : ℂ)) * star (evalChar (∑ j : Fin m, γ' j) x))) =
          ∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
            ((∏ i : Fin m, c (γ i) * (ω (γ i) : ℂ)) * (∏ j : Fin m, star (c (γ' j)) * (ω (γ' j) : ℂ))) *
              ((if x ∈ B then (1 : ℂ) else 0) * evalChar ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j)) x) := by
        intro x
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ' _ => ?_)
        have hsub_eval : evalChar (∑ i : Fin m, γ i) x * star (evalChar (∑ j : Fin m, γ' j) x) =
            evalChar ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j)) x := by
          have h1 : evalChar (∑ i : Fin m, γ i) x =
              evalChar ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j)) x * evalChar (∑ j : Fin m, γ' j) x := by
            rw [← evalChar_add_left, sub_add_cancel]
          rw [h1, mul_assoc, Complex.star_def, Complex.mul_conj', evalChar_norm]; simp
        calc (if x ∈ B then (1 : ℂ) else 0) *
              (((∏ i : Fin m, c (γ i) * ↑(ω (γ i))) * evalChar (∑ i : Fin m, γ i) x) *
                ((∏ j : Fin m, star (c (γ' j)) * ↑(ω (γ' j))) * star (evalChar (∑ j : Fin m, γ' j) x)))
            = ((∏ i : Fin m, c (γ i) * ↑(ω (γ i))) * (∏ j : Fin m, star (c (γ' j)) * ↑(ω (γ' j)))) *
              ((if x ∈ B then (1 : ℂ) else 0) * (evalChar (∑ i : Fin m, γ i) x * star (evalChar (∑ j : Fin m, γ' j) x))) := by ring
          _ = _ := by rw [hsub_eval]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ' _ => ?_)
      rw [← Finset.mul_sum]; rfl
    have hnorm_sum : (∑ x : B, ‖g x.val‖ ^ (2 * m)) ≤
        ∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
          (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) *
            ‖fourierTransform G (fun x => if x ∈ B then 1 else 0) ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j))‖ := by
      have h1 : (∑ x : B, ‖g x.val‖ ^ (2 * m)) = ‖((∑ x : B, ‖g x.val‖ ^ (2 * m) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _))]
      rw [h1, hC_eq]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun γ _ => ?_))
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun γ' _ => ?_))
      rw [norm_mul, norm_mul, norm_prod, norm_prod]
      have hp1 : (∏ i : Fin m, ‖c (γ i) * (ω (γ i) : ℂ)‖) = ∏ i : Fin m, ω (γ i) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [norm_mul, hc_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hω_nn _)]
      have hp2 : (∏ j : Fin m, ‖star (c (γ' j)) * (ω (γ' j) : ℂ)‖) = ∏ j : Fin m, ω (γ' j) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [norm_mul, norm_star, hc_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hω_nn _)]
      rw [hp1, hp2]
    have hft_le_B : ∀ γ : DualGroup G, ‖fourierTransform G (fun x => if x ∈ B then 1 else 0) γ‖ ≤ (B.card : ℝ) := by
      intro γ
      calc ‖∑ x : G, (if x ∈ B then (1 : ℂ) else 0) * evalChar γ x‖
          ≤ ∑ x : G, ‖(if x ∈ B then (1 : ℂ) else 0) * evalChar γ x‖ := norm_sum_le _ _
        _ = ∑ x : G, if x ∈ B then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            split_ifs <;> simp [evalChar_norm]
        _ = (B.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
    have hl1_B : l1Norm G (fun x => if x ∈ B then (1 : ℂ) else 0) = (B.card : ℝ) := by
      unfold l1Norm
      trans ∑ x : G, if x ∈ B then (1 : ℝ) else 0
      · refine Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ B <;> simp [hx])
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsplit_le : (∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
        (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) *
          ‖fourierTransform G (fun x => if x ∈ B then 1 else 0) ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j))‖) ≤
        (B.card : ℝ) * E2m G m ω (DeltaEtaSet G ε B) +
        ε * (B.card : ℝ) * (l1NormDual G ω) ^ (2 * m) := by
      have htot : (l1NormDual G ω) ^ (2 * m) =
          ∑ γ : Fin m → DualGroup G, ∑ γ' : Fin m → DualGroup G,
            (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) := by
        have hl1d : l1NormDual G ω = ∑ γ : DualGroup G, ω γ := by
          unfold l1NormDual; exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hω_nn γ))
        rw [hl1d, two_mul, pow_add, Fintype.sum_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun γ _ => by rw [Finset.mul_sum])
      rw [htot]
      unfold E2m
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun γ _ => Finset.sum_le_sum (fun γ' _ => ?_))
      have hp_nn : 0 ≤ (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) :=
        mul_nonneg (Finset.prod_nonneg (fun _ _ => hω_nn _)) (Finset.prod_nonneg (fun _ _ => hω_nn _))
      by_cases hmem : (∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j) ∈ DeltaEtaSet G ε B
      · rw [if_pos hmem]
        have h1 : (∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j)) *
            ‖fourierTransform G (fun x => if x ∈ B then 1 else 0) ((∑ i : Fin m, γ i) - (∑ j : Fin m, γ' j))‖ ≤
            (B.card : ℝ) * ((∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j))) := by
          rw [mul_comm (B.card : ℝ)]
          exact mul_le_mul_of_nonneg_left (hft_le_B _) hp_nn
        have h2 : 0 ≤ ε * (B.card : ℝ) * ((∏ i : Fin m, ω (γ i)) * (∏ j : Fin m, ω (γ' j))) := by
          exact mul_nonneg (mul_nonneg hε0 hBpos.le) hp_nn
        linarith
      · rw [if_neg hmem, mul_zero, zero_add]
        simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and, hl1_B, not_le] at hmem
        have h1 := mul_le_mul_of_nonneg_left hmem.le hp_nn
        linarith
    exact le_trans hnorm_sum hsplit_le
  -- Combine hjensen and hmoment_le
  have hcomb : (η * l1NormDual G ω) ^ (2 * m) * l1Norm B f ≤
      linfNorm B f * ((B.card : ℝ) * E2m G m ω (DeltaEtaSet G ε B) +
        ε * (B.card : ℝ) * (l1NormDual G ω) ^ (2 * m)) :=
    le_trans hjensen (mul_le_mul_of_nonneg_left hmoment_le hlinf_pos.le)
  have hden_pos : 0 < linfNorm B f * (B.card : ℝ) := mul_pos hlinf_pos hBpos
  have hα_mul : α * (linfNorm B f * (B.card : ℝ)) = l1Norm B f := div_mul_cancel₀ _ hden_pos.ne'
  rw [mul_pow] at hcomb
  have hrew : (l1NormDual G ω) ^ (2 * m) * (η ^ (2 * m) * α - ε) * (linfNorm B f * (B.card : ℝ)) ≤
      E2m G m ω (DeltaEtaSet G ε B) * (linfNorm B f * (B.card : ℝ)) := by
    calc (l1NormDual G ω) ^ (2 * m) * (η ^ (2 * m) * α - ε) * (linfNorm B f * (B.card : ℝ))
        = η ^ (2 * m) * (l1NormDual G ω) ^ (2 * m) * (α * (linfNorm B f * (B.card : ℝ))) -
            linfNorm B f * (ε * (B.card : ℝ) * (l1NormDual G ω) ^ (2 * m)) := by ring
      _ = η ^ (2 * m) * (l1NormDual G ω) ^ (2 * m) * l1Norm B f -
            linfNorm B f * (ε * (B.card : ℝ) * (l1NormDual G ω) ^ (2 * m)) := by rw [hα_mul]
      _ ≤ linfNorm B f * ((B.card : ℝ) * E2m G m ω (DeltaEtaSet G ε B)) := by linarith
      _ = E2m G m ω (DeltaEtaSet G ε B) * (linfNorm B f * (B.card : ℝ)) := by ring
  exact le_of_mul_le_mul_right hrew hden_pos

private lemma claim_14_contradiction {G : Type*} [AddCommGroup G] [Fintype G]
    (B : Finset G) (f : B → ℂ) (η ε : ℝ) (p' : DualGroup G → ℝ) (m d : ℕ)
    (hBne : B.Nonempty) (hfne : ∃ x : B, f x ≠ 0)
    (hη0 : 0 < η) (hε0 : 0 ≤ ε)
    (hα_pos : 0 < l1Norm B f / (linfNorm B f * (B.card : ℝ)))
    (hcalLη_ge2 : 2 ≤ calL η)
    (hm_ge2 : 2 ≤ m) (hm_eq : (m : ℝ) = calL (l1Norm B f / (linfNorm B f * (B.card : ℝ))))
    (hε1 : ε ≤ Real.exp (-8 * calL η * calL (l1Norm B f / (linfNorm B f * (B.card : ℝ)))))
    (hd_ge : (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹ ≤ (d : ℝ))
    (hp'_nn : ∀ γ, 0 ≤ p' γ)
    (hp'_supp : ∀ γ, p' γ ≠ 0 → γ ∈ DeltaEtaFun G η (extendZero B f))
    (hl1_p'_pos : 0 < l1NormDual G p')
    (hE_ub : E2m G m p' (DeltaEtaSet G ε B) ≤
      (2 : ℝ) ^ (13 * m + 6 * m) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) *
        (l1NormDual G p') ^ (2 * m)) :
    False := by
  let α : ℝ := l1Norm B f / (linfNorm B f * (B.card : ℝ))
  have hm_eq' : (m : ℝ) = calL α := hm_eq
  have h41 := corrected_lemma_4_1 B f η ε hBne hfne hη0 hε0 p' hp'_nn hp'_supp m (by omega)
  have hε_small : ε ≤ (1 / 2 : ℝ) * η ^ (2 * m) * α := by
    have hlog_η : Real.log (1 / η) ≤ calL η - 2 := by
      unfold calL; linarith [Int.le_ceil (Real.log (1 / η))]
    have hlog_α : Real.log (1 / α) ≤ (m : ℝ) - 2 := by
      rw [hm_eq']; unfold calL; linarith [Int.le_ceil (Real.log (1 / α))]
    have hη_pow : Real.exp (-(2 * (m : ℝ) * Real.log (1 / η))) = η ^ (2 * m) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg,
        show 2 * (m : ℝ) * Real.log η = ((2 * m : ℕ) : ℝ) * Real.log η by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hη0]
    have hα_exp : Real.exp (-Real.log (1 / α)) = α := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα_pos]
    have hhalf_exp : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    have hrhs_eq : (1 / 2 : ℝ) * η ^ (2 * m) * α =
        Real.exp (-Real.log 2 - 2 * (m : ℝ) * Real.log (1 / η) - Real.log (1 / α)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, hhalf_exp, hη_pow, hα_exp]
    rw [hrhs_eq]
    refine le_trans hε1 (Real.exp_le_exp.mpr ?_)
    rw [← hm_eq]
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    nlinarith [hcalLη_ge2, hlog_η, hlog_α]
  have hE_lb : (l1NormDual G p') ^ (2 * m) * ((1 / 2 : ℝ) * η ^ (2 * m) * α) ≤
      E2m G m p' (DeltaEtaSet G ε B) := by
    have h1 : (1 / 2 : ℝ) * η ^ (2 * m) * α ≤ η ^ (2 * m) * α - ε := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg hl1_p'_pos.le _)) h41
  have hcomb := le_trans hE_lb hE_ub
  have hpow_pos : 0 < (l1NormDual G p') ^ (2 * m) := pow_pos hl1_p'_pos _
  have hcancel : (1 / 2 : ℝ) * η ^ (2 * m) * α ≤
      (2 : ℝ) ^ (13 * m + 6 * m) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) := by
    have h1 : ((1 / 2 : ℝ) * η ^ (2 * m) * α) * (l1NormDual G p') ^ (2 * m) ≤
        ((2 : ℝ) ^ (13 * m + 6 * m) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ))))) *
          (l1NormDual G p') ^ (2 * m) := by linarith
    exact le_of_mul_le_mul_right h1 hpow_pos
  have hα_inv : α⁻¹ ≤ (2 : ℝ) ^ (2 * m) := by
    have hlog_α : Real.log (1 / α) ≤ (m : ℝ) := by
      rw [hm_eq']; unfold calL; linarith [Int.le_ceil (Real.log (1 / α))]
    have h1 : α⁻¹ ≤ Real.exp (m : ℝ) := by
      rw [← one_div, ← Real.exp_log (one_div_pos.mpr hα_pos)]
      exact Real.exp_le_exp.mpr hlog_α
    refine le_trans h1 ?_
    have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul]; simp
    have he4 : Real.exp 1 ≤ 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
    rw [hexp_m, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he4 m
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
  have hd_pow : (2 : ℝ) ^ (22 * m) * (m : ℝ) ^ (2 * m) * (η⁻¹) ^ (2 * m) ≤ (d : ℝ) ^ (2 * m) := by
    have h1 := pow_le_pow_left₀ (by positivity) hd_ge (2 * m)
    rw [mul_pow, mul_pow, ← pow_mul] at h1
    have : 11 * (2 * m) = 22 * m := by omega
    rwa [this] at h1
  have hcontr : (2 : ℝ) ^ (13 * m + 6 * m) * ((m : ℝ) ^ (2 * m)) * ((d : ℝ) ^ (-(2 * (m : ℤ)))) <
      (1 / 2 : ℝ) * η ^ (2 * m) * α := by
    rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hd_pos (2 * m))]
    have h2_19 : (2 : ℝ) ^ (13 * m + 6 * m) = (2 : ℝ) ^ (19 * m) := by congr 1; omega
    rw [h2_19]
    have hstrict : (2 : ℝ) ^ (19 * m) < (1 / 2 : ℝ) * (2 : ℝ) ^ (22 * m) * (2 : ℝ) ^ (-(2 * (m : ℤ))) := by
      rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have h20 : (2 : ℝ) ^ (22 * m) * ((2 : ℝ) ^ (2 * m))⁻¹ = (2 : ℝ) ^ (20 * m) := by
        have : (2 : ℝ) ^ (22 * m) = (2 : ℝ) ^ (20 * m) * (2 : ℝ) ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        rw [this, mul_inv_cancel_right₀ (by positivity)]
      rw [mul_assoc, h20]
      have hlt : (2 : ℝ) ^ (19 * m + 1) < (2 : ℝ) ^ (20 * m) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hlt
      linarith
    have hα_ge : (2 : ℝ) ^ (-(2 * (m : ℤ))) ≤ α := by
      rw [zpow_neg, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [← inv_inv α]
      exact inv_anti₀ (inv_pos.mpr hα_pos) hα_inv
    have hη_cancel : η ^ (2 * m) * (η⁻¹) ^ (2 * m) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hη0.ne', one_pow]
    have hRHS_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (22 * m) * (2 : ℝ) ^ (-(2 * (m : ℤ))) * (m : ℝ) ^ (2 * m) ≤
        (1 / 2 : ℝ) * η ^ (2 * m) * α * (d : ℝ) ^ (2 * m) := by
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (22 * m) * (2 : ℝ) ^ (-(2 * (m : ℤ))) * (m : ℝ) ^ (2 * m)
          = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (m : ℤ))) *
              ((η ^ (2 * m) * (η⁻¹) ^ (2 * m)) * ((2 : ℝ) ^ (22 * m) * (m : ℝ) ^ (2 * m))) := by
            rw [hη_cancel]; ring
        _ = (1 / 2 : ℝ) * η ^ (2 * m) * (2 : ℝ) ^ (-(2 * (m : ℤ))) *
              ((2 : ℝ) ^ (22 * m) * (m : ℝ) ^ (2 * m) * (η⁻¹) ^ (2 * m)) := by ring
        _ ≤ (1 / 2 : ℝ) * η ^ (2 * m) * α * (d : ℝ) ^ (2 * m) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hα_ge (by positivity)) hd_pow
              (by positivity) (by positivity)
    have hm2m_pos : (0 : ℝ) < (m : ℝ) ^ (2 * m) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hlt_m := mul_lt_mul_of_pos_right hstrict hm2m_pos
    linarith
  linarith

private lemma claim_14_l2_bound {G : Type} [AddCommGroup G] [Fintype G]
    (p' : DualGroup G → ℝ) (η : ℝ) (m M d : ℕ)
    (hη0 : 0 < η) (hM_pos : 0 < M) (hd_posN : 0 < d)
    (hp'_nn : ∀ γ, 0 ≤ p' γ)
    (hp'_le_top : ∀ γ : DualGroup G, p' γ ≤ (2 : ℝ) ^ (-(12 : ℤ)) * η / (M : ℝ))
    (hl1_p'_ge : (3 / 4 : ℝ) ≤ l1NormDual G p')
    (hM_ge : (2 : ℝ) ^ 12 * (m : ℝ) * η⁻¹ ≤ (M : ℝ))
    (hd_le : (d : ℝ) ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹) :
    l2NormDual G p' ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * l1NormDual G p' := by
  letI : Fintype (DualGroup G) := dualFintype G
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_posN
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hl1_p'_pos : 0 < l1NormDual G p' := by linarith
  have hL2_sq : (l2NormDual G p') ^ 2 ≤ ((2 : ℝ) ^ (-(12 : ℤ)) * η / (M : ℝ)) * l1NormDual G p' := by
    unfold l2NormDual
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    have hl1_eq : l1NormDual G p' = ∑ γ : DualGroup G, p' γ := by
      unfold l1NormDual; exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hp'_nn γ))
    rw [hl1_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hp'_le_top γ) (hp'_nn γ)
  have hcore : (2 : ℝ) ^ (-(12 : ℤ)) * η * (d : ℝ) ^ 2 ≤ (m : ℝ) * (M : ℝ) * l1NormDual G p' := by
    have hd2 : (d : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹) ^ 2 :=
      pow_le_pow_left₀ hd_pos.le hd_le 2
    have hLHS : (2 : ℝ) ^ (-(12 : ℤ)) * η * (d : ℝ) ^ 2 ≤
        (25 / 16 : ℝ) * (2 : ℝ) ^ 10 * (m : ℝ) ^ 2 * η⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ (2 : ℝ) ^ (-(12 : ℤ)) * η)
      refine le_trans h1 (le_of_eq ?_)
      have h212 : (2 : ℝ) ^ (-(12 : ℤ)) = 1 / 4096 := by norm_num
      rw [h212, mul_pow, mul_pow, mul_pow, inv_pow]
      field_simp [hη0.ne']
      ring
    have hRHS : (3 : ℝ) * (2 : ℝ) ^ 10 * (m : ℝ) ^ 2 * η⁻¹ ≤ (m : ℝ) * (M : ℝ) * l1NormDual G p' := by
      have h1 : (m : ℝ) * ((2 : ℝ) ^ 12 * (m : ℝ) * η⁻¹) * (3 / 4 : ℝ) ≤
          (m : ℝ) * (M : ℝ) * l1NormDual G p' :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_ge (Nat.cast_nonneg m)) hl1_p'_ge
          (by norm_num) (by positivity)
      linarith
    have hm2η : 0 ≤ (m : ℝ) ^ 2 * η⁻¹ := by positivity
    have h25 : (25 / 16 : ℝ) * (2 : ℝ) ^ 10 * (m : ℝ) ^ 2 * η⁻¹ ≤
        3 * (2 : ℝ) ^ 10 * (m : ℝ) ^ 2 * η⁻¹ := by
      have : (25 / 16 : ℝ) * (2 : ℝ) ^ 10 ≤ 3 * (2 : ℝ) ^ 10 := by norm_num
      nlinarith [hm2η]
    exact le_trans hLHS (le_trans h25 hRHS)
  have hsq : (l2NormDual G p') ^ 2 ≤ (Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * l1NormDual G p') ^ 2 := by
    refine le_trans hL2_sq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), inv_pow]
    calc (2 : ℝ) ^ (-(12 : ℤ)) * η / (M : ℝ) * l1NormDual G p'
        = ((2 : ℝ) ^ (-(12 : ℤ)) * η * (d : ℝ) ^ 2) / ((M : ℝ) * (d : ℝ) ^ 2) * l1NormDual G p' := by
          field_simp [hM_posR.ne', hd_pos.ne']
      _ ≤ ((m : ℝ) * (M : ℝ) * l1NormDual G p') / ((M : ℝ) * (d : ℝ) ^ 2) * l1NormDual G p' := by
          gcongr
      _ = (m : ℝ) * ((d : ℝ) ^ 2)⁻¹ * (l1NormDual G p') ^ 2 := by
          field_simp [hM_posR.ne', hd_pos.ne']
  have hnn1 : 0 ≤ l2NormDual G p' := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * l1NormDual G p' := by positivity
  nlinarith

theorem prove_claim_14 : claim_14 := by
  intro G _ _ B f η ε hBne hfne hη0 hη1 fExt α hε0 hε1 ω hω_nn hω_supp
  letI : Fintype (DualGroup G) := dualFintype G
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  obtain ⟨x₀, hx₀⟩ := hfne
  have hl1_pos : 0 < l1Norm B f := by
    unfold l1Norm
    exact lt_of_lt_of_le (norm_pos_iff.mpr hx₀)
      (Finset.single_le_sum (f := fun x : B => ‖f x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x₀))
  have hlinf_pos : 0 < linfNorm B f := lt_of_lt_of_le (norm_pos_iff.mpr hx₀) (le_linfNorm f x₀)
  have hα_pos : 0 < α := div_pos hl1_pos (mul_pos hlinf_pos hBpos)
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one (mul_pos hlinf_pos hBpos)]
    calc l1Norm B f = ∑ x : B, ‖f x‖ := rfl
      _ ≤ ∑ _x : B, linfNorm B f := Finset.sum_le_sum (fun x _ => le_linfNorm f x)
      _ = linfNorm B f * (B.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have hlogα_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
  have hcalLα_ge2 : 2 ≤ calL α := by
    unfold calL
    have : (0 : ℝ) ≤ (⌈Real.log (1 / α)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg hlogα_nn
    linarith
  have hcalLη_ge2 : 2 ≤ calL η := by
    unfold calL
    have : (0 : ℝ) ≤ (⌈Real.log (1 / η)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg hlogη_nn
    linarith
  have hε_le1 : ε ≤ 1 := by
    refine le_trans hε1 ?_
    have : -8 * calL η * calL α ≤ 0 := by nlinarith
    exact Real.exp_le_one_iff.mpr this
  let Γ := DeltaEtaSet G ε B
  have hΓsym : IsSymmetric Γ := DeltaEtaSet_symmetric ε B
  have h0Γ : (0 : DualGroup G) ∈ Γ := zero_mem_DeltaEtaSet hε_le1 B
  have hL1_nn : 0 ≤ l1NormDual G ω := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hL1_0 : l1NormDual G ω = 0
  · refine ⟨∅, Finset.empty_subset _, by rw [hL1_0]; simp, ?_⟩
    exact isCoveredBy_of_card_le h0Γ (by simp; positivity)
  have hL1_pos : 0 < l1NormDual G ω := lt_of_le_of_ne hL1_nn (Ne.symm hL1_0)
  set L1 : ℝ := l1NormDual G ω
  let p : DualGroup G → ℝ := fun γ => ω γ / L1
  have hp_nn : ∀ γ, 0 ≤ p γ := fun γ => div_nonneg (hω_nn γ) hL1_pos.le
  have hp_sum : ∑ γ : DualGroup G, p γ = 1 := by
    simp only [p, ← Finset.sum_div]
    have hL1_eq : L1 = ∑ γ : DualGroup G, ω γ := by
      unfold L1 l1NormDual
      exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hω_nn γ))
    rw [← hL1_eq, div_self hL1_pos.ne']
  have hp_supp : ∀ γ, p γ ≠ 0 → γ ∈ DeltaEtaFun G η fExt := fun γ hγ =>
    hω_supp γ (fun h0 => hγ (by simp [p, h0]))
  -- Set natural number m = calL α ≥ 2
  let m : ℕ := 2 + (⌈Real.log (1 / α)⌉).toNat
  have hm_ge2 : 2 ≤ m := by omega
  have hm_eq : (m : ℝ) = calL α := by
    unfold calL
    have hnn : (0 : ℤ) ≤ ⌈Real.log (1 / α)⌉ := Int.ceil_nonneg hlogα_nn
    have hcast : ((⌈Real.log (1 / α)⌉.toNat : ℕ) : ℝ) = (⌈Real.log (1 / α)⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    simp only [m, Nat.cast_add, Nat.cast_ofNat, hcast]
  -- Deterministic Case 1: top M elements of supp p
  let M : ℕ := Nat.floor ((2 : ℝ) ^ 13 * (m : ℝ) * η⁻¹)
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ 13 * (m : ℝ) * η⁻¹ := Nat.floor_le (by positivity)
  have hM_ge : (2 : ℝ) ^ 12 * (m : ℝ) * η⁻¹ ≤ (M : ℝ) := by
    have h1 : (2 : ℝ) ^ 13 * (m : ℝ) * η⁻¹ - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 12 * (m : ℝ) * η⁻¹ := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      have hηi : 1 ≤ η⁻¹ := one_le_inv₀ hη0 |>.mpr hη1
      nlinarith
    linarith
  have hM_pos : 0 < M := by
    have hpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
    exact_mod_cast hpos
  let supp : Finset (DualGroup G) := Finset.univ.filter (fun γ => p γ ≠ 0)
  have hsupp_sub : supp ⊆ DeltaEtaFun G η fExt := fun γ hγ => hp_supp γ (Finset.mem_filter.mp hγ).2
  by_cases hsupp_le : supp.card ≤ M
  · refine ⟨supp, hsupp_sub, ?_, ?_⟩
    · have hsum_supp : (∑ γ ∈ supp, ω γ) = L1 := by
        have h1 : L1 = ∑ γ : DualGroup G, ω γ := by
          unfold L1 l1NormDual; exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hω_nn γ))
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ supp) (fun γ _ hnot => ?_)
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not, p,
          div_eq_zero_iff, hL1_pos.ne', or_false] at hnot
        exact hnot
      rw [hsum_supp]
      have h212 : (2 : ℝ) ^ (-(12 : ℤ)) * η ≤ 1 := by norm_num; linarith
      nlinarith
    · refine isCoveredBy_of_card_le h0Γ ?_
      have h1 : (supp.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hsupp_le
      rw [← hm_eq]
      have hpos : 0 ≤ (m : ℝ) * η⁻¹ := by positivity
      linarith
  -- Now M < supp.card: choose Δ_top ∈ supp.powersetCard M maximizing ∑ γ ∈ Δ, p γ
  push Not at hsupp_le
  have hpc_ne : (supp.powersetCard M).Nonempty := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsupp_le.le
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
  obtain ⟨Δ_top, hΔtop_mem, hΔtop_max⟩ := Finset.exists_max_image (supp.powersetCard M)
    (fun Δ => ∑ γ ∈ Δ, p γ) hpc_ne
  have hΔtop_sub : Δ_top ⊆ supp := (Finset.mem_powersetCard.mp hΔtop_mem).1
  have hΔtop_card : Δ_top.card = M := (Finset.mem_powersetCard.mp hΔtop_mem).2
  by_cases htop_ge : (2 : ℝ) ^ (-(12 : ℤ)) * η ≤ ∑ γ ∈ Δ_top, p γ
  · refine ⟨Δ_top, Finset.Subset.trans hΔtop_sub hsupp_sub, ?_, ?_⟩
    · have hsum_eq : (∑ γ ∈ Δ_top, ω γ) = L1 * ∑ γ ∈ Δ_top, p γ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun γ _ => by simp only [p]; field_simp [hL1_pos.ne'])
      rw [hsum_eq]
      have h1 := mul_le_mul_of_nonneg_left htop_ge hL1_pos.le
      linarith
    · refine isCoveredBy_of_card_le h0Γ ?_
      rw [hΔtop_card, ← hm_eq]
      have hpos : 0 ≤ (m : ℝ) * η⁻¹ := by positivity
      linarith
  -- Case 2: ∑ γ ∈ Δ_top, p γ < 2^(-12) * η -> zero out Δ_top and apply prove_claim_13 + corrected_lemma_4_1
  push Not at htop_ge
  let p' : DualGroup G → ℝ := fun γ => if γ ∈ Δ_top then 0 else p γ
  have hp'_nn : ∀ γ, 0 ≤ p' γ := fun γ => by dsimp only [p']; split_ifs; exact le_rfl; exact hp_nn γ
  have hp'_supp : ∀ γ, p' γ ≠ 0 → γ ∈ DeltaEtaFun G η fExt := fun γ hγ => by
    dsimp only [p'] at hγ
    split_ifs at hγ with hmem
    · exact False.elim (hγ rfl)
    · exact hp_supp γ hγ
  have hp'_le_top : ∀ γ : DualGroup G, p' γ ≤ (2 : ℝ) ^ (-(12 : ℤ)) * η / (M : ℝ) := by
    intro γ
    dsimp only [p']
    split_ifs with hmem
    · positivity
    · have hle_each : ∀ γ' ∈ Δ_top, p γ ≤ p γ' := by
        intro γ' hγ'
        by_cases hγs : γ ∈ supp
        · let Δ' := insert γ (Δ_top.erase γ')
          have hγnot : γ ∉ Δ_top.erase γ' := fun h => hmem (Finset.mem_of_mem_erase h)
          have hΔ'mem : Δ' ∈ supp.powersetCard M := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.insert_subset hγs (Finset.Subset.trans (Finset.erase_subset _ _) hΔtop_sub), ?_⟩
            rw [Finset.card_insert_of_notMem hγnot, Finset.card_erase_of_mem hγ', hΔtop_card]
            omega
          have hmax := hΔtop_max Δ' hΔ'mem
          have hsum' : (∑ x ∈ Δ', p x) = p γ + ∑ x ∈ Δ_top.erase γ', p x :=
            Finset.sum_insert hγnot
          have hsum_top : (∑ x ∈ Δ_top, p x) = p γ' + ∑ x ∈ Δ_top.erase γ', p x :=
            (Finset.add_sum_erase Δ_top p hγ').symm
          linarith
        · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hγs
          rw [hγs]; exact hp_nn γ'
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [le_div_iff₀ hM_posR]
      calc p γ * (M : ℝ) = ∑ _γ' ∈ Δ_top, p γ := by rw [Finset.sum_const, hΔtop_card, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ γ' ∈ Δ_top, p γ' := Finset.sum_le_sum hle_each
        _ ≤ (2 : ℝ) ^ (-(12 : ℤ)) * η := htop_ge.le
  have hl1_p' : l1NormDual G p' = 1 - ∑ γ ∈ Δ_top, p γ := by
    have h1 : l1NormDual G p' = ∑ γ : DualGroup G, p' γ := by
      unfold l1NormDual; exact Finset.sum_congr rfl (fun γ _ => abs_of_nonneg (hp'_nn γ))
    rw [h1]
    have hsplit : (∑ γ : DualGroup G, p γ) = (∑ γ ∈ Δ_top, p γ) + ∑ γ ∈ Finset.univ \ Δ_top, p γ := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Δ_top)]
    have h2 : (∑ γ : DualGroup G, p' γ) = ∑ γ ∈ Finset.univ \ Δ_top, p γ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Δ_top)]
      have hz : (∑ γ ∈ Δ_top, p' γ) = 0 := Finset.sum_eq_zero (fun γ hγ => by simp [p', hγ])
      have hrest : (∑ γ ∈ Finset.univ \ Δ_top, p' γ) = ∑ γ ∈ Finset.univ \ Δ_top, p γ :=
        Finset.sum_congr rfl (fun γ hγ => by simp [p', (Finset.mem_sdiff.mp hγ).2])
      rw [hz, hrest, add_zero]
    linarith [hp_sum]
  have hl1_p'_ge : (3 / 4 : ℝ) ≤ l1NormDual G p' := by
    rw [hl1_p']
    have h212 : (2 : ℝ) ^ (-(12 : ℤ)) = 1 / 4096 := by norm_num
    have h1 : (2 : ℝ) ^ (-(12 : ℤ)) * η ≤ 1 / 4 := by rw [h212]; linarith [hη1]
    have hle : ∑ γ ∈ Δ_top, p γ ≤ 1 / 4 := le_trans htop_ge.le h1
    linarith [hle]
  have hl1_p'_pos : 0 < l1NormDual G p' := by linarith
  -- Choose d = ⌈2^11 * m * η⁻¹⌉₊
  let d : ℕ := Nat.ceil ((2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹)
  have hd_ge : (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹ ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le : (d : ℝ) ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹ := by
    have h1 : (d : ℝ) < (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hηi : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).mpr hη1
    have h2 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹ := by
      have : (2 : ℝ) ≤ (m : ℝ) * η⁻¹ := by
        have := mul_le_mul_of_nonneg_left hηi (by linarith : (0 : ℝ) ≤ (m : ℝ))
        linarith
      linarith
    linarith
  have h4m_d : 4 * m ≤ d := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hηi : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).mpr hη1
    have h211 : (2 : ℝ) ^ 11 = 2048 := by norm_num
    have hR : (4 * (m : ℝ)) ≤ (d : ℝ) := by
      have h1 : (m : ℝ) ≤ (m : ℝ) * η⁻¹ := by
        have := mul_le_mul_of_nonneg_left hηi (by linarith : (0 : ℝ) ≤ (m : ℝ))
        linarith
      have hd_ge' : 2048 * ((m : ℝ) * η⁻¹) ≤ (d : ℝ) := by linarith [hd_ge, h211]
      linarith [hd_ge', h1, hmR]
    exact_mod_cast hR
  have hL2p' : l2NormDual G p' ≤ Real.sqrt (m : ℝ) * (d : ℝ)⁻¹ * l1NormDual G p' :=
    claim_14_l2_bound p' η m M d hη0 hM_pos (by omega) hp'_nn hp'_le_top hl1_p'_ge hM_ge hd_le
  -- Apply prove_claim_13 to p'
  have h13 := prove_claim_13 G Γ p' hΓsym hp'_nn m d m hm_ge2 hm_ge2 (by omega) h4m_d hL2p'
  rcases h13 with ⟨Δ, hΔ_sum, hΔ_cov⟩ | hE_ub
  · refine ⟨Δ ∩ DeltaEtaFun G η fExt, Finset.inter_subset_right, ?_, ?_⟩
    · have hsum_inter : (∑ γ ∈ Δ ∩ DeltaEtaFun G η fExt, p' γ) = ∑ γ ∈ Δ, p' γ := by
        refine Finset.sum_subset Finset.inter_subset_left (fun γ hγ hnot => ?_)
        by_contra hne
        exact hnot (Finset.mem_inter.mpr ⟨hγ, hp'_supp γ hne⟩)
      have hge_p : (2 : ℝ) ^ (-(12 : ℤ)) * η ≤ ∑ γ ∈ Δ ∩ DeltaEtaFun G η fExt, p γ := by
        have h1 : (∑ γ ∈ Δ ∩ DeltaEtaFun G η fExt, p' γ) ≤ ∑ γ ∈ Δ ∩ DeltaEtaFun G η fExt, p γ :=
          Finset.sum_le_sum (fun γ _ => by dsimp only [p']; split_ifs; exact hp_nn γ; exact le_rfl)
        have h2 : (2 : ℝ) ^ (-(12 : ℤ)) * η ≤ ((m : ℝ) / (d : ℝ)) * l1NormDual G p' := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
          have h212 : (2 : ℝ) ^ (-(12 : ℤ)) = 1 / 4096 := by norm_num
          rw [h212]
          have hmul := mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ (1 / 4096 : ℝ) * η)
          have hsimp : (1 / 4096 : ℝ) * η * ((5 / 4 : ℝ) * (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹) = (5 / 8 : ℝ) * (m : ℝ) := by
            have hηe : η * η⁻¹ = 1 := mul_inv_cancel₀ hη0.ne'
            have : (1 / 4096 : ℝ) * η * ((5 / 4 : ℝ) * (2 : ℝ) ^ 11 * (m : ℝ) * η⁻¹) =
                ((1 / 4096 : ℝ) * (5 / 4 : ℝ) * (2 : ℝ) ^ 11) * (m : ℝ) * (η * η⁻¹) := by ring
            rw [this, hηe]; ring
          have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h3 : (5 / 8 : ℝ) * (m : ℝ) ≤ (m : ℝ) * l1NormDual G p' := by
            have := mul_le_mul_of_nonneg_left hl1_p'_ge hmR
            linarith [this, hmR]
          linarith [hmul, hsimp, h3]
        exact le_trans h2 (le_trans hΔ_sum (hsum_inter ▸ h1))
      have hsum_ω : (∑ γ ∈ Δ ∩ DeltaEtaFun G η fExt, ω γ) = L1 * ∑ γ ∈ Δ ∩ DeltaEtaFun G η fExt, p γ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        dsimp only [p]
        exact (mul_div_cancel₀ (ω γ) hL1_pos.ne').symm
      rw [hsum_ω]
      have := mul_le_mul_of_nonneg_left hge_p hL1_pos.le
      linarith [this]
    · obtain ⟨Λ, hΛc, hΛcov⟩ := hΔ_cov
      refine ⟨Λ, le_trans hΛc ?_, fun s hs => hΛcov s (Finset.mem_inter.mp hs).1⟩
      rw [← hm_eq]
      have hpos : 0 ≤ (m : ℝ) * η⁻¹ := by positivity
      linarith [hd_le, hpos]
  · -- Contradiction with corrected_lemma_4_1
    exact False.elim (claim_14_contradiction B f η ε p' m d hBne ⟨x₀, hx₀⟩ hη0 hε0 hα_pos
      hcalLη_ge2 hm_ge2 hm_eq hε1 hd_ge hp'_nn hp'_supp hl1_p'_pos hE_ub)

-- ============================================================
-- Proof of claim_15 (Theorem 1.6: large spectrum covering dimension)
-- ============================================================

theorem prove_claim_15 : claim_15 := by
  refine ⟨(2 : ℝ) ^ (-(12 : ℤ)), (2 : ℝ) ^ 18, by positivity, by positivity, ?_⟩
  intro G _ _ A η hAne hη0 hη1 α
  letI : Fintype (DualGroup G) := dualFintype G
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hα_pos : 0 < α := div_pos hApos hNpos
  have hα_le1 : α ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr (Finset.card_le_univ A))
  by_cases hα_half : α < 1 / 2
  · -- Apply prove_claim_14 with B = Finset.univ, f = indFun A, ε = exp(-8 * calL η * calL α)
    let U : Finset G := Finset.univ
    let f : U → ℂ := fun x => indFun A x.val
    have hBne : U.Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have hfne : ∃ x : U, f x ≠ 0 :=
      ⟨⟨a₀, Finset.mem_univ a₀⟩, by simp [f, indFun, ha₀]⟩
    have hfExt_eq : extendZero U f = indFun A := by
      funext x; simp [extendZero, f, U]
    have hl1_f : l1Norm U f = (A.card : ℝ) := by
      unfold l1Norm
      rw [Finset.sum_coe_sort U (fun x => ‖indFun A x‖)]
      trans ∑ x : G, if x ∈ A then (1 : ℝ) else 0
      · refine Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ A <;> simp [indFun, hx])
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
    have hlinf_f : linfNorm U f = 1 := by
      haveI : Nonempty U := ⟨⟨0, Finset.mem_univ 0⟩⟩
      refine le_antisymm ?_ ?_
      · refine ciSup_le (fun x => by simp only [f, indFun]; split_ifs <;> norm_num)
      · have := le_linfNorm f ⟨a₀, Finset.mem_univ a₀⟩
        simpa [f, indFun, ha₀] using this
    have hα_eq : l1Norm U f / (linfNorm U f * (U.card : ℝ)) = α := by
      rw [hl1_f, hlinf_f, one_mul]; simp [U, α]
    let ε : ℝ := Real.exp (-8 * calL η * calL α)
    have hε_pos : 0 < ε := Real.exp_pos _
    have hΔ_eq : DeltaEtaFun G η (extendZero U f) = DeltaEtaSet G η A := by
      rw [hfExt_eq]; rfl
    let ω : DualGroup G → ℝ := fun γ => if γ ∈ DeltaEtaSet G η A then 1 else 0
    have hω_nn : ∀ γ, 0 ≤ ω γ := fun γ => by dsimp only [ω]; split_ifs <;> norm_num
    have hω_supp : ∀ γ, ω γ ≠ 0 → γ ∈ DeltaEtaFun G η (extendZero U f) := by
      intro γ hγ
      rw [hΔ_eq]
      dsimp only [ω] at hγ
      split_ifs at hγ with hm
      · exact hm
      · exact False.elim (hγ rfl)
    have h14 := prove_claim_14 G U f η ε hBne hfne hη0 hη1 hε_pos.le
      (by rw [hα_eq]) ω hω_nn hω_supp
    obtain ⟨Δ', hΔ'sub, hΔ'sum, hΔ'cov⟩ := h14
    rw [hΔ_eq] at hΔ'sub
    rw [hα_eq] at hΔ'cov
    refine ⟨Δ', hΔ'sub, ?_, ?_⟩
    · have hsum_Δ' : (∑ γ ∈ Δ', ω γ) = (Δ'.card : ℝ) := by
        trans ∑ _γ ∈ Δ', (1 : ℝ)
        · refine Finset.sum_congr rfl (fun γ hγ => by simp [ω, hΔ'sub hγ])
        · simp
      have hl1_ω : l1NormDual G ω = ((DeltaEtaSet G η A).card : ℝ) := by
        unfold l1NormDual
        trans ∑ γ : DualGroup G, if γ ∈ DeltaEtaSet G η A then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl (fun γ _ => by simp only [ω]; split_ifs <;> simp)
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_Δ', hl1_ω] at hΔ'sum
      exact hΔ'sum
    · -- Show DeltaEtaSet G ε U = {0}
      have hΔε : DeltaEtaSet G ε U ⊆ {0} := by
        intro γ hγ
        rw [Finset.mem_singleton]
        by_contra hne
        simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        have hft0 : fourierTransform G (fun _ : G => (1 : ℂ)) γ = 0 := by
          simp only [fourierTransform, one_mul]
          rw [sum_evalChar_group G γ, if_neg hne]
        have hl1_u : l1Norm G (fun _ : G => (1 : ℂ)) = (Fintype.card G : ℝ) := by
          simp [l1Norm]
        have hle : ε * (Fintype.card G : ℝ) ≤ 0 := by
          have h1 : (fun x : G => if x ∈ U then (1 : ℂ) else 0) = fun _ => 1 := by
            funext x; simp [U]
          rw [h1, hl1_u, hft0, norm_zero] at hγ
          exact hγ
        have hpos : 0 < ε * (Fintype.card G : ℝ) := mul_pos hε_pos hNpos
        linarith
      obtain ⟨Λ, hΛc, hΛcov⟩ := hΔ'cov
      refine ⟨Λ, le_trans hΛc ?_, fun s hs => ?_⟩
      · -- 2^14 * calL α * η⁻¹ ≤ 2^18 * η⁻¹ * Real.log (1 / α) since α < 1/2 -> log(1/α) > log 2 > 1/2
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have hsq : (Real.exp (1 / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]
            have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
            rw [this]
            linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
        have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / α) := by
          have h1 : (2 : ℝ) < 1 / α := by rw [lt_div_iff₀ hα_pos]; linarith
          exact lt_trans hlog2_gt (Real.log_lt_log (by norm_num) h1)
        have hcalL_le : calL α ≤ 7 * Real.log (1 / α) := by
          unfold calL
          have hceil : (⌈Real.log (1 / α)⌉ : ℝ) < Real.log (1 / α) + 1 := Int.ceil_lt_add_one _
          linarith
        have hηi_pos : 0 < η⁻¹ := inv_pos.mpr hη0
        nlinarith
      · obtain ⟨g₁, hg₁, g₂, hg₂, u, hu, rfl⟩ := hΛcov s hs
        rw [Finset.mem_singleton.mp (hΔε hg₁), Finset.mem_singleton.mp (hΔε hg₂)]
        simpa using hu
  · -- Case α ≥ 1/2: Parseval on univ \ A!
    push Not at hα_half
    have hlog_ge : 1 - α ≤ Real.log (1 / α) := by
      have h := Real.log_le_sub_one_of_pos hα_pos
      rw [one_div, Real.log_inv]
      linarith
    have h0Δ : (0 : DualGroup G) ∈ DeltaEtaSet G η A := zero_mem_DeltaEtaSet hη1 A
    by_cases htriv : (DeltaEtaSet G η A).erase 0 = ∅
    · have hΔ_eq : DeltaEtaSet G η A = {0} := by
        ext γ
        simp only [Finset.mem_singleton]
        constructor
        · intro hγ
          by_contra hne
          have hmem : γ ∈ (DeltaEtaSet G η A).erase 0 := Finset.mem_erase.mpr ⟨hne, hγ⟩
          rw [htriv] at hmem; exact Finset.notMem_empty _ hmem
        · rintro rfl; exact h0Δ
      refine ⟨{0}, by rw [hΔ_eq], ?_, ⟨∅, ?_, ?_⟩⟩
      · rw [hΔ_eq, Finset.card_singleton]; norm_num; linarith
      · simp only [Finset.card_empty, Nat.cast_zero]
        have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
        positivity
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
    · obtain ⟨γ₀, hγ₀⟩ := Finset.nonempty_iff_ne_empty.mpr htriv
      have hγ₀_ne : γ₀ ≠ 0 := (Finset.mem_erase.mp hγ₀).1
      have hγ₀_mem : γ₀ ∈ DeltaEtaSet G η A := (Finset.mem_erase.mp hγ₀).2
      -- For every γ ≠ 0, f̂_A(γ) = -f̂_{univ \ A}(γ)
      have hcomp_ft : ∀ γ : DualGroup G, γ ≠ 0 →
          fourierTransform G (fun x => if x ∈ A then 1 else 0) γ =
            - fourierTransform G (indFun (Finset.univ \ A)) γ := by
        intro γ hγne
        have hsum0 : fourierTransform G (fun x => if x ∈ A then 1 else 0) γ +
            fourierTransform G (indFun (Finset.univ \ A)) γ = 0 := by
          simp only [fourierTransform, indFun, ← Finset.sum_add_distrib, ← add_mul]
          trans ∑ x : G, evalChar γ x
          · refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hx : x ∈ A <;> simp [hx]
          · rw [sum_evalChar_group G γ, if_neg hγne]
        exact eq_neg_of_add_eq_zero_left hsum0
      have hl1_A : l1Norm G (fun x => if x ∈ A then (1 : ℂ) else 0) = (A.card : ℝ) := by
        unfold l1Norm
        trans ∑ x : G, if x ∈ A then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ A <;> simp [hx])
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      -- Lower bound η⁻¹ * log(1/α) ≥ α ≥ 1/2 from γ₀
      have hηinv_log : (1 / 2 : ℝ) ≤ η⁻¹ * Real.log (1 / α) := by
        simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and, hl1_A] at hγ₀_mem
        rw [hcomp_ft γ₀ hγ₀_ne, norm_neg] at hγ₀_mem
        have hub : ‖fourierTransform G (indFun (Finset.univ \ A)) γ₀‖ ≤ ((Finset.univ \ A).card : ℝ) := by
          calc ‖∑ x : G, indFun (Finset.univ \ A) x * evalChar γ₀ x‖
              ≤ ∑ x : G, ‖indFun (Finset.univ \ A) x * evalChar γ₀ x‖ := norm_sum_le _ _
            _ = ∑ x : G, if x ∈ Finset.univ \ A then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl (fun x _ => by simp only [indFun]; split_ifs <;> simp [evalChar_norm])
            _ = ((Finset.univ \ A).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcomp_card : ((Finset.univ \ A).card : ℝ) = (1 - α) * (Fintype.card G : ℝ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
            Nat.cast_sub (Finset.card_le_univ A)]
          simp only [α]; field_simp [hNpos.ne']
        have hA_eq : (A.card : ℝ) = α * (Fintype.card G : ℝ) := by simp only [α]; field_simp [hNpos.ne']
        have h1 : η * α ≤ 1 - α := by
          have := le_trans hγ₀_mem hub
          rw [hcomp_card, hA_eq] at this
          nlinarith
        have h2 : α ≤ η⁻¹ * Real.log (1 / α) := by
          rw [inv_mul_eq_div, le_div_iff₀ hη0]; linarith
        linarith
      -- Parseval on univ \ A bounds |(DeltaEtaSet G η A).erase 0| ≤ 4 * η⁻² * log(1/α)
      have hcard_bd : ((DeltaEtaSet G η A).card : ℝ) ≤ 8 * η⁻¹ * η⁻¹ * Real.log (1 / α) := by
        have hpar := parseval_norm_sq G (indFun (Finset.univ \ A))
        have hrhs : (Fintype.card G : ℝ) * ∑ x : G, ‖indFun (Finset.univ \ A) x‖ ^ 2 =
            (1 - α) * (Fintype.card G : ℝ) ^ 2 := by
          have hsum_sq : (∑ x : G, ‖indFun (Finset.univ \ A) x‖ ^ 2) = ((Finset.univ \ A).card : ℝ) := by
            trans ∑ x : G, if x ∈ Finset.univ \ A then (1 : ℝ) else 0
            · refine Finset.sum_congr rfl (fun x _ => by simp only [indFun]; split_ifs <;> simp)
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_sq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
            Nat.cast_sub (Finset.card_le_univ A)]
          simp only [α]; field_simp [hNpos.ne']
        have hlb : (((DeltaEtaSet G η A).erase 0).card : ℝ) * (η * α * (Fintype.card G : ℝ)) ^ 2 ≤
            ∑ γ : DualGroup G, ‖fourierTransform G (indFun (Finset.univ \ A)) γ‖ ^ 2 := by
          calc (((DeltaEtaSet G η A).erase 0).card : ℝ) * (η * α * (Fintype.card G : ℝ)) ^ 2
              = ∑ _γ ∈ (DeltaEtaSet G η A).erase 0, (η * α * (Fintype.card G : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ γ ∈ (DeltaEtaSet G η A).erase 0, ‖fourierTransform G (indFun (Finset.univ \ A)) γ‖ ^ 2 := by
                refine Finset.sum_le_sum (fun γ hγ => ?_)
                have hne := (Finset.mem_erase.mp hγ).1
                have hm := (Finset.mem_erase.mp hγ).2
                simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and, hl1_A] at hm
                rw [hcomp_ft γ hne, norm_neg] at hm
                have hA_eq : (A.card : ℝ) = α * (Fintype.card G : ℝ) := by dsimp only [α]; field_simp [hNpos.ne']
                rw [hA_eq] at hm
                exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hη0.le hα_pos.le) hNpos.le) (by linarith) 2
            _ ≤ ∑ γ : DualGroup G, ‖fourierTransform G (indFun (Finset.univ \ A)) γ‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        rw [hpar, hrhs] at hlb
        have hpos_fac : 0 < (η * α * (Fintype.card G : ℝ)) ^ 2 := by positivity
        have herase_le : (((DeltaEtaSet G η A).erase 0).card : ℝ) ≤ 4 * η⁻¹ * η⁻¹ * Real.log (1 / α) := by
          have h1 : (((DeltaEtaSet G η A).erase 0).card : ℝ) * (η * (1 / 2 : ℝ) * (Fintype.card G : ℝ)) ^ 2 ≤
              Real.log (1 / α) * (Fintype.card G : ℝ) ^ 2 := by
            have hηN_pos : 0 < η * (Fintype.card G : ℝ) := mul_pos hη0 hNpos
            have h2 : (η * (1 / 2 : ℝ) * (Fintype.card G : ℝ)) ^ 2 ≤ (η * α * (Fintype.card G : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by nlinarith [hα_half, hηN_pos]) 2
            have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg ((DeltaEtaSet G η A).erase 0).card)
            nlinarith [hlog_ge, sq_nonneg (Fintype.card G : ℝ)]
          have hN2 : 0 < (Fintype.card G : ℝ) ^ 2 := sq_pos_of_pos hNpos
          have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη0
          have h4 : (((DeltaEtaSet G η A).erase 0).card : ℝ) * η ^ 2 ≤ 4 * Real.log (1 / α) := by
            have : (((DeltaEtaSet G η A).erase 0).card : ℝ) * (η * (1 / 2 : ℝ) * (Fintype.card G : ℝ)) ^ 2 =
                ((((DeltaEtaSet G η A).erase 0).card : ℝ) * η ^ 2 / 4) * (Fintype.card G : ℝ) ^ 2 := by ring
            rw [this] at h1
            have := le_of_mul_le_mul_right h1 hN2
            linarith
          have h5 := (le_div_iff₀ hη2).mpr h4
          refine le_trans h5 (le_of_eq ?_)
          field_simp [hη0.ne']
        have hcard_double : (DeltaEtaSet G η A).card ≤ 2 * ((DeltaEtaSet G η A).erase 0).card := by
          have hpos_e : 1 ≤ ((DeltaEtaSet G η A).erase 0).card := Finset.card_pos.mpr ⟨γ₀, hγ₀⟩
          rw [Finset.card_erase_of_mem h0Δ] at hpos_e ⊢
          omega
        have hcard_doubleR : ((DeltaEtaSet G η A).card : ℝ) ≤ 2 * (((DeltaEtaSet G η A).erase 0).card : ℝ) := by
          exact_mod_cast hcard_double
        linarith
      -- Take any subset Δ' ⊆ DeltaEtaSet G η A of size k = ⌈2^(-12) * η * |Δ|⌉₊
      let k : ℕ := Nat.ceil ((2 : ℝ) ^ (-(12 : ℤ)) * η * ((DeltaEtaSet G η A).card : ℝ))
      have hk_le : k ≤ (DeltaEtaSet G η A).card := by
        refine Nat.ceil_le.mpr ?_
        have h1 : (2 : ℝ) ^ (-(12 : ℤ)) * η ≤ 1 := by norm_num; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (DeltaEtaSet G η A).card]
      obtain ⟨Δ', hΔ'sub, hΔ'card⟩ := Finset.exists_subset_card_eq hk_le
      refine ⟨Δ', hΔ'sub, ?_, ?_⟩
      · rw [hΔ'card]; exact Nat.le_ceil _
      · refine ⟨Δ', ?_, fun s hs => ?_⟩
        · rw [hΔ'card]
          have h1 : (k : ℝ) < (2 : ℝ) ^ (-(12 : ℤ)) * η * ((DeltaEtaSet G η A).card : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have h2 : (2 : ℝ) ^ (-(12 : ℤ)) * η * ((DeltaEtaSet G η A).card : ℝ) ≤ 8 * η⁻¹ * Real.log (1 / α) := by
            have ha := mul_le_mul_of_nonneg_left hcard_bd (by positivity : 0 ≤ (2 : ℝ) ^ (-(12 : ℤ)) * η)
            have hsimp : (2 : ℝ) ^ (-(12 : ℤ)) * η * (8 * η⁻¹ * η⁻¹ * Real.log (1 / α)) =
                (2 : ℝ) ^ (-(12 : ℤ)) * (8 * η⁻¹ * Real.log (1 / α)) := by field_simp [hη0.ne']
            rw [hsimp] at ha
            have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
            have h212 : (2 : ℝ) ^ (-(12 : ℤ)) ≤ 1 := by norm_num
            nlinarith [mul_nonneg (inv_nonneg.mpr hη0.le) hlog_nn]
          have h3 : (1 : ℝ) ≤ 2 * (η⁻¹ * Real.log (1 / α)) := by linarith
          have h4 : 10 * (η⁻¹ * Real.log (1 / α)) ≤ (2 : ℝ) ^ 18 * η⁻¹ * Real.log (1 / α) := by
            have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
            have : 0 ≤ η⁻¹ * Real.log (1 / α) := mul_nonneg (inv_nonneg.mpr hη0.le) hlog_nn
            nlinarith
          have h2' : (2 : ℝ) ^ (-(12 : ℤ)) * η * ((DeltaEtaSet G η A).card : ℝ) ≤ 8 * (η⁻¹ * Real.log (1 / α)) := by
            linarith
          calc (k : ℝ) ≤ (2 : ℝ) ^ (-(12 : ℤ)) * η * ((DeltaEtaSet G η A).card : ℝ) + 1 := h1.le
            _ ≤ 8 * (η⁻¹ * Real.log (1 / α)) + 2 * (η⁻¹ * Real.log (1 / α)) := add_le_add h2' h3
            _ = 10 * (η⁻¹ * Real.log (1 / α)) := by ring
            _ ≤ (2 : ℝ) ^ 18 * η⁻¹ * Real.log (1 / α) := h4
        · refine ⟨fun l => if l = s then 1 else 0, fun l _ => by dsimp only; split_ifs <;> simp, ?_⟩
          rw [← Finset.add_sum_erase Δ' _ hs]
          dsimp only
          rw [if_pos rfl, one_smul]
          have hz : (∑ l ∈ Δ'.erase s, (if l = s then (1 : ℤ) else 0) • l) = 0 :=
            Finset.sum_eq_zero (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
          rw [hz, add_zero]


-- ============================================================
-- Proof of claim_16 (Theorem 5.2: general three-set dichotomy)
-- ============================================================

private lemma corrected_lemma_5_3 {G : Type*} [AddCommGroup G] [Fintype G]
    (B B' : Finset G) (c ε : ℝ) (hBne : B.Nonempty) (hε : 0 < ε)
    (hDiff : ((sumset2 B' B \ B).card : ℝ) ≤ c * ε * (B.card : ℝ)) :
    HasControl B' (DeltaEtaSet G ε B) (2 * c) := by
  intro x hx γ hγ
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hl1B : l1Norm G (indFun B) = (B.card : ℝ) := by
    unfold l1Norm indFun
    have : ∀ z : G, ‖if z ∈ B then (1 : ℂ) else 0‖ = if z ∈ B then (1 : ℝ) else 0 := fun z => by
      split_ifs <;> simp
    simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hγ_ge : ε * (B.card : ℝ) ≤ ‖fourierTransform G (indFun B) γ‖ := by
    simp only [DeltaEtaSet, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    have heq : (fun y : G => if y ∈ B then (1 : ℂ) else 0) = indFun B := rfl
    rw [heq, hl1B] at hγ
    exact hγ
  have hprod : (1 - evalChar γ x) * fourierTransform G (indFun B) γ =
      ∑ z : G, (indFun B z - indFun B (z - x)) * evalChar γ z := by
    have h1 : fourierTransform G (indFun B) γ = ∑ z : G, indFun B z * evalChar γ z := rfl
    have h2 : evalChar γ x * fourierTransform G (indFun B) γ =
        ∑ z : G, indFun B (z - x) * evalChar γ z := by
      rw [h1, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => ?_))
      change evalChar γ x * (indFun B y * evalChar γ y) =
        indFun B (y + x - x) * evalChar γ (y + x)
      rw [add_sub_cancel_right, evalChar_add_right]; ring
    rw [sub_mul, one_mul, h2, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => by ring)
  have hnorm_le : ‖(1 - evalChar γ x) * fourierTransform G (indFun B) γ‖ ≤
      2 * ((sumset2 B' B \ B).card : ℝ) := by
    rw [hprod]
    let Bx : Finset G := B.image (· + x)
    have hBx_card : Bx.card = B.card :=
      Finset.card_image_of_injective B (add_left_injective x)
    have hBx_sub : Bx \ B ⊆ sumset2 B' B \ B := by
      intro z hz
      rw [Finset.mem_sdiff] at hz ⊢
      refine ⟨?_, hz.2⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz.1
      simp only [sumset2, Finset.mem_image₂]
      exact ⟨x, hx, b, hb, by abel⟩
    have hcard_sym : (B \ Bx).card = (Bx \ B).card := by
      have h1 := Finset.card_sdiff_add_card_inter B Bx
      have h2 := Finset.card_sdiff_add_card_inter Bx B
      rw [Finset.inter_comm] at h2
      omega
    have hterm : ∀ z : G, ‖(indFun B z - indFun B (z - x)) * evalChar γ z‖ =
        (if z ∈ B \ Bx then (1 : ℝ) else 0) + (if z ∈ Bx \ B then (1 : ℝ) else 0) := by
      intro z
      rw [norm_mul, evalChar_norm, mul_one]
      have hmem : z - x ∈ B ↔ z ∈ Bx := by
        simp only [Bx, Finset.mem_image]
        constructor
        · intro hz; exact ⟨z - x, hz, sub_add_cancel z x⟩
        · rintro ⟨b, hb, rfl⟩; simpa using hb
      by_cases h1 : z ∈ B <;> by_cases h2 : z ∈ Bx
      · have h2' : z - x ∈ B := hmem.mpr h2
        simp [indFun, h1, h2', Finset.mem_sdiff, h2]
      · have h2' : z - x ∉ B := fun h => h2 (hmem.mp h)
        simp [indFun, h1, h2', Finset.mem_sdiff, h2]
      · have h2' : z - x ∈ B := hmem.mpr h2
        simp [indFun, h1, h2', Finset.mem_sdiff, h2]
      · have h2' : z - x ∉ B := fun h => h2 (hmem.mp h)
        simp [indFun, h1, h2', Finset.mem_sdiff, h2]
    calc ‖∑ z : G, (indFun B z - indFun B (z - x)) * evalChar γ z‖
        ≤ ∑ z : G, ‖(indFun B z - indFun B (z - x)) * evalChar γ z‖ := norm_sum_le _ _
      _ = ∑ z : G, ((if z ∈ B \ Bx then (1 : ℝ) else 0) + (if z ∈ Bx \ B then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl (fun z _ => hterm z)
      _ = ((B \ Bx).card : ℝ) + ((Bx \ B).card : ℝ) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;>
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = 2 * ((Bx \ B).card : ℝ) := by rw [hcard_sym]; ring
      _ ≤ 2 * ((sumset2 B' B \ B).card : ℝ) := by
          have := Finset.card_le_card hBx_sub
          have hR : ((Bx \ B).card : ℝ) ≤ ((sumset2 B' B \ B).card : ℝ) := Nat.cast_le.mpr this
          linarith
  rw [norm_mul] at hnorm_le
  have hεB_pos : 0 < ε * (B.card : ℝ) := mul_pos hε hBpos
  have h1 : ‖(1 : ℂ) - evalChar γ x‖ * (ε * (B.card : ℝ)) ≤ 2 * c * (ε * (B.card : ℝ)) := by
    calc ‖(1 : ℂ) - evalChar γ x‖ * (ε * (B.card : ℝ))
        ≤ ‖(1 : ℂ) - evalChar γ x‖ * ‖fourierTransform G (indFun B) γ‖ :=
          mul_le_mul_of_nonneg_left hγ_ge (norm_nonneg _)
      _ ≤ 2 * ((sumset2 B' B \ B).card : ℝ) := hnorm_le
      _ ≤ 2 * (c * ε * (B.card : ℝ)) := by linarith
      _ = 2 * c * (ε * (B.card : ℝ)) := by ring
  exact le_of_mul_le_mul_right h1 hεB_pos

private lemma norm_one_sub_evalChar_add {G : Type*} [AddCommGroup G]
    (a b : DualGroup G) (x : G) :
    ‖(1 : ℂ) - evalChar (a + b) x‖ ≤ ‖(1 : ℂ) - evalChar a x‖ + ‖(1 : ℂ) - evalChar b x‖ := by
  have h : (1 : ℂ) - evalChar (a + b) x =
      ((1 : ℂ) - evalChar a x) + evalChar a x * ((1 : ℂ) - evalChar b x) := by
    rw [evalChar_add_left]; ring
  rw [h]
  calc ‖((1 : ℂ) - evalChar a x) + evalChar a x * ((1 : ℂ) - evalChar b x)‖
      ≤ ‖(1 : ℂ) - evalChar a x‖ + ‖evalChar a x * ((1 : ℂ) - evalChar b x)‖ := norm_add_le _ _
    _ = ‖(1 : ℂ) - evalChar a x‖ + ‖(1 : ℂ) - evalChar b x‖ := by
        rw [norm_mul, evalChar_norm, one_mul]

private lemma norm_one_sub_evalChar_neg {G : Type*} [AddCommGroup G]
    (a : DualGroup G) (x : G) :
    ‖(1 : ℂ) - evalChar (-a) x‖ = ‖(1 : ℂ) - evalChar a x‖ := by
  have h : (1 : ℂ) - evalChar (-a) x = -evalChar (-a) x * ((1 : ℂ) - evalChar a x) := by
    have h0 : evalChar (-a) x * evalChar a x = 1 := by
      rw [← evalChar_add_left, neg_add_cancel, evalChar_zero_left]
    linear_combination -h0
  rw [h, norm_mul, norm_neg, evalChar_norm, one_mul]

private lemma corrected_lemma_5_2 {G : Type*} [AddCommGroup G] [Fintype G]
    (B'' : Finset G) (Γ Λ : Finset (DualGroup G)) (γ : DualGroup G)
    (hγ : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, ∃ u ∈ spanSigned Λ, γ = g₁ - g₂ + u)
    (hLam : HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹))
    (hGam : HasControl B'' Γ (1 / 8 : ℝ)) :
    (2 : ℝ)⁻¹ * (B''.card : ℝ) ≤ ‖fourierTransform G (indFun B'') γ‖ := by
  obtain ⟨g₁, hg₁, g₂, hg₂, u, ⟨c, hc, rfl⟩, rfl⟩ := hγ
  have hctrl : ∀ x ∈ B'', ‖(1 : ℂ) - evalChar (g₁ - g₂ + ∑ l ∈ Λ, c l • l) x‖ ≤ 1 / 2 := by
    intro x hx
    have hsum : ∀ (S : Finset (DualGroup G)), S ⊆ Λ →
        ‖(1 : ℂ) - evalChar (∑ l ∈ S, c l • l) x‖ ≤ (S.card : ℝ) * (4 * (Λ.card : ℝ))⁻¹ := by
      intro S hS
      induction S using Finset.induction with
      | empty => simp [evalChar_zero_left]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        have haΛ : a ∈ Λ := hS (Finset.mem_insert_self a s)
        have hstep : ‖(1 : ℂ) - evalChar (c a • a) x‖ ≤ (4 * (Λ.card : ℝ))⁻¹ := by
          rcases hc a haΛ with hca | hca | hca
          · rw [hca, neg_one_zsmul, norm_one_sub_evalChar_neg]; exact hLam x hx a haΛ
          · rw [hca, zero_zsmul, evalChar_zero_left, sub_self, norm_zero]; positivity
          · rw [hca, one_zsmul]; exact hLam x hx a haΛ
        have ih' := ih (Finset.Subset.trans (Finset.subset_insert a s) hS)
        have htri := norm_one_sub_evalChar_add (c a • a) (∑ l ∈ s, c l • l) x
        linarith
    have hu : ‖(1 : ℂ) - evalChar (∑ l ∈ Λ, c l • l) x‖ ≤ 1 / 4 := by
      have h1 := hsum Λ (Finset.Subset.refl Λ)
      by_cases hΛ0 : Λ.card = 0
      · simp only [hΛ0, Nat.cast_zero, zero_mul] at h1; linarith
      · have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΛ0)
        have h2 : (Λ.card : ℝ) * (4 * (Λ.card : ℝ))⁻¹ = 1 / 4 := by
          field_simp [hΛpos.ne']
        linarith
    have h1 := norm_one_sub_evalChar_add (g₁ - g₂) (∑ l ∈ Λ, c l • l) x
    have h2 : ‖(1 : ℂ) - evalChar (g₁ - g₂) x‖ ≤ 1 / 4 := by
      rw [sub_eq_add_neg g₁ g₂]
      have h3 := norm_one_sub_evalChar_add g₁ (-g₂) x
      rw [norm_one_sub_evalChar_neg] at h3
      have hg1 := hGam x hx g₁ hg₁
      have hg2 := hGam x hx g₂ hg₂
      linarith
    linarith
  have hdiff_le : ‖((B''.card : ℂ)) - fourierTransform G (indFun B'') (g₁ - g₂ + ∑ l ∈ Λ, c l • l)‖ ≤
      (1 / 2 : ℝ) * (B''.card : ℝ) := by
    have heq : ((B''.card : ℂ)) - fourierTransform G (indFun B'') (g₁ - g₂ + ∑ l ∈ Λ, c l • l) =
        ∑ x ∈ B'', ((1 : ℂ) - evalChar (g₁ - g₂ + ∑ l ∈ Λ, c l • l) x) := by
      have hft : fourierTransform G (indFun B'') (g₁ - g₂ + ∑ l ∈ Λ, c l • l) =
          ∑ x ∈ B'', evalChar (g₁ - g₂ + ∑ l ∈ Λ, c l • l) x := by
        unfold fourierTransform indFun
        trans ∑ x : G, if x ∈ B'' then evalChar (g₁ - g₂ + ∑ l ∈ Λ, c l • l) x else 0
        · refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hft, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq]
    calc ‖∑ x ∈ B'', ((1 : ℂ) - evalChar (g₁ - g₂ + ∑ l ∈ Λ, c l • l) x)‖
        ≤ ∑ x ∈ B'', ‖(1 : ℂ) - evalChar (g₁ - g₂ + ∑ l ∈ Λ, c l • l) x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ B'', (1 / 2 : ℝ) := Finset.sum_le_sum (fun x hx => hctrl x hx)
      _ = (1 / 2 : ℝ) * (B''.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hrev : (B''.card : ℝ) - ‖fourierTransform G (indFun B'') (g₁ - g₂ + ∑ l ∈ Λ, c l • l)‖ ≤
      ‖((B''.card : ℂ)) - fourierTransform G (indFun B'') (g₁ - g₂ + ∑ l ∈ Λ, c l • l)‖ := by
    have h := norm_sub_norm_le ((B''.card : ℂ))
      (fourierTransform G (indFun B'') (g₁ - g₂ + ∑ l ∈ Λ, c l • l))
    simpa [Complex.norm_natCast] using h
  linarith

private lemma corrected_lemma_5_1 {G : Type*} [AddCommGroup G] [Fintype G]
    (B B'' A : Finset G) (Γ : Finset (DualGroup G)) (ν : ℝ)
    (hAB : A ⊆ B) (hAne : A.Nonempty) (hνpos : 0 < ν)
    (hΓ : let α : ℝ := (A.card : ℝ) / (B.card : ℝ)
          let Abal : G → ℂ := fun x => indFun A x - (α : ℂ) * indFun B x
          (∑ γ ∈ Γ, ‖fourierTransform G Abal γ‖ ^ 2) ≥
            ν * α * (A.card : ℝ) * (Fintype.card G : ℝ))
    (hB''sym : IsSymmetric B'')
    (hB''hat : ∀ γ ∈ Γ, ‖fourierTransform G (indFun B'') γ‖ ≥ (2 : ℝ)⁻¹ * (B''.card : ℝ))
    (hDiff : let α : ℝ := (A.card : ℝ) / (B.card : ℝ)
             ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤
               (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ)) :
    let α : ℝ := (A.card : ℝ) / (B.card : ℝ)
    ∃ x : G, (((A.image (· - x)) ∩ B'').card : ℝ) ≥
      (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (B''.card : ℝ) := by
  intro α
  by_cases hB''empty : B''.card = 0
  · refine ⟨0, ?_⟩
    rw [hB''empty]; simp
  have hB''pos : (0 : ℝ) < (B''.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB''empty)
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr hAne) (Finset.card_le_card hAB))
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hαpos : 0 < α := div_pos hApos hBpos
  have hαB : α * (B.card : ℝ) = (A.card : ℝ) := div_mul_cancel₀ _ hBpos.ne'
  let Abal : G → ℂ := fun x => indFun A x - (α : ℂ) * indFun B x
  letI : Fintype (DualGroup G) := dualFintype G
  have hconv_l2 : (2 : ℝ) ^ (-(2 : ℤ)) * ν * α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 ≤
      ∑ x : G, ‖convFun G Abal (indFun B'') x‖ ^ 2 := by
    have hpar := parseval_norm_sq G (convFun G Abal (indFun B''))
    have h1 : (2 : ℝ) ^ (-(2 : ℤ)) * ν * α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 *
          (Fintype.card G : ℝ) ≤
        ∑ γ : DualGroup G, ‖fourierTransform G (convFun G Abal (indFun B'')) γ‖ ^ 2 := by
      calc (2 : ℝ) ^ (-(2 : ℤ)) * ν * α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 * (Fintype.card G : ℝ)
          = ((2 : ℝ)⁻¹ * (B''.card : ℝ)) ^ 2 * (ν * α * (A.card : ℝ) * (Fintype.card G : ℝ)) := by
            norm_num; ring
        _ ≤ ((2 : ℝ)⁻¹ * (B''.card : ℝ)) ^ 2 * ∑ γ ∈ Γ, ‖fourierTransform G Abal γ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hΓ (sq_nonneg _)
        _ = ∑ γ ∈ Γ, ‖fourierTransform G Abal γ‖ ^ 2 * ((2 : ℝ)⁻¹ * (B''.card : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ ∑ γ ∈ Γ, ‖fourierTransform G Abal γ‖ ^ 2 * ‖fourierTransform G (indFun B'') γ‖ ^ 2 := by
            refine Finset.sum_le_sum (fun γ hγ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            exact pow_le_pow_left₀ (by positivity) (hB''hat γ hγ) 2
        _ = ∑ γ ∈ Γ, ‖fourierTransform G (convFun G Abal (indFun B'')) γ‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun γ _ => by rw [fourier_conv, norm_mul, mul_pow])
        _ ≤ ∑ γ : DualGroup G, ‖fourierTransform G (convFun G Abal (indFun B'')) γ‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    rw [hpar] at h1
    exact le_of_mul_le_mul_right (by linarith) hNpos
  let fC : G → ℝ := fun x => (convFun G (indFun A) (indFun B'') x).re
  let BC : G → ℝ := fun x => (convFun G (indFun B) (indFun B'') x).re
  have hfC_eq_card : ∀ x : G, fC x = (((A.image (· - x)) ∩ B'').card : ℝ) := by
    intro x
    have h1 : fC x = ∑ y : G, if x - y ∈ A ∧ y ∈ B'' then (1 : ℝ) else 0 := by
      simp only [fC, convFun, Complex.re_sum, indFun]
      refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp_all)
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun y _ => -y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Finset.mem_inter, Finset.mem_image]
      exact ⟨⟨x - y, hy.1, by abel⟩, hB''sym y hy.2⟩
    · intro y₁ _ y₂ _ h; exact neg_inj.mp h
    · intro z hz
      rw [Finset.mem_inter, Finset.mem_image] at hz
      obtain ⟨⟨a, ha, hax⟩, hzB⟩ := hz
      refine ⟨-z, ?_, neg_neg z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : x - -z = a := by rw [← hax]; abel
      exact ⟨this ▸ ha, hB''sym z hzB⟩
  have hfC_nn : ∀ x, 0 ≤ fC x := fun x => by rw [hfC_eq_card]; exact Nat.cast_nonneg _
  have hfC_sum : (∑ x : G, fC x) = (A.card : ℝ) * (B''.card : ℝ) := by
    simp only [fC, convFun, Complex.re_sum]
    rw [Finset.sum_comm]
    have hin : ∀ y : G, (∑ x : G, (indFun A (x - y) * indFun B'' y).re) =
        if y ∈ B'' then (A.card : ℝ) else 0 := by
      intro y
      simp only [indFun]
      split_ifs with hy
      · simp only [mul_one]
        have hre : (∑ x : G, (if x - y ∈ A then (1 : ℂ) else 0).re) =
            ∑ u : G, if u ∈ A then (1 : ℝ) else 0 :=
          Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by
            change (if x - y ∈ A then (1 : ℂ) else 0).re = if x - y ∈ A then (1 : ℝ) else 0
            split_ifs <;> simp)
        rw [hre, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp
    simp_rw [hin]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]; ring
  have hBC_l2 : (∑ x : G, (BC x) ^ 2) ≤ (B.card : ℝ) * (B''.card : ℝ) ^ 2 := by
    have hBC_nn : ∀ x, 0 ≤ BC x := fun x => by
      simp only [BC, convFun, Complex.re_sum, indFun]
      exact Finset.sum_nonneg (fun y _ => by split_ifs <;> norm_num)
    have hBC_le : ∀ x, BC x ≤ (B''.card : ℝ) := fun x => by
      simp only [BC, convFun, Complex.re_sum, indFun]
      calc (∑ y : G, ((if x - y ∈ B then (1 : ℂ) else 0) * (if y ∈ B'' then 1 else 0)).re)
          ≤ ∑ y : G, if y ∈ B'' then (1 : ℝ) else 0 :=
            Finset.sum_le_sum (fun y _ => by split_ifs <;> norm_num)
        _ = (B''.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
    have hBC_sum : (∑ x : G, BC x) = (B.card : ℝ) * (B''.card : ℝ) := by
      simp only [BC, convFun, Complex.re_sum]
      rw [Finset.sum_comm]
      have hin : ∀ y : G, (∑ x : G, (indFun B (x - y) * indFun B'' y).re) =
          if y ∈ B'' then (B.card : ℝ) else 0 := by
        intro y
        simp only [indFun]
        split_ifs with hy
        · simp only [mul_one]
          have hre : (∑ x : G, (if x - y ∈ B then (1 : ℂ) else 0).re) =
              ∑ u : G, if u ∈ B then (1 : ℝ) else 0 :=
            Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by
              change (if x - y ∈ B then (1 : ℂ) else 0).re = if x - y ∈ B then (1 : ℝ) else 0
              split_ifs <;> simp)
          rw [hre, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        · simp
      simp_rw [hin]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]; ring
    calc (∑ x : G, (BC x) ^ 2) ≤ ∑ x : G, (B''.card : ℝ) * BC x :=
          Finset.sum_le_sum (fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hBC_le x) (hBC_nn x))
      _ = (B''.card : ℝ) * ∑ x : G, BC x := by rw [← Finset.mul_sum]
      _ = (B.card : ℝ) * (B''.card : ℝ) ^ 2 := by rw [hBC_sum]; ring
  have hexp_sq : ∀ x : G,
      ‖convFun G Abal (indFun B'') x‖ ^ 2 = (fC x) ^ 2 + α ^ 2 * (BC x) ^ 2 - 2 * α * (BC x * fC x) := by
    intro x
    have hconv_eq : convFun G Abal (indFun B'') x = (((fC x - α * BC x : ℝ) : ℂ)) := by
      have h1 : convFun G Abal (indFun B'') x =
          convFun G (indFun A) (indFun B'') x - (α : ℂ) * convFun G (indFun B) (indFun B'') x := by
        simp only [convFun, Abal, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [h1]
      have himA : (convFun G (indFun A) (indFun B'') x).im = 0 := by
        simp only [convFun, Complex.im_sum, indFun]
        exact Finset.sum_eq_zero (fun y _ => by split_ifs <;> simp)
      have himB : (convFun G (indFun B) (indFun B'') x).im = 0 := by
        simp only [convFun, Complex.im_sum, indFun]
        exact Finset.sum_eq_zero (fun y _ => by split_ifs <;> simp)
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, fC, BC]
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          himA, himB, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hconv_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hcross : (1 - (2 : ℝ) ^ (-(4 : ℤ)) * ν) * (A.card : ℝ) * (B''.card : ℝ) ^ 2 ≤
      ∑ x : G, BC x * fC x := by
    have hrew : (∑ x : G, BC x * fC x) =
        ∑ y₁ ∈ B'', ∑ y₂ ∈ B'', ∑ z ∈ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0 := by
      have hBC_eq : ∀ x : G, BC x = ∑ y₁ ∈ B'', if x - y₁ ∈ B then (1 : ℝ) else 0 := fun x => by
        simp only [BC, convFun, Complex.re_sum, indFun]
        trans ∑ y₁ : G, if y₁ ∈ B'' then (if x - y₁ ∈ B then (1 : ℝ) else 0) else 0
        · refine Finset.sum_congr rfl (fun y₁ _ => by split_ifs <;> simp)
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hfC_eq : ∀ x : G, fC x = ∑ y₂ ∈ B'', if x - y₂ ∈ A then (1 : ℝ) else 0 := fun x => by
        simp only [fC, convFun, Complex.re_sum, indFun]
        trans ∑ y₂ : G, if y₂ ∈ B'' then (if x - y₂ ∈ A then (1 : ℝ) else 0) else 0
        · refine Finset.sum_congr rfl (fun y₂ _ => by split_ifs <;> simp)
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [hBC_eq, hfC_eq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y₂ _ => ?_)
      have hshift : (∑ x : G, (if x - y₁ ∈ B then (1 : ℝ) else 0) * (if x - y₂ ∈ A then 1 else 0)) =
          ∑ z : G, (if z ∈ B then (1 : ℝ) else 0) * (if z + y₁ - y₂ ∈ A then 1 else 0) :=
        Fintype.sum_equiv (Equiv.subRight y₁) _ _ (fun x => by
          simp only [Equiv.subRight_apply]
          have : x - y₁ + y₁ - y₂ = x - y₂ := by abel
          rw [this])
      rw [hshift]
      trans ∑ z : G, if z ∈ B then (if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) else 0
      · refine Finset.sum_congr rfl (fun z _ => by split_ifs <;> simp)
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrew]
    have hpair : ∀ y₁ ∈ B'', ∀ y₂ ∈ B'',
        (A.card : ℝ) - (2 : ℝ) ^ (-(4 : ℤ)) * ν * (A.card : ℝ) ≤
          ∑ z ∈ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0 := by
      intro y₁ hy₁ y₂ hy₂
      have hall : (∑ z : G, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
        have h1 : (∑ z : G, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) =
            ∑ u : G, if u ∈ A then (1 : ℝ) else 0 :=
          Fintype.sum_equiv (Equiv.addRight (y₁ - y₂)) _ _ (fun z => by
            change (if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) = if z + (y₁ - y₂) ∈ A then 1 else 0
            have : z + y₁ - y₂ = z + (y₁ - y₂) := by abel
            rw [this])
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcomp : (∑ z : G, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) =
          (∑ z ∈ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) +
          ∑ z ∈ Finset.univ \ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ B)]
      have hout : (∑ z ∈ Finset.univ \ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) ≤
          ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) := by
        have hle1 : (∑ z ∈ Finset.univ \ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0) ≤
            ∑ z ∈ Finset.univ \ B, if z ∈ sumset2 (sumset2 B'' B'') B \ B then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun z hz => ?_)
          have hzB : z ∉ B := (Finset.mem_sdiff.mp hz).2
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rw [Finset.mem_sdiff]
            refine ⟨?_, hzB⟩
            simp only [sumset2, Finset.mem_image₂]
            exact ⟨(-y₁) + y₂, ⟨-y₁, hB''sym y₁ hy₁, y₂, hy₂, rfl⟩, z + y₁ - y₂, hAB h1, by abel⟩
          · norm_num
          · norm_num
        calc (∑ z ∈ Finset.univ \ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0)
            ≤ ∑ z ∈ Finset.univ \ B, if z ∈ sumset2 (sumset2 B'' B'') B \ B then (1 : ℝ) else 0 := hle1
          _ ≤ ∑ z : G, if z ∈ sumset2 (sumset2 B'' B'') B \ B then (1 : ℝ) else 0 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> norm_num)
          _ = ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, mul_one]
      have hDiff' : ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤
          (2 : ℝ) ^ (-(4 : ℤ)) * ν * (A.card : ℝ) := by
        calc ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ)
            ≤ (2 : ℝ) ^ (-(4 : ℤ)) * ν * α * (B.card : ℝ) := hDiff
          _ = (2 : ℝ) ^ (-(4 : ℤ)) * ν * (A.card : ℝ) := by rw [mul_assoc, hαB]
      linarith
    calc (1 - (2 : ℝ) ^ (-(4 : ℤ)) * ν) * (A.card : ℝ) * (B''.card : ℝ) ^ 2
        = ∑ _y₁ ∈ B'', ∑ _y₂ ∈ B'', ((A.card : ℝ) - (2 : ℝ) ^ (-(4 : ℤ)) * ν * (A.card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y₁ ∈ B'', ∑ y₂ ∈ B'', ∑ z ∈ B, if z + y₁ - y₂ ∈ A then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun y₁ hy₁ => Finset.sum_le_sum (fun y₂ hy₂ => hpair y₁ hy₁ y₂ hy₂))
  have hfC_l2 : (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 ≤
      ∑ x : G, (fC x) ^ 2 := by
    simp_rw [hexp_sq] at hconv_l2
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hconv_l2
    have hα2 : α ^ 2 * ∑ x : G, (BC x) ^ 2 ≤ α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 := by
      calc α ^ 2 * ∑ x : G, (BC x) ^ 2
          ≤ α ^ 2 * ((B.card : ℝ) * (B''.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hBC_l2 (sq_nonneg α)
        _ = α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 := by
            rw [sq, mul_assoc, ← mul_assoc α (B.card : ℝ), hαB]; ring
    have hcross2 := mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ 2 * α)
    have h22 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
    have h24 : (2 : ℝ) ^ (-(4 : ℤ)) = 1 / 16 := by norm_num
    have h23 : (2 : ℝ) ^ (-(3 : ℤ)) = 1 / 8 := by norm_num
    rw [h22] at hconv_l2; rw [h24] at hcross2; rw [h23]
    nlinarith
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset G) fC
    ⟨0, Finset.mem_univ 0⟩
  have hfC_ub : (∑ x : G, (fC x) ^ 2) ≤ fC x₀ * ((A.card : ℝ) * (B''.card : ℝ)) := by
    calc (∑ x : G, (fC x) ^ 2) ≤ ∑ x : G, fC x₀ * fC x :=
          Finset.sum_le_sum (fun x _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hx₀_max x (Finset.mem_univ x)) (hfC_nn x))
      _ = fC x₀ * ∑ x : G, fC x := by rw [← Finset.mul_sum]
      _ = fC x₀ * ((A.card : ℝ) * (B''.card : ℝ)) := by rw [hfC_sum]
  refine ⟨x₀, ?_⟩
  rw [← hfC_eq_card x₀]
  have hAB''_pos : 0 < (A.card : ℝ) * (B''.card : ℝ) := mul_pos hApos hB''pos
  have hmul : (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (B''.card : ℝ) * ((A.card : ℝ) * (B''.card : ℝ)) ≤
      fC x₀ * ((A.card : ℝ) * (B''.card : ℝ)) := by
    have : (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (B''.card : ℝ) * ((A.card : ℝ) * (B''.card : ℝ)) =
        (1 + (2 : ℝ) ^ (-(3 : ℤ)) * ν) * α * (A.card : ℝ) * (B''.card : ℝ) ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hmul hAB''_pos

private lemma calL_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : calL b ≤ calL a := by
  unfold calL
  have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
  have h2 : Real.log (1 / b) ≤ Real.log (1 / a) := Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le ha hab)) h1
  have h3 : (⌈Real.log (1 / b)⌉ : ℤ) ≤ ⌈Real.log (1 / a)⌉ := Int.ceil_mono h2
  have h4 : (⌈Real.log (1 / b)⌉ : ℝ) ≤ (⌈Real.log (1 / a)⌉ : ℝ) := by exact_mod_cast h3
  linarith

private lemma calL_half_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : calL (a / 2) ≤ 2 * calL a := by
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog : Real.log (1 / (a / 2)) ≤ Real.log (1 / a) + 1 := by
    have heq : 1 / (a / 2) = 2 * (1 / a) := by ring
    rw [heq, Real.log_mul (by norm_num) (one_div_pos.mpr ha).ne']
    linarith
  have hceil : (⌈Real.log (1 / (a / 2))⌉ : ℤ) ≤ ⌈Real.log (1 / a)⌉ + 1 := by
    rw [Int.ceil_le]
    push_cast
    linarith [Int.le_ceil (Real.log (1 / a))]
  have hceilR : (⌈Real.log (1 / (a / 2))⌉ : ℝ) ≤ (⌈Real.log (1 / a)⌉ : ℝ) + 1 := by
    exact_mod_cast hceil
  have hlog_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha).mpr ha1)
  have hcal_ge : 2 ≤ calL a := by
    unfold calL
    have : (0 : ℝ) ≤ (⌈Real.log (1 / a)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg hlog_nn
    linarith
  unfold calL at hcal_ge ⊢
  linarith

private lemma density_increment_from_L3 {G : Type} [AddCommGroup G] [Fintype G]
    (B B' A₁ A : Finset G) (α : ℝ)
    (hB'sub : B' ⊆ B) (hA₁sub : A₁ ⊆ B') (hAsub : A ⊆ B)
    (hA₁ne : A₁.Nonempty) (hAne : A.Nonempty)
    (hα_pos : 0 < α) (hα_le : α ≤ (2 : ℝ) ^ (-(6 : ℤ)))
    (h2α_1 : 2 * α ≤ (A₁.card : ℝ) / (B'.card : ℝ))
    (h2α_A : 2 * α ≤ (A.card : ℝ) / (B.card : ℝ))
    (hL3 : let αA : ℝ := (A.card : ℝ) / (B.card : ℝ)
           let Abal : G → ℂ := fun x => indFun A x - (αA : ℂ) * indFun B x
           letI : Fintype (DualGroup G) := dualFintype G
           (∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) ≥
             (1 / 2 : ℝ) * αA * (A₁.card : ℝ) * (A.card : ℝ) * (Fintype.card G : ℝ)) :
    let αA : ℝ := (A.card : ℝ) / (B.card : ℝ)
    ∃ Λ : Finset (DualGroup G),
      (Λ.card : ℝ) ≤ (2 : ℝ) ^ 19 * calL α * α⁻¹ ∧
      ∀ B'' : Finset G,
        IsSymmetric B'' →
        HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) →
        ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(19 : ℤ)) * α * (B.card : ℝ) →
        ((sumset2 B'' B' \ B').card : ℝ) ≤
          (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α) ^ 2)) * (B'.card : ℝ) →
        ∃ x : G, (((A.image (· - x)) ∩ B'').card : ℝ) ≥
          (1 + (2 : ℝ) ^ (-(18 : ℤ))) * αA * (B''.card : ℝ) := by
  intro αA
  letI : Fintype (DualGroup G) := dualFintype G
  let α₁ : ℝ := (A₁.card : ℝ) / (B'.card : ℝ)
  let Abal : G → ℂ := fun x => indFun A x - (αA : ℂ) * indFun B x
  have hB'ne : B'.Nonempty := hA₁ne.mono hA₁sub
  have hBne : B.Nonempty := hB'ne.mono hB'sub
  have hA₁pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₁ne)
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hB'pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB'ne)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hα₁_pos : 0 < α₁ := div_pos hA₁pos hB'pos
  have hαA_pos : 0 < αA := div_pos hApos hBpos
  have hαA_le1 : αA ≤ 1 := (div_le_one hBpos).mpr (Nat.cast_le.mpr (Finset.card_le_card hAsub))
  have hα_le1 : α ≤ 1 := le_trans hα_le (by norm_num)
  have hl1_A₁ : l1Norm G (indFun A₁) = (A₁.card : ℝ) := by
    unfold l1Norm indFun
    have : ∀ x : G, ‖if x ∈ A₁ then (1 : ℂ) else 0‖ = if x ∈ A₁ then (1 : ℝ) else 0 :=
      fun x => by split_ifs <;> simp
    simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Truncate at η = αA / 4
  let η : ℝ := (1 / 4 : ℝ) * αA
  have hη_pos : 0 < η := by positivity
  have hη_ge_halfα : α / 2 ≤ η := by dsimp only [η]; linarith [h2α_A]
  have hη_le1 : η ≤ 1 := by dsimp only [η]; linarith
  let Δ : Finset (DualGroup G) := DeltaEtaFun G η (indFun A₁)
  -- Parseval on Abal: ∑_γ ‖Abal^(γ)‖^2 ≤ |A| * N
  have hAbal_par : (∑ γ : DualGroup G, ‖fourierTransform G Abal γ‖ ^ 2) ≤
      (A.card : ℝ) * (Fintype.card G : ℝ) := by
    rw [parseval_norm_sq]
    have hl2 : (∑ x : G, ‖Abal x‖ ^ 2) ≤ (A.card : ℝ) := by
      have hterm : ∀ x : G, ‖Abal x‖ ^ 2 =
          if x ∈ A then (1 - αA) ^ 2 else if x ∈ B then αA ^ 2 else 0 := by
        intro x
        simp only [Abal, indFun]
        by_cases hxA : x ∈ A
        · have hxB : x ∈ B := hAsub hxA
          simp only [hxA, hxB, ite_true, mul_one]
          have : (1 : ℂ) - (αA : ℂ) = (((1 - αA : ℝ) : ℂ)) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · by_cases hxB : x ∈ B
          · simp only [hxA, hxB, ite_false, ite_true, mul_one, zero_sub, norm_neg,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · simp [hxA, hxB]
      simp_rw [hterm]
      have hsplit : (∑ x : G, if x ∈ A then (1 - αA) ^ 2 else if x ∈ B then αA ^ 2 else 0) =
          (A.card : ℝ) * (1 - αA) ^ 2 + ((B \ A).card : ℝ) * αA ^ 2 := by
        have h1 : ∀ x : G, (if x ∈ A then (1 - αA) ^ 2 else if x ∈ B then αA ^ 2 else 0) =
            (if x ∈ A then (1 - αA) ^ 2 else 0) + (if x ∈ B \ A then αA ^ 2 else 0) := by
          intro x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [Finset.mem_sdiff, h1, h2]
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1 <;>
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      rw [hsplit]
      have hsdiff : ((B \ A).card : ℝ) = (B.card : ℝ) - (A.card : ℝ) := by
        have := Finset.card_sdiff_add_card_eq_card hAsub
        have hR : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast this
        linarith
      rw [hsdiff]
      have hαB : αA * (B.card : ℝ) = (A.card : ℝ) := div_mul_cancel₀ _ hBpos.ne'
      have heq : (A.card : ℝ) * (1 - αA) ^ 2 + ((B.card : ℝ) - (A.card : ℝ)) * αA ^ 2 =
          (1 - αA) * (A.card : ℝ) := by
        calc (A.card : ℝ) * (1 - αA) ^ 2 + ((B.card : ℝ) - (A.card : ℝ)) * αA ^ 2
            = (A.card : ℝ) * (1 - 2 * αA) + αA * (αA * (B.card : ℝ)) := by ring
          _ = (A.card : ℝ) * (1 - 2 * αA) + αA * (A.card : ℝ) := by rw [hαB]
          _ = (1 - αA) * (A.card : ℝ) := by ring
      rw [heq]
      nlinarith
    have := mul_le_mul_of_nonneg_left hl2 hNpos.le
    linarith
  have hΔ_L3 : (1 / 4 : ℝ) * αA * (A₁.card : ℝ) * (A.card : ℝ) * (Fintype.card G : ℝ) ≤
      ∑ γ ∈ Δ, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2 := by
    have hsplit : (∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) =
        (∑ γ ∈ Δ, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) +
        ∑ γ ∈ Finset.univ \ Δ, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Δ)]
    have hout : (∑ γ ∈ Finset.univ \ Δ, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) ≤
        (1 / 4 : ℝ) * αA * (A₁.card : ℝ) * (A.card : ℝ) * (Fintype.card G : ℝ) := by
      calc (∑ γ ∈ Finset.univ \ Δ, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2)
          ≤ ∑ γ ∈ Finset.univ \ Δ, (η * (A₁.card : ℝ)) * ‖fourierTransform G Abal γ‖ ^ 2 := by
            refine Finset.sum_le_sum (fun γ hγ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            have hnot : γ ∉ Δ := (Finset.mem_sdiff.mp hγ).2
            simp only [Δ, DeltaEtaFun, Finset.mem_filter, Finset.mem_univ, true_and, hl1_A₁, not_le] at hnot
            exact hnot.le
        _ = (η * (A₁.card : ℝ)) * ∑ γ ∈ Finset.univ \ Δ, ‖fourierTransform G Abal γ‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (η * (A₁.card : ℝ)) * ∑ γ : DualGroup G, ‖fourierTransform G Abal γ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (by positivity)
        _ ≤ (η * (A₁.card : ℝ)) * ((A.card : ℝ) * (Fintype.card G : ℝ)) :=
            mul_le_mul_of_nonneg_left hAbal_par (by positivity)
        _ = (1 / 4 : ℝ) * αA * (A₁.card : ℝ) * (A.card : ℝ) * (Fintype.card G : ℝ) := by
            dsimp only [η]; ring
    linarith
  -- Dyadic slicing Δ_j for j < J where 2^J * η > 1
  let J : ℕ := Nat.ceil (η⁻¹) + 1
  have h2J : 1 < (2 : ℝ) ^ J * η := by
    have hpow : (J : ℝ) < (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self (n := J)
    have hJgt : η⁻¹ < (J : ℝ) := by
      have := Nat.le_ceil η⁻¹
      have : (Nat.ceil η⁻¹ : ℝ) < (J : ℝ) := by exact_mod_cast Nat.lt_succ_self (Nat.ceil η⁻¹)
      linarith
    have h1 : η⁻¹ < (2 : ℝ) ^ J := lt_trans hJgt hpow
    have h2 := mul_lt_mul_of_pos_right h1 hη_pos
    rwa [inv_mul_cancel₀ hη_pos.ne'] at h2
  let Δs : ℕ → Finset (DualGroup G) := fun j =>
    Δ.filter (fun γ =>
      (2 : ℝ) ^ j * η * (A₁.card : ℝ) ≤ ‖fourierTransform G (indFun A₁) γ‖ ∧
      ‖fourierTransform G (indFun A₁) γ‖ < (2 : ℝ) ^ (j + 1) * η * (A₁.card : ℝ))
  have hΔs_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) Δs := by
    intro i _ j _ hij
    change Disjoint (Δs i) (Δs j)
    rw [Finset.disjoint_left]
    intro γ hγi hγj
    simp only [Δs, Finset.mem_filter] at hγi hγj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (2 : ℝ) ^ (i + 1) * η * (A₁.card : ℝ) ≤ (2 : ℝ) ^ j * η * (A₁.card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hη_pos.le) hA₁pos.le
      linarith [hγi.2.2, hγj.2.1]
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (2 : ℝ) ^ (j + 1) * η * (A₁.card : ℝ) ≤ (2 : ℝ) ^ i * η * (A₁.card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hη_pos.le) hA₁pos.le
      linarith [hγj.2.2, hγi.2.1]
  have hΔ_cover : Δ = (Finset.range J).biUnion Δs := by
    ext γ
    simp only [Finset.mem_biUnion, Finset.mem_range, Δs, Finset.mem_filter]
    constructor
    · intro hγ
      have hγ_ge : η * (A₁.card : ℝ) ≤ ‖fourierTransform G (indFun A₁) γ‖ := by
        simp only [Δ, DeltaEtaFun, Finset.mem_filter, Finset.mem_univ, true_and, hl1_A₁] at hγ
        exact hγ
      have hγ_le : ‖fourierTransform G (indFun A₁) γ‖ ≤ (A₁.card : ℝ) := by
        calc ‖fourierTransform G (indFun A₁) γ‖
            ≤ ∑ x : G, ‖indFun A₁ x * evalChar γ x‖ := norm_sum_le _ _
          _ = l1Norm G (indFun A₁) :=
              Finset.sum_congr rfl (fun x _ => by rw [norm_mul, evalChar_norm, mul_one])
          _ = (A₁.card : ℝ) := hl1_A₁
      have hex : ∃ k : ℕ, ‖fourierTransform G (indFun A₁) γ‖ < (2 : ℝ) ^ (k + 1) * η * (A₁.card : ℝ) := by
        refine ⟨J, ?_⟩
        have h1 : (A₁.card : ℝ) < (2 : ℝ) ^ J * η * (A₁.card : ℝ) := by
          have := mul_lt_mul_of_pos_right h2J hA₁pos
          linarith
        have h2 : (2 : ℝ) ^ J * η * (A₁.card : ℝ) ≤ (2 : ℝ) ^ (J + 1) * η * (A₁.card : ℝ) := by
          have : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hη_pos.le) hA₁pos.le
        linarith
      let j := Nat.find hex
      have hj_lt : ‖fourierTransform G (indFun A₁) γ‖ < (2 : ℝ) ^ (j + 1) * η * (A₁.card : ℝ) :=
        Nat.find_spec hex
      have hj_ge : (2 : ℝ) ^ j * η * (A₁.card : ℝ) ≤ ‖fourierTransform G (indFun A₁) γ‖ := by
        cases hj0 : j with
        | zero => simpa using hγ_ge
        | succ m =>
          have hnot := Nat.find_min hex (show m < j by omega)
          push_neg at hnot
          exact hnot
      have hj_lt_J : j < J := by
        by_contra hge
        push_neg at hge
        have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hge
        have h1 : (A₁.card : ℝ) < (2 : ℝ) ^ J * η * (A₁.card : ℝ) := by
          have := mul_lt_mul_of_pos_right h2J hA₁pos; linarith
        have h2 : (2 : ℝ) ^ J * η * (A₁.card : ℝ) ≤ (2 : ℝ) ^ j * η * (A₁.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hη_pos.le) hA₁pos.le
        linarith
      exact ⟨j, hj_lt_J, hγ, hj_ge, hj_lt⟩
    · rintro ⟨_, _, hγ, _⟩; exact hγ
  -- Apply prove_claim_14 to each slice j < J with ε = exp(-2^5 * (calL α)^2)
  let ε : ℝ := Real.exp (-((2 : ℝ) ^ 5 * (calL α) ^ 2))
  have hε_pos : 0 < ε := Real.exp_pos _
  let Γ : Finset (DualGroup G) := DeltaEtaSet G ε B'
  have hcalLα_ge2 : 2 ≤ calL α := by
    unfold calL
    have h1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
    have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
    linarith
  have hcalLα₁_le : calL α₁ ≤ calL α := calL_anti hα_pos (by linarith [h2α_1])
  have hslice : ∀ j : ℕ, ∃ (Δ'j Λj : Finset (DualGroup G)),
      Δ'j ⊆ Δs j ∧
      (2 : ℝ) ^ (-(12 : ℤ)) * ((2 : ℝ) ^ j * η) * (∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2) ≤
        ∑ γ ∈ Δ'j, ‖fourierTransform G Abal γ‖ ^ 2 ∧
      (Λj.card : ℝ) ≤ (2 : ℝ) ^ 14 * calL α₁ * ((2 : ℝ) ^ j * η)⁻¹ ∧
      ∀ γ ∈ Δ'j, ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, ∃ u ∈ spanSigned Λj, γ = g₁ - g₂ + u := by
    intro j
    let ηj : ℝ := (2 : ℝ) ^ j * η
    have hηj_pos : 0 < ηj := by positivity
    by_cases hηj1 : ηj ≤ 1
    · -- Non-trivial slice: invoke prove_claim_14 on B', f = 1_{A₁}
      let f : B' → ℂ := fun x => if (x : G) ∈ A₁ then 1 else 0
      have hfne : ∃ x : B', f x ≠ 0 := by
        obtain ⟨a, ha⟩ := hA₁ne
        exact ⟨⟨a, hA₁sub ha⟩, by simp [f, ha]⟩
      have hfExt_eq : extendZero B' f = indFun A₁ := by
        funext x
        simp only [extendZero, f, indFun]
        by_cases hxB' : x ∈ B'
        · simp [hxB']
        · have hxA₁ : x ∉ A₁ := fun h => hxB' (hA₁sub h)
          simp [hxB', hxA₁]
      have hα_f : l1Norm B' f / (linfNorm B' f * (B'.card : ℝ)) = α₁ := by
        have hl1f : l1Norm B' f = (A₁.card : ℝ) := by
          unfold l1Norm f
          have h1 : (∑ x : B', ‖if (x : G) ∈ A₁ then (1 : ℂ) else 0‖) =
              ∑ x ∈ B', if x ∈ A₁ then (1 : ℝ) else 0 := by
            rw [← Finset.sum_attach B' (fun x => if x ∈ A₁ then (1 : ℝ) else 0)]
            refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
          rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA₁sub,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hlinff : linfNorm B' f = 1 := by
          haveI : Nonempty B' := ⟨⟨hB'ne.choose, hB'ne.choose_spec⟩⟩
          apply le_antisymm
          · unfold linfNorm
            refine ciSup_le (fun x => by dsimp only [f]; split_ifs <;> simp)
          · obtain ⟨a, ha⟩ := hA₁ne
            have h := le_linfNorm f ⟨a, hA₁sub ha⟩
            simpa [f, ha] using h
        rw [hl1f, hlinff, one_mul]
      have hε_le : ε ≤ Real.exp (-8 * calL ηj * calL α₁) := by
        refine Real.exp_le_exp.mpr ?_
        have hηj_ge : α / 2 ≤ ηj := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have h2 : η ≤ ηj := by dsimp only [ηj]; nlinarith
          linarith [hη_ge_halfα]
        have hcalLηj : calL ηj ≤ 2 * calL α :=
          le_trans (calL_anti (by positivity) hηj_ge) (calL_half_le hα_pos hα_le1)
        have hcalLηj_nn : 0 ≤ calL ηj := by
          unfold calL
          have h1 : 0 ≤ Real.log (1 / ηj) := Real.log_nonneg ((one_le_div hηj_pos).mpr hηj1)
          have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / ηj)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
          linarith
        have hcalLα₁_nn : 0 ≤ calL α₁ := by
          have hα₁_le1 : α₁ ≤ 1 := (div_le_one hB'pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA₁sub))
          unfold calL
          have h1 : 0 ≤ Real.log (1 / α₁) := Real.log_nonneg ((one_le_div hα₁_pos).mpr hα₁_le1)
          have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α₁)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
          linarith
        have hprod : calL ηj * calL α₁ ≤ (2 * calL α) * calL α :=
          mul_le_mul hcalLηj hcalLα₁_le hcalLα₁_nn (by linarith)
        have hsq : 0 ≤ (calL α) ^ 2 := sq_nonneg _
        nlinarith
      let ωj : DualGroup G → ℝ := fun γ => if γ ∈ Δs j then ‖fourierTransform G Abal γ‖ ^ 2 else 0
      have hωj_nn : ∀ γ, 0 ≤ ωj γ := fun γ => by dsimp only [ωj]; split_ifs <;> positivity
      have hωj_supp : ∀ γ, ωj γ ≠ 0 → γ ∈ DeltaEtaFun G ηj (extendZero B' f) := by
        intro γ hγ
        dsimp only [ωj] at hγ
        split_ifs at hγ with hmem
        · rw [hfExt_eq]
          simp only [DeltaEtaFun, Finset.mem_filter, Finset.mem_univ, true_and, hl1_A₁]
          exact (Finset.mem_filter.mp hmem).2.1
        · exact False.elim (hγ rfl)
      have h14 := prove_claim_14 G B' f ηj ε hB'ne hfne hηj_pos hηj1 hε_pos.le
        (by rwa [hα_f]) ωj hωj_nn hωj_supp
      obtain ⟨Δ0, _, hΔ0_sum, ⟨Λj, hΛj_card, hΛj_cov⟩⟩ := h14
      rw [hα_f] at hΛj_card
      refine ⟨Δ0 ∩ Δs j, Λj, Finset.inter_subset_right, ?_, hΛj_card,
        fun γ hγ => hΛj_cov γ (Finset.mem_inter.mp hγ).1⟩
      have hl1_ωj : l1NormDual G ωj = ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2 := by
        unfold l1NormDual
        have h1 : ∀ γ : DualGroup G, |ωj γ| = if γ ∈ Δs j then ‖fourierTransform G Abal γ‖ ^ 2 else 0 :=
          fun γ => abs_of_nonneg (hωj_nn γ)
        simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsum_inter : (∑ γ ∈ Δ0 ∩ Δs j, ‖fourierTransform G Abal γ‖ ^ 2) = ∑ γ ∈ Δ0, ωj γ := by
        have h1 : (∑ γ ∈ Δ0, ωj γ) = ∑ γ ∈ Δ0 ∩ Δs j, ωj γ := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left (fun γ hγ hnot => ?_)
          have h2 : γ ∉ Δs j := fun h => hnot (Finset.mem_inter.mpr ⟨hγ, h⟩)
          simp [ωj, h2]
        rw [h1]
        refine Finset.sum_congr rfl (fun γ hγ => by simp [ωj, (Finset.mem_inter.mp hγ).2])
      rw [hsum_inter, ← hl1_ωj]
      exact hΔ0_sum
    · -- ηj > 1 -> Δs j = ∅
      push_neg at hηj1
      have hempty : Δs j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have hge := (Finset.mem_filter.mp hγ).2.1
        have hle : ‖fourierTransform G (indFun A₁) γ‖ ≤ (A₁.card : ℝ) := by
          calc ‖fourierTransform G (indFun A₁) γ‖
              ≤ ∑ x : G, ‖indFun A₁ x * evalChar γ x‖ := norm_sum_le _ _
            _ = l1Norm G (indFun A₁) :=
                Finset.sum_congr rfl (fun x _ => by rw [norm_mul, evalChar_norm, mul_one])
            _ = (A₁.card : ℝ) := hl1_A₁
        have : (A₁.card : ℝ) < ηj * (A₁.card : ℝ) := by nlinarith
        linarith
      refine ⟨∅, ∅, Finset.empty_subset _, by rw [hempty]; simp, ?_, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      have hcalLα₁_nn : 0 ≤ calL α₁ := by
        have hα₁_le1 : α₁ ≤ 1 := (div_le_one hB'pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA₁sub))
        unfold calL
        have h1 : 0 ≤ Real.log (1 / α₁) := Real.log_nonneg ((one_le_div hα₁_pos).mpr hα₁_le1)
        have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α₁)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
        linarith
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hcalLα₁_nn) (inv_nonneg.mpr hηj_pos.le)
  choose Δ'f Λf hΔ'f_sub hΔ'f_sum hΛf_card hΛf_cov using hslice
  let Δ' : Finset (DualGroup G) := (Finset.range J).biUnion Δ'f
  let Λ : Finset (DualGroup G) := (Finset.range J).biUnion Λf
  -- Bound Λ.card ≤ 2^19 * calL α * α⁻¹
  have hΛ_card : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 19 * calL α * α⁻¹ := by
    have hcard_sum : (Λ.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((Λf j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hgeom : (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹) ≤ 2 := by
      have h1 : ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) ^ j := fun j => by
        rw [one_div, inv_pow]
      simp_rw [h1]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ J := pow_nonneg (by norm_num) J
      have hdiv : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
      rw [hdiv]; linarith
    have hcalLα₁_nn : 0 ≤ calL α₁ := by
      have hα₁_le1 : α₁ ≤ 1 := (div_le_one hB'pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA₁sub))
      unfold calL
      have h1 : 0 ≤ Real.log (1 / α₁) := Real.log_nonneg ((one_le_div hα₁_pos).mpr hα₁_le1)
      have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α₁)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
      linarith
    have hsum_le : (∑ j ∈ Finset.range J, ((Λf j).card : ℝ)) ≤
        (2 : ℝ) ^ 15 * calL α₁ * η⁻¹ := by
      calc (∑ j ∈ Finset.range J, ((Λf j).card : ℝ))
          ≤ ∑ j ∈ Finset.range J, (2 : ℝ) ^ 14 * calL α₁ * ((2 : ℝ) ^ j * η)⁻¹ :=
            Finset.sum_le_sum (fun j _ => hΛf_card j)
        _ = (2 : ℝ) ^ 14 * calL α₁ * η⁻¹ * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by rw [mul_inv]; ring)
        _ ≤ (2 : ℝ) ^ 14 * calL α₁ * η⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left hgeom
              (mul_nonneg (mul_nonneg (by norm_num) hcalLα₁_nn) (inv_nonneg.mpr hη_pos.le))
        _ = (2 : ℝ) ^ 15 * calL α₁ * η⁻¹ := by ring
    have hη_inv : η⁻¹ ≤ 2 * α⁻¹ := by
      have := inv_anti₀ (div_pos hα_pos (by norm_num)) hη_ge_halfα
      have heq : (α / 2)⁻¹ = 2 * α⁻¹ := by field_simp [hα_pos.ne']
      linarith
    have hcalLα_pos : 0 < calL α := by linarith
    have hprod : calL α₁ * η⁻¹ ≤ calL α * (2 * α⁻¹) :=
      mul_le_mul hcalLα₁_le hη_inv (inv_nonneg.mpr hη_pos.le) hcalLα_pos.le
    have hfin : (2 : ℝ) ^ 15 * calL α₁ * η⁻¹ ≤ (2 : ℝ) ^ 19 * calL α * α⁻¹ := by
      have hca : 0 ≤ calL α * α⁻¹ := mul_nonneg hcalLα_pos.le (inv_nonneg.mpr hα_pos.le)
      have h1 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 15)
      linarith
    exact le_trans hcard_sum (le_trans hsum_le hfin)
  -- Lower bound ∑_{γ ∈ Δ'} ‖Abal^(γ)‖^2 ≥ 2^(-15) * αA * |A| * N
  have hΔ'_sum : (2 : ℝ) ^ (-(15 : ℤ)) * αA * (A.card : ℝ) * (Fintype.card G : ℝ) ≤
      ∑ γ ∈ Δ', ‖fourierTransform G Abal γ‖ ^ 2 := by
    have hdisj' : Set.PairwiseDisjoint (Finset.range J : Set ℕ) Δ'f :=
      fun i hi j hj hij => Disjoint.mono (hΔ'f_sub i) (hΔ'f_sub j) (hΔs_disj hi hj hij)
    rw [Finset.sum_biUnion hdisj']
    have hc13_nn : 0 ≤ (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ :=
      mul_nonneg (by norm_num) (inv_nonneg.mpr hA₁pos.le)
    have hterm : ∀ j ∈ Finset.range J,
        (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ *
          (∑ γ ∈ Δs j, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) ≤
        ∑ γ ∈ Δ'f j, ‖fourierTransform G Abal γ‖ ^ 2 := by
      intro j _
      have h1 : (∑ γ ∈ Δs j, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2) ≤
          (2 : ℝ) ^ (j + 1) * η * (A₁.card : ℝ) * ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun γ hγ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        exact (Finset.mem_filter.mp hγ).2.2.le
      have h2 := mul_le_mul_of_nonneg_left h1 hc13_nn
      have h3 : (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ *
            ((2 : ℝ) ^ (j + 1) * η * (A₁.card : ℝ) * ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2) =
          (2 : ℝ) ^ (-(12 : ℤ)) * ((2 : ℝ) ^ j * η) * ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2 := by
        have h213 : (2 : ℝ) ^ (-(13 : ℤ)) = (2 : ℝ) ^ (-(12 : ℤ)) * (1 / 2) := by norm_num
        have hAinv : (A₁.card : ℝ)⁻¹ * (A₁.card : ℝ) = 1 := inv_mul_cancel₀ hA₁pos.ne'
        rw [h213, pow_succ]
        calc (2 : ℝ) ^ (-(12 : ℤ)) * (1 / 2) * (A₁.card : ℝ)⁻¹ *
              ((2 : ℝ) ^ j * 2 * η * (A₁.card : ℝ) * ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2)
            = (2 : ℝ) ^ (-(12 : ℤ)) * ((2 : ℝ) ^ j * η) * ((A₁.card : ℝ)⁻¹ * (A₁.card : ℝ)) *
              ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2 := by ring
          _ = (2 : ℝ) ^ (-(12 : ℤ)) * ((2 : ℝ) ^ j * η) * ∑ γ ∈ Δs j, ‖fourierTransform G Abal γ‖ ^ 2 := by
              rw [hAinv, mul_one]
      exact le_trans (h3 ▸ h2) (hΔ'f_sum j)
    calc (2 : ℝ) ^ (-(15 : ℤ)) * αA * (A.card : ℝ) * (Fintype.card G : ℝ)
        = (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ *
            ((1 / 4 : ℝ) * αA * (A₁.card : ℝ) * (A.card : ℝ) * (Fintype.card G : ℝ)) := by
          have h215 : (2 : ℝ) ^ (-(15 : ℤ)) = (2 : ℝ) ^ (-(13 : ℤ)) * (1 / 4) := by norm_num
          have hAinv : (A₁.card : ℝ)⁻¹ * (A₁.card : ℝ) = 1 := inv_mul_cancel₀ hA₁pos.ne'
          rw [h215]
          calc (2 : ℝ) ^ (-(13 : ℤ)) * (1 / 4) * αA * (A.card : ℝ) * (Fintype.card G : ℝ)
              = (2 : ℝ) ^ (-(13 : ℤ)) * ((A₁.card : ℝ)⁻¹ * (A₁.card : ℝ)) *
                ((1 / 4 : ℝ) * αA * (A.card : ℝ) * (Fintype.card G : ℝ)) := by rw [hAinv]; ring
            _ = (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ *
                ((1 / 4 : ℝ) * αA * (A₁.card : ℝ) * (A.card : ℝ) * (Fintype.card G : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ *
            ∑ γ ∈ Δ, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hΔ_L3 hc13_nn
      _ = ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(13 : ℤ)) * (A₁.card : ℝ)⁻¹ *
            ∑ γ ∈ Δs j, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G Abal γ‖ ^ 2 := by
          rw [hΔ_cover, Finset.sum_biUnion hΔs_disj, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range J, ∑ γ ∈ Δ'f j, ‖fourierTransform G Abal γ‖ ^ 2 :=
          Finset.sum_le_sum hterm
  -- Finish with Λ
  refine ⟨Λ, hΛ_card, ?_⟩
  intro B'' hB''sym hCtrl hDiffB hDiffB'
  have hGamCtrl : HasControl B'' Γ (1 / 8 : ℝ) := by
    have h := corrected_lemma_5_3 B' B'' ((2 : ℝ) ^ (-(4 : ℤ))) ε hB'ne hε_pos hDiffB'
    have heq : 2 * (2 : ℝ) ^ (-(4 : ℤ)) = 1 / 8 := by norm_num
    rwa [heq] at h
  have hB''hat : ∀ γ ∈ Δ', ‖fourierTransform G (indFun B'') γ‖ ≥ (2 : ℝ)⁻¹ * (B''.card : ℝ) := by
    intro γ hγ
    obtain ⟨j, hj, hγj⟩ := Finset.mem_biUnion.mp hγ
    obtain ⟨g₁, hg₁, g₂, hg₂, u, hu, hγeq⟩ := hΛf_cov j γ hγj
    have huΛ : u ∈ spanSigned Λ := spanSigned_mono (Finset.subset_biUnion_of_mem Λf hj) hu
    exact corrected_lemma_5_2 B'' Γ Λ γ ⟨g₁, hg₁, g₂, hg₂, u, huΛ, hγeq⟩ hCtrl hGamCtrl
  have hDiff_nu : ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤
      (2 : ℝ) ^ (-(4 : ℤ)) * (2 : ℝ) ^ (-(15 : ℤ)) * αA * (B.card : ℝ) := by
    refine le_trans hDiffB ?_
    have hpow : (2 : ℝ) ^ (-(19 : ℤ)) = (2 : ℝ) ^ (-(4 : ℤ)) * (2 : ℝ) ^ (-(15 : ℤ)) := by norm_num
    rw [hpow]
    have hα_le_αA : α ≤ αA := by linarith [h2α_A]
    have hc : 0 ≤ (2 : ℝ) ^ (-(4 : ℤ)) * (2 : ℝ) ^ (-(15 : ℤ)) * (B.card : ℝ) :=
      mul_nonneg (by norm_num) hBpos.le
    have h1 := mul_le_mul_of_nonneg_left hα_le_αA (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-(4 : ℤ)) * (2 : ℝ) ^ (-(15 : ℤ)))
    have h2 := mul_le_mul_of_nonneg_right h1 hBpos.le
    linarith
  have h51 := corrected_lemma_5_1 B B'' A Δ' ((2 : ℝ) ^ (-(15 : ℤ))) hAsub hAne (by norm_num)
    hΔ'_sum hB''sym hB''hat hDiff_nu
  obtain ⟨x, hx⟩ := h51
  refine ⟨x, ?_⟩
  have hpow : (2 : ℝ) ^ (-(3 : ℤ)) * (2 : ℝ) ^ (-(15 : ℤ)) = (2 : ℝ) ^ (-(18 : ℤ)) := by norm_num
  rwa [hpow] at hx

private lemma innerCount_conv_indFun_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (A₁ A₂ A₃ : Finset G) :
    0 ≤ (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re := by
  simp only [innerCount, convFun, indFun, Complex.re_sum]
  refine Finset.sum_nonneg (fun x _ => ?_)
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_nonneg (fun y _ => ?_)
  split_ifs <;> simp

private lemma innerCount_conv_indFun_bounds {G : Type*} [AddCommGroup G] [Fintype G]
    (B B' A₁ A₂ A₃ : Finset G) (hA₁ : A₁ ⊆ B') (hA₂ : A₂ ⊆ B) (hA₃ : A₃ ⊆ B) :
    ((A₁.card : ℝ) * (A₃.card : ℝ) - (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ) ≤
      (innerCount G (convFun G (indFun A₁) (indFun B)) (indFun A₃)).re) ∧
    ((A₁.card : ℝ) * (A₂.card : ℝ) - (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ) ≤
      (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun B)).re) ∧
    ((innerCount G (convFun G (indFun A₁) (indFun B)) (indFun B)).re ≤
      (A₁.card : ℝ) * (B.card : ℝ)) := by
  have hrew : ∀ (X Y Z : Finset G),
      (innerCount G (convFun G (indFun X) (indFun Y)) (indFun Z)).re =
        ∑ a ∈ X, ∑ b ∈ Y, if a + b ∈ Z then (1 : ℝ) else 0 := by
    intro X Y Z
    have h1 : (innerCount G (convFun G (indFun X) (indFun Y)) (indFun Z)).re =
        ∑ x : G, ∑ y : G, if x - y ∈ X ∧ y ∈ Y ∧ x ∈ Z then (1 : ℝ) else 0 := by
      simp only [innerCount, convFun, indFun, Complex.re_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp_all)
    rw [h1, Finset.sum_comm]
    have h2 : (∑ y : G, ∑ x : G, if x - y ∈ X ∧ y ∈ Y ∧ x ∈ Z then (1 : ℝ) else 0) =
        ∑ y : G, ∑ u : G, if u ∈ X ∧ y ∈ Y ∧ u + y ∈ Z then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by simp)
    rw [h2, Finset.sum_comm]
    trans ∑ u : G, if u ∈ X then (∑ y : G, if y ∈ Y then (if u + y ∈ Z then (1 : ℝ) else 0) else 0) else 0
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs with hu
      · refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp_all)
      · exact Finset.sum_eq_zero (fun y _ => by simp [hu])
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine ⟨?_, ?_, ?_⟩
  · -- Lower bound on ⟨A₁ * B, A₃⟩
    rw [hrew A₁ B A₃]
    have hper : ∀ a ∈ A₁, (A₃.card : ℝ) - ((sumset2 B' B \ B).card : ℝ) ≤
        ∑ b ∈ B, if a + b ∈ A₃ then (1 : ℝ) else 0 := by
      intro a ha
      let aB : Finset G := B.image (a + ·)
      have haB_card : aB.card = B.card := Finset.card_image_of_injective B (add_right_injective a)
      have hsym : (B \ aB).card = (aB \ B).card := by
        have h1 := Finset.card_sdiff_add_card_inter B aB
        have h2 := Finset.card_sdiff_add_card_inter aB B
        rw [Finset.inter_comm] at h2; omega
      have hsub : aB \ B ⊆ sumset2 B' B \ B := by
        intro z hz
        rw [Finset.mem_sdiff] at hz ⊢
        refine ⟨?_, hz.2⟩
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz.1
        simp only [sumset2, Finset.mem_image₂]
        exact ⟨a, hA₁ ha, b, hb, rfl⟩
      have hsum_eq : (∑ b ∈ B, if a + b ∈ A₃ then (1 : ℝ) else 0) = ((A₃ ∩ aB).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.card_bij (fun b _ => a + b) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_filter] at hb
          exact Finset.mem_inter.mpr ⟨hb.2, Finset.mem_image_of_mem (a + ·) hb.1⟩
        · intro b₁ _ b₂ _ h; exact add_left_cancel h
        · intro z hz
          rw [Finset.mem_inter] at hz
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz.2
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, hz.1⟩, rfl⟩
      rw [hsum_eq]
      have hA3_sdiff : A₃ \ aB ⊆ B \ aB := Finset.sdiff_subset_sdiff hA₃ (Finset.Subset.refl aB)
      have hcard_eq : (A₃ \ aB).card + (A₃ ∩ aB).card = A₃.card := Finset.card_sdiff_add_card_inter A₃ aB
      have hle : (A₃ \ aB).card ≤ (sumset2 B' B \ B).card :=
        le_trans (Finset.card_le_card hA3_sdiff) (hsym ▸ Finset.card_le_card hsub)
      have hR1 : ((A₃ \ aB).card : ℝ) + ((A₃ ∩ aB).card : ℝ) = (A₃.card : ℝ) := by exact_mod_cast hcard_eq
      have hR2 : ((A₃ \ aB).card : ℝ) ≤ ((sumset2 B' B \ B).card : ℝ) := Nat.cast_le.mpr hle
      linarith
    calc (A₁.card : ℝ) * (A₃.card : ℝ) - (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ)
        = ∑ _a ∈ A₁, ((A₃.card : ℝ) - ((sumset2 B' B \ B).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A₁, ∑ b ∈ B, if a + b ∈ A₃ then (1 : ℝ) else 0 := Finset.sum_le_sum hper
  · -- Lower bound on ⟨A₁ * A₂, B⟩
    rw [hrew A₁ A₂ B]
    have hper : ∀ a ∈ A₁, (A₂.card : ℝ) - ((sumset2 B' B \ B).card : ℝ) ≤
        ∑ b ∈ A₂, if a + b ∈ B then (1 : ℝ) else 0 := by
      intro a ha
      have hsplit : (A₂.card : ℝ) =
          (∑ b ∈ A₂, if a + b ∈ B then (1 : ℝ) else 0) +
          (∑ b ∈ A₂, if a + b ∉ B then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        trans ∑ _b ∈ A₂, (1 : ℝ)
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        · refine Finset.sum_congr rfl (fun b _ => by by_cases h : a + b ∈ B <;> simp [h])
      have hout : (∑ b ∈ A₂, if a + b ∉ B then (1 : ℝ) else 0) ≤ ((sumset2 B' B \ B).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine Nat.cast_le.mpr ?_
        refine Finset.card_le_card_of_injOn (fun b => a + b) ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, Finset.mem_filter] at hb
          rw [Finset.mem_coe, Finset.mem_sdiff]
          refine ⟨?_, hb.2⟩
          simp only [sumset2, Finset.mem_image₂]
          exact ⟨a, hA₁ ha, b, hA₂ hb.1, rfl⟩
        · intro b₁ _ b₂ _ h; exact add_left_cancel h
      linarith
    calc (A₁.card : ℝ) * (A₂.card : ℝ) - (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ)
        = ∑ _a ∈ A₁, ((A₂.card : ℝ) - ((sumset2 B' B \ B).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A₁, ∑ b ∈ A₂, if a + b ∈ B then (1 : ℝ) else 0 := Finset.sum_le_sum hper
  · -- Upper bound on ⟨A₁ * B, B⟩
    rw [hrew A₁ B B]
    calc (∑ a ∈ A₁, ∑ b ∈ B, if a + b ∈ B then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ A₁, ∑ _b ∈ B, (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num))
      _ = (A₁.card : ℝ) * (B.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

theorem prove_claim_16 : claim_16 := by
  intro G _ _ B B' A₁ A₂ A₃ hB'sub hA₁sub hA₂sub hA₃sub _hBne _hB'ne _hA₁ne _hA₂ne _hA₃ne α₁ α₂ α₃ α hDiff
  by_cases hempty : A₁ = ∅ ∨ A₂ = ∅ ∨ A₃ = ∅
  · left
    have h0 : α₁ * α₂ * α₃ = 0 := by
      rcases hempty with rfl | rfl | rfl <;> simp [α₁, α₂, α₃]
    rw [show (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) =
        (2 : ℝ) ^ (-(2 : ℤ)) * (α₁ * α₂ * α₃) * (B.card : ℝ) * (B'.card : ℝ) by ring, h0]
    simp only [mul_zero, zero_mul, ge_iff_le]
    exact innerCount_conv_indFun_nonneg A₁ A₂ A₃
  push Not at hempty
  obtain ⟨hA₁ne, hA₂ne, hA₃ne⟩ := hempty
  have hB'ne : B'.Nonempty := hA₁ne.mono hA₁sub
  have hBne : B.Nonempty := hB'ne.mono hB'sub
  have hA₁pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₁ne)
  have hA₂pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₂ne)
  have hA₃pos : (0 : ℝ) < (A₃.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₃ne)
  have hB'pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB'ne)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hα₁_pos : 0 < α₁ := div_pos hA₁pos hB'pos
  have hα₂_pos : 0 < α₂ := div_pos hA₂pos hBpos
  have hα₃_pos : 0 < α₃ := div_pos hA₃pos hBpos
  have hα_pos : 0 < α :=
    mul_pos (by norm_num) (lt_min (by norm_num) (lt_min hα₁_pos (lt_min hα₂_pos hα₃_pos)))
  have hα_le : α ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
    have h1 : α ≤ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(5 : ℤ)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have h25 : (2 : ℝ) ^ (-(5 : ℤ)) = 1 / 32 := by norm_num
    have h26 : (2 : ℝ) ^ (-(6 : ℤ)) = 1 / 64 := by norm_num
    rw [h26]; linarith [h1, h25]
  have h2α_1 : 2 * α ≤ α₁ := by
    have h1 : α ≤ (2 : ℝ)⁻¹ * α₁ :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    linarith
  have h2α_2 : 2 * α ≤ α₂ := by
    have h1 : α ≤ (2 : ℝ)⁻¹ * α₂ :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))) (by norm_num)
    linarith
  have h2α_3 : 2 * α ≤ α₃ := by
    have h1 : α ≤ (2 : ℝ)⁻¹ * α₃ :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))) (by norm_num)
    linarith
  by_cases hgood : (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re ≥
      (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ)
  · exact Or.inl hgood
  push_neg at hgood
  right
  letI : Fintype (DualGroup G) := dualFintype G
  let A₂bal : G → ℂ := fun x => indFun A₂ x - (α₂ : ℂ) * indFun B x
  let A₃bal : G → ℂ := fun x => indFun A₃ x - (α₃ : ℂ) * indFun B x
  -- Expand ⟨A₁ * A₂bal, A₃bal⟩
  have hbal_eq : innerCount G (convFun G (indFun A₁) A₂bal) A₃bal =
      innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃) -
      (α₂ : ℂ) * innerCount G (convFun G (indFun A₁) (indFun B)) (indFun A₃) -
      (α₃ : ℂ) * innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun B) +
      ((α₂ * α₃ : ℝ) : ℂ) * innerCount G (convFun G (indFun A₁) (indFun B)) (indFun B) := by
    have hconv : ∀ x : G, convFun G (indFun A₁) A₂bal x =
        convFun G (indFun A₁) (indFun A₂) x - (α₂ : ℂ) * convFun G (indFun A₁) (indFun B) x := by
      intro x
      simp only [convFun, A₂bal, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun y _ => by ring)
    simp only [innerCount, hconv, A₃bal, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => by push_cast; ring)
  have hre_bal : (innerCount G (convFun G (indFun A₁) A₂bal) A₃bal).re =
      (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re -
      α₂ * (innerCount G (convFun G (indFun A₁) (indFun B)) (indFun A₃)).re -
      α₃ * (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun B)).re +
      α₂ * α₃ * (innerCount G (convFun G (indFun A₁) (indFun B)) (indFun B)).re := by
    rw [hbal_eq]
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  obtain ⟨h13, h12, hBB⟩ := innerCount_conv_indFun_bounds B B' A₁ A₂ A₃ hA₁sub hA₂sub hA₃sub
  have hA₁_eq : (A₁.card : ℝ) = α₁ * (B'.card : ℝ) := (div_mul_cancel₀ _ hB'pos.ne').symm
  have hA₂_eq : (A₂.card : ℝ) = α₂ * (B.card : ℝ) := (div_mul_cancel₀ _ hBpos.ne').symm
  have hA₃_eq : (A₃.card : ℝ) = α₃ * (B.card : ℝ) := (div_mul_cancel₀ _ hBpos.ne').symm
  have hbal_norm : (1 / 2 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) ≤
      ‖innerCount G (convFun G (indFun A₁) A₂bal) A₃bal‖ := by
    have ht1 : α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) -
        (1 / 8 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) ≤
        α₂ * (innerCount G (convFun G (indFun A₁) (indFun B)) (indFun A₃)).re := by
      have ha := mul_le_mul_of_nonneg_left h13 hα₂_pos.le
      have hb := mul_le_mul_of_nonneg_left hDiff (mul_nonneg hα₂_pos.le hA₁pos.le)
      have hc : (2 : ℝ) ^ (-(2 : ℤ)) * α ≤ (1 / 8 : ℝ) * α₃ := by
        have h22 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
        rw [h22]; linarith [h2α_3]
      have hd := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hα₂_pos.le hA₁pos.le) hBpos.le)
      have hsub1 : α₂ * ((A₁.card : ℝ) * (A₃.card : ℝ) - (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ)) =
          α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) -
          α₂ * (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ) := by rw [hA₁_eq, hA₃_eq]; ring
      have hsub2 : α₂ * (A₁.card : ℝ) * ((2 : ℝ) ^ (-(2 : ℤ)) * α * (B.card : ℝ)) =
          (2 : ℝ) ^ (-(2 : ℤ)) * α * (α₂ * (A₁.card : ℝ) * (B.card : ℝ)) := by ring
      have hsub3 : (1 / 8 : ℝ) * α₃ * (α₂ * (A₁.card : ℝ) * (B.card : ℝ)) =
          (1 / 8 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) := by rw [hA₁_eq]; ring
      rw [hsub1] at ha
      rw [hsub2] at hb
      rw [hsub3] at hd
      have hbd := le_trans hb hd
      linarith [ha, hbd]
    have ht2 : α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) -
        (1 / 8 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) ≤
        α₃ * (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun B)).re := by
      have ha := mul_le_mul_of_nonneg_left h12 hα₃_pos.le
      have hb := mul_le_mul_of_nonneg_left hDiff (mul_nonneg hα₃_pos.le hA₁pos.le)
      have hc : (2 : ℝ) ^ (-(2 : ℤ)) * α ≤ (1 / 8 : ℝ) * α₂ := by
        have h22 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
        rw [h22]; linarith [h2α_2]
      have hd := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hα₃_pos.le hA₁pos.le) hBpos.le)
      have hsub1 : α₃ * ((A₁.card : ℝ) * (A₂.card : ℝ) - (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ)) =
          α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) -
          α₃ * (A₁.card : ℝ) * ((sumset2 B' B \ B).card : ℝ) := by rw [hA₁_eq, hA₂_eq]; ring
      have hsub2 : α₃ * (A₁.card : ℝ) * ((2 : ℝ) ^ (-(2 : ℤ)) * α * (B.card : ℝ)) =
          (2 : ℝ) ^ (-(2 : ℤ)) * α * (α₃ * (A₁.card : ℝ) * (B.card : ℝ)) := by ring
      have hsub3 : (1 / 8 : ℝ) * α₂ * (α₃ * (A₁.card : ℝ) * (B.card : ℝ)) =
          (1 / 8 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) := by rw [hA₁_eq]; ring
      rw [hsub1] at ha
      rw [hsub2] at hb
      rw [hsub3] at hd
      have hbd := le_trans hb hd
      linarith [ha, hbd]
    have ht3 : α₂ * α₃ * (innerCount G (convFun G (indFun A₁) (indFun B)) (indFun B)).re ≤
        α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hBB (mul_nonneg hα₂_pos.le hα₃_pos.le)
      rw [hA₁_eq] at ha; linarith
    have h22 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
    rw [h22] at hgood
    have hneg_re : (innerCount G (convFun G (indFun A₁) A₂bal) A₃bal).re ≤
        -((1 / 2 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ)) := by
      linarith [hre_bal, ht1, ht2, ht3, hgood]
    have hre_le := Complex.abs_re_le_norm (innerCount G (convFun G (indFun A₁) A₂bal) A₃bal)
    have habs : -((innerCount G (convFun G (indFun A₁) A₂bal) A₃bal).re) ≤
        |(innerCount G (convFun G (indFun A₁) A₂bal) A₃bal).re| := neg_le_abs _
    linarith
  -- Parseval + Cauchy-Schwarz
  have hcs : ((1 / 2 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) * (Fintype.card G : ℝ)) ^ 2 ≤
      (∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖ ^ 2) *
      (∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖ ^ 2) := by
    have hpar := parseval_inner G (convFun G (indFun A₁) A₂bal) A₃bal
    have hnorm_par : (Fintype.card G : ℝ) * ‖innerCount G (convFun G (indFun A₁) A₂bal) A₃bal‖ ≤
        ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ *
          ‖fourierTransform G A₂bal γ‖ * ‖fourierTransform G A₃bal γ‖ := by
      have h1 : (Fintype.card G : ℝ) * ‖innerCount G (convFun G (indFun A₁) A₂bal) A₃bal‖ =
          ‖(Fintype.card G : ℂ) * innerCount G (convFun G (indFun A₁) A₂bal) A₃bal‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [h1]
      change ‖(Fintype.card G : ℂ) * ∑ x : G, convFun G (indFun A₁) A₂bal x * star (A₃bal x)‖ ≤ _
      rw [← hpar]
      calc ‖∑ γ : DualGroup G, fourierTransform G (convFun G (indFun A₁) A₂bal) γ *
              star (fourierTransform G A₃bal γ)‖
          ≤ ∑ γ : DualGroup G, ‖fourierTransform G (convFun G (indFun A₁) A₂bal) γ *
              star (fourierTransform G A₃bal γ)‖ := norm_sum_le _ _
        _ = ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ *
              ‖fourierTransform G A₂bal γ‖ * ‖fourierTransform G A₃bal γ‖ := by
            refine Finset.sum_congr rfl (fun γ _ => by
              rw [fourier_conv, norm_mul, norm_mul, norm_star])
    have hlb : (1 / 2 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) * (Fintype.card G : ℝ) ≤
        ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ *
          ‖fourierTransform G A₂bal γ‖ * ‖fourierTransform G A₃bal γ‖ := by
      have h1 := mul_le_mul_of_nonneg_left hbal_norm hNpos.le
      linarith
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DualGroup G))
      (fun γ => Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖)
      (fun γ => Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖)
    have hL : (∑ γ : DualGroup G,
        (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖) *
        (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖)) =
        ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ *
          ‖fourierTransform G A₂bal γ‖ * ‖fourierTransform G A₃bal γ‖ := by
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      have hsq : Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ *
          Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ = ‖fourierTransform G (indFun A₁) γ‖ :=
        Real.mul_self_sqrt (norm_nonneg _)
      calc (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖) *
            (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖)
          = (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * Real.sqrt ‖fourierTransform G (indFun A₁) γ‖) *
            ‖fourierTransform G A₂bal γ‖ * ‖fourierTransform G A₃bal γ‖ := by ring
        _ = ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖ *
            ‖fourierTransform G A₃bal γ‖ := by rw [hsq]
    have hR2 : (∑ γ : DualGroup G,
        (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖) ^ 2) =
        ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun γ _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)])
    have hR3 : (∑ γ : DualGroup G,
        (Real.sqrt ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖) ^ 2) =
        ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun γ _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)])
    rw [hL, hR2, hR3] at hcs_raw
    have hlhs_nn : 0 ≤ (1 / 2 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) * (Fintype.card G : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        hα₁_pos.le) hα₂_pos.le) hα₃_pos.le) hBpos.le) hB'pos.le) hNpos.le
    exact le_trans (pow_le_pow_left₀ hlhs_nn hlb 2) hcs_raw
  have hprod_eq : ((1 / 2 : ℝ) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B'.card : ℝ) * (Fintype.card G : ℝ)) ^ 2 =
      ((1 / 2 : ℝ) * α₂ * (A₁.card : ℝ) * (A₂.card : ℝ) * (Fintype.card G : ℝ)) *
      ((1 / 2 : ℝ) * α₃ * (A₁.card : ℝ) * (A₃.card : ℝ) * (Fintype.card G : ℝ)) := by
    rw [hA₁_eq, hA₂_eq, hA₃_eq]; ring
  rw [hprod_eq] at hcs
  by_cases h2big : (1 / 2 : ℝ) * α₂ * (A₁.card : ℝ) * (A₂.card : ℝ) * (Fintype.card G : ℝ) ≤
      ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖ ^ 2
  · obtain ⟨Λ, hΛc, hΛinc⟩ := density_increment_from_L3 B B' A₁ A₂ α hB'sub hA₁sub hA₂sub
      hA₁ne hA₂ne hα_pos hα_le h2α_1 h2α_2 h2big
    refine ⟨Λ, hΛc, fun B'' hsym hctrl hDB hDB' => ?_⟩
    obtain ⟨x, hx⟩ := hΛinc B'' hsym hctrl hDB hDB'
    exact ⟨x, Or.inl hx⟩
  · push_neg at h2big
    have h3big : (1 / 2 : ℝ) * α₃ * (A₁.card : ℝ) * (A₃.card : ℝ) * (Fintype.card G : ℝ) ≤
        ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₃bal γ‖ ^ 2 := by
      by_contra hlt
      push_neg at hlt
      have hnn2 : 0 ≤ ∑ γ : DualGroup G, ‖fourierTransform G (indFun A₁) γ‖ * ‖fourierTransform G A₂bal γ‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hprod_lt := mul_lt_mul'' h2big hlt hnn2
        (Finset.sum_nonneg (fun _ _ => by positivity))
      linarith
    obtain ⟨Λ, hΛc, hΛinc⟩ := density_increment_from_L3 B B' A₁ A₃ α hB'sub hA₁sub hA₃sub
      hA₁ne hA₃ne hα_pos hα_le h2α_1 h2α_3 h3big
    refine ⟨Λ, hΛc, fun B'' hsym hctrl hDB hDB' => ?_⟩
    obtain ⟨x, hx⟩ := hΛinc B'' hsym hctrl hDB hDB'
    exact ⟨x, Or.inr hx⟩


-- ============================================================
-- Proof of claim_17 (Theorem 6.1: Bohr spaces in A_N)
-- ============================================================

private lemma evalChar_neg_left {G : Type*} [AddCommGroup G] (γ : DualGroup G) (x : G) :
    evalChar (-γ) x = star (evalChar γ x) := by
  have hmul : evalChar (-γ) x * evalChar γ x = 1 := by
    rw [← evalChar_add_left, neg_add_cancel, evalChar_zero_left]
  have hstar : star (evalChar γ x) * evalChar γ x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, evalChar_norm]
    norm_num
  have hne : evalChar γ x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

private lemma bohrSpace_closure {G : Type*} [AddCommGroup G] (S : Set (DualGroup G)) :
    bohrSpace (AddSubgroup.closure S : Set (DualGroup G)) = bohrSpace S := by
  ext x
  simp only [bohrSpace, Set.mem_setOf_eq, SetLike.mem_coe]
  constructor
  · intro hx γ hγ; exact hx γ (AddSubgroup.subset_closure hγ)
  · intro hx γ hγ
    refine AddSubgroup.closure_induction (fun g hg => hx g hg) (evalChar_zero_left x)
      (fun a b _ _ ha hb => by rw [evalChar_add_left, ha, hb, mul_one])
      (fun a _ ha => by rw [evalChar_neg_left, ha, star_one]) hγ

private lemma dual_bipolar_freqSet {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Set (DualGroup G)) :
    freqSet (bohrSpace S) = (AddSubgroup.closure S : Set (DualGroup G)) := by
  letI : Fintype (DualGroup G) := dualFintype G
  let K : AddSubgroup (DualGroup G) := AddSubgroup.closure S
  let H : Finset G := Finset.univ.filter (fun x => x ∈ bohrSpace S)
  let Kf : Finset (DualGroup G) := Finset.univ.filter (fun γ => γ ∈ K)
  let K'f : Finset (DualGroup G) := Finset.univ.filter (fun γ => γ ∈ freqSet (bohrSpace S))
  have h0H : (0 : G) ∈ H := by
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, bohrSpace, Set.mem_setOf_eq]
    intro γ _; exact evalChar_zero_right γ
  have hH_add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x hx y hy
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, bohrSpace, Set.mem_setOf_eq] at hx hy ⊢
    intro γ hγ; rw [evalChar_add_right, hx γ hγ, hy γ hγ, mul_one]
  have hH_neg : ∀ x ∈ H, -x ∈ H := by
    intro x hx
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, bohrSpace, Set.mem_setOf_eq] at hx ⊢
    intro γ hγ; rw [evalChar_neg_right, hx γ hγ, star_one]
  have hKf_sub : Kf ⊆ K'f := by
    intro γ hγ
    simp only [Kf, K'f, Finset.mem_filter, Finset.mem_univ, true_and, freqSet, Set.mem_setOf_eq] at hγ ⊢
    intro x hx
    rw [← bohrSpace_closure S] at hx
    exact hx γ hγ
  have hsum1 : (H.card : ℂ) * (Kf.card : ℂ) = (Fintype.card G : ℂ) := by
    have hL : (∑ x : G, ∑ γ ∈ Kf, evalChar γ x) = (H.card : ℂ) * (Kf.card : ℂ) := by
      have hinner : ∀ x : G, (∑ γ ∈ Kf, evalChar γ x) = if x ∈ H then (Kf.card : ℂ) else 0 := by
        intro x
        by_cases hx : x ∈ H
        · rw [if_pos hx]
          have hx' : x ∈ bohrSpace (K : Set (DualGroup G)) := by
            rw [bohrSpace_closure S]
            exact (Finset.mem_filter.mp hx).2
          have h1 : ∀ γ ∈ Kf, evalChar γ x = 1 := fun γ hγ => hx' γ (Finset.mem_filter.mp hγ).2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [if_neg hx]
          have hnot : x ∉ bohrSpace (K : Set (DualGroup G)) := by
            rw [bohrSpace_closure S]
            intro hmem; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩)
          simp only [bohrSpace, Set.mem_setOf_eq, SetLike.mem_coe, not_forall] at hnot
          obtain ⟨γ₀, hγ₀K, hγ₀ne⟩ := hnot
          have hshift : (∑ γ ∈ Kf, evalChar γ x) = evalChar γ₀ x * ∑ γ ∈ Kf, evalChar γ x := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun γ _ => γ - γ₀) ?_ ?_ ?_ ?_
            · intro γ hγ
              simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
              exact K.sub_mem hγ hγ₀K
            · intro a _ b _ h; exact sub_left_injective h
            · intro γ hγ
              refine ⟨γ + γ₀, ?_, add_sub_cancel_right γ γ₀⟩
              simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
              exact K.add_mem hγ hγ₀K
            · intro γ _
              rw [← evalChar_add_left, add_sub_cancel]
          have hfac : (evalChar γ₀ x - 1) * (∑ γ ∈ Kf, evalChar γ x) = 0 := by
            linear_combination -hshift
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hγ₀ne)
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    have hR : (∑ x : G, ∑ γ ∈ Kf, evalChar γ x) = (Fintype.card G : ℂ) := by
      rw [Finset.sum_comm]
      have h0Kf : (0 : DualGroup G) ∈ Kf :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, K.zero_mem⟩
      simp_rw [sum_evalChar_group]
      rw [Finset.sum_ite_eq' Kf (0 : DualGroup G) (fun _ => (Fintype.card G : ℂ)), if_pos h0Kf]
    exact hL.symm.trans hR
  have hsum2 : (K'f.card : ℂ) * (H.card : ℂ) = (Fintype.card G : ℂ) := by
    have hL : (∑ γ : DualGroup G, ∑ x ∈ H, evalChar γ x) = (K'f.card : ℂ) * (H.card : ℂ) := by
      have hinner : ∀ γ : DualGroup G, (∑ x ∈ H, evalChar γ x) = if γ ∈ K'f then (H.card : ℂ) else 0 := by
        intro γ
        by_cases hγ : γ ∈ K'f
        · rw [if_pos hγ]
          have h1 : ∀ x ∈ H, evalChar γ x = 1 := fun x hx =>
            (Finset.mem_filter.mp hγ).2 x (Finset.mem_filter.mp hx).2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [if_neg hγ]
          have hnot : γ ∉ freqSet (bohrSpace S) := fun hmem =>
            hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hmem⟩)
          simp only [freqSet, Set.mem_setOf_eq, not_forall] at hnot
          obtain ⟨x₀, hx₀S, hx₀ne⟩ := hnot
          have hx₀H : x₀ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀S⟩
          have hshift : (∑ x ∈ H, evalChar γ x) = evalChar γ x₀ * ∑ x ∈ H, evalChar γ x := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun x _ => x - x₀) ?_ ?_ ?_ ?_
            · intro x hx
              have : x - x₀ = x + (-x₀) := sub_eq_add_neg x x₀
              rw [this]; exact hH_add x hx (-x₀) (hH_neg x₀ hx₀H)
            · intro a _ b _ h; exact sub_left_injective h
            · intro x hx
              exact ⟨x + x₀, hH_add x hx x₀ hx₀H, add_sub_cancel_right x x₀⟩
            · intro x _
              rw [← evalChar_add_right, add_sub_cancel]
          have hfac : (evalChar γ x₀ - 1) * (∑ x ∈ H, evalChar γ x) = 0 := by
            linear_combination -hshift
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx₀ne)
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    have hR : (∑ γ : DualGroup G, ∑ x ∈ H, evalChar γ x) = (Fintype.card G : ℂ) := by
      rw [Finset.sum_comm]
      have hdual : ∀ x ∈ H, (∑ γ : DualGroup G, evalChar γ x) = if x = 0 then (Fintype.card G : ℂ) else 0 :=
        fun x _ => sum_evalChar_dual G x
      rw [Finset.sum_congr rfl hdual,
        Finset.sum_ite_eq' H (0 : G) (fun _ => (Fintype.card G : ℂ)), if_pos h0H]
    exact hL.symm.trans hR
  have hcard_eq : Kf.card = K'f.card := by
    have hC : ((H.card * Kf.card : ℕ) : ℂ) = ((H.card * K'f.card : ℕ) : ℂ) := by
      push_cast; rw [hsum1, mul_comm (H.card : ℂ), hsum2]
    have hN : H.card * Kf.card = H.card * K'f.card := Nat.cast_injective hC
    exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr ⟨0, h0H⟩) hN
  have hfin_eq : Kf = K'f := Finset.eq_of_subset_of_card_le hKf_sub (le_of_eq hcard_eq.symm)
  ext γ
  have hmem : γ ∈ Kf ↔ γ ∈ K'f := by rw [hfin_eq]
  simp only [Kf, K'f, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.symm

private lemma bohrRank_union_finset_le {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    [Fintype A] (Γ : Set (DualGroup A)) (Λ : Finset (DualGroup A)) :
    bohrRank F A (bohrSpace (Γ ∪ (Λ : Set (DualGroup A)))) ≤
      bohrRank F A (bohrSpace Γ) + Λ.card := by
  letI : Module F (DualGroup A) := dualModule F A
  letI : Fintype (DualGroup A) := dualFintype A
  let W₁ : Submodule F (DualGroup A) := Submodule.span F (freqSet (bohrSpace Γ))
  let W₂ : Submodule F (DualGroup A) := Submodule.span F (Λ : Set (DualGroup A))
  haveI : Module.Finite F W₁ := Module.Finite.of_finite
  haveI : Module.Finite F W₂ := Module.Finite.of_finite
  haveI : Module.Finite F (DualGroup A) := Module.Finite.of_finite
  have hsub : Submodule.span F (freqSet (bohrSpace (Γ ∪ (Λ : Set (DualGroup A))))) ≤ W₁ ⊔ W₂ := by
    rw [dual_bipolar_freqSet, Submodule.span_le]
    intro γ hγ
    have hgen : Γ ∪ (Λ : Set (DualGroup A)) ⊆ ((W₁ ⊔ W₂ : Submodule F (DualGroup A)) : Set (DualGroup A)) := by
      rintro g (hg | hg)
      · refine Submodule.mem_sup_left (Submodule.subset_span ?_)
        intro x hx; exact hx g hg
      · exact Submodule.mem_sup_right (Submodule.subset_span hg)
    have hcl : AddSubgroup.closure (Γ ∪ (Λ : Set (DualGroup A))) ≤ (W₁ ⊔ W₂).toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      exact hgen
    exact hcl hγ
  have h1 : Module.finrank F (Submodule.span F (freqSet (bohrSpace (Γ ∪ (Λ : Set (DualGroup A)))))) ≤
      Module.finrank F (W₁ ⊔ W₂ : Submodule F (DualGroup A)) := Submodule.finrank_mono hsub
  have h2 : Module.finrank F (W₁ ⊔ W₂ : Submodule F (DualGroup A)) ≤
      Module.finrank F W₁ + Module.finrank F W₂ := by
    have heq := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    omega
  have h3 : Module.finrank F W₂ ≤ Λ.card := by
    have h := finrank_span_le_card (R := F) (s := (Λ : Set (DualGroup A)))
    have hcard : (Λ : Set (DualGroup A)).toFinset = Λ := by ext x; simp
    rw [hcard] at h
    exact h
  unfold bohrRank
  change Module.finrank F (Submodule.span F (freqSet (bohrSpace (Γ ∪ (Λ : Set (DualGroup A)))))) ≤
    Module.finrank F W₁ + Λ.card
  omega

theorem prove_claim_17 : claim_17 := by
  refine ⟨(2 : ℝ) ^ (-(2 : ℤ)), (2 : ℝ) ^ 28, (2 : ℝ) ^ (-(18 : ℤ)),
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro q n _ _ _ F _ _ _ p _ _ A _ Γ A₁ A₂ A₃ B hA₁ hA₂ hA₃ _hA₁ne _hA₂ne _hA₃ne α₁ α₂ α₃ α
  by_cases hempty : A₁ = ∅ ∨ A₂ = ∅ ∨ A₃ = ∅
  · left
    have h0 : α₁ * α₂ * α₃ = 0 := by
      rcases hempty with rfl | rfl | rfl <;> simp [α₁, α₂, α₃]
    rw [show (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) ^ 2 =
        (2 : ℝ) ^ (-(2 : ℤ)) * (α₁ * α₂ * α₃) * (B.card : ℝ) ^ 2 by ring, h0]
    simp only [mul_zero, zero_mul, ge_iff_le]
    exact innerCount_conv_indFun_nonneg A₁ A₂ A₃
  push Not at hempty
  obtain ⟨hA₁ne, hA₂ne, hA₃ne⟩ := hempty
  have hBne : B.Nonempty := hA₁ne.mono hA₁
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hα₁_pos : 0 < α₁ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₁ne)) hBpos
  have hα₂_pos : 0 < α₂ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₂ne)) hBpos
  have hα₃_pos : 0 < α₃ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₃ne)) hBpos
  have hα_pos : 0 < α := lt_min hα₁_pos (lt_min hα₂_pos hα₃_pos)
  have hα_le1 : α ≤ 1 := le_trans (min_le_left _ _)
    ((div_le_one hBpos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA₁)))
  have hB_add : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B := by
    intro x hx y hy
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, bohrSpace, Set.mem_setOf_eq] at hx hy ⊢
    intro γ hγ; rw [evalChar_add_right, hx γ hγ, hy γ hγ, mul_one]
  have hBB_empty : sumset2 B B \ B = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro z hz
    simp only [sumset2, Finset.mem_image₂] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact hB_add x hx y hy
  let α16 : ℝ := (2 : ℝ)⁻¹ * min ((2 : ℝ) ^ (-(5 : ℤ))) (min α₁ (min α₂ α₃))
  have hα16_pos : 0 < α16 := mul_pos (by norm_num) (lt_min (by norm_num) hα_pos)
  have h16 := prove_claim_16 A B B A₁ A₂ A₃ (Finset.Subset.refl B) hA₁ hA₂ hA₃ hBne hBne hA₁ne hA₂ne hA₃ne (by
    rw [hBB_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hα16_pos.le) hBpos.le)
  rcases h16 with hgood | ⟨Λ, hΛcard, hΛinc⟩
  · left
    have heq : (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (B.card : ℝ) =
        (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) ^ 2 := by ring
    dsimp only [α₁, α₂, α₃] at heq ⊢
    linarith [hgood, heq]
  · right
    let Γ' : Set (DualGroup A) := Γ ∪ (Λ : Set (DualGroup A))
    let B' : Finset A := Finset.univ.filter (fun x => x ∈ bohrSpace Γ')
    have hB'sub_set : bohrSpace Γ' ⊆ bohrSpace Γ := fun x hx γ hγ => hx γ (Set.mem_union_left _ hγ)
    have hB'sub : B' ⊆ B := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hB'sub_set (Finset.mem_filter.mp hx).2⟩
    have hB'sym : IsSymmetric B' := by
      intro x hx
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, bohrSpace, Set.mem_setOf_eq] at hx ⊢
      intro γ hγ; rw [evalChar_neg_right, hx γ hγ, star_one]
    have hB'ctrl : HasControl B' Λ ((4 * (Λ.card : ℝ))⁻¹) := by
      intro x hx γ hγ
      have h1 : evalChar γ x = 1 :=
        (Finset.mem_filter.mp hx).2 γ (Set.mem_union_right _ hγ)
      rw [h1, sub_self, norm_zero]
      exact inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h2B'B : sumset2 (sumset2 B' B') B \ B = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      simp only [sumset2, Finset.mem_image₂] at hz
      obtain ⟨w, ⟨u, hu, v, hv, rfl⟩, b, hb, rfl⟩ := hz
      exact hB_add (u + v) (hB_add u (hB'sub hu) v (hB'sub hv)) b hb
    have hB'B : sumset2 B' B \ B = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      simp only [sumset2, Finset.mem_image₂] at hz
      obtain ⟨u, hu, b, hb, rfl⟩ := hz
      exact hB_add u (hB'sub hu) b hb
    have hinc := hΛinc B' hB'sym hB'ctrl
      (by rw [h2B'B, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) hα16_pos.le) hBpos.le)
      (by rw [hB'B, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hBpos.le)
    refine ⟨Γ', hB'sub_set, ?_, hinc⟩
    have hrank : (bohrRank F A (bohrSpace Γ') : ℝ) ≤
        (bohrRank F A (bohrSpace Γ) : ℝ) + (Λ.card : ℝ) := by
      exact_mod_cast bohrRank_union_finset_le Γ Λ
    have hΛ_bd : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 28 * calL α * α⁻¹ := by
      have hcalLα_ge2 : 2 ≤ calL α := by
        unfold calL
        have h1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
        have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
        linarith
      have hcalLα_pos : 0 < calL α := by linarith
      refine le_trans hΛcard ?_
      change (2 : ℝ) ^ 19 * calL α16 * α16⁻¹ ≤ (2 : ℝ) ^ 28 * calL α * α⁻¹
      by_cases hα_small : α ≤ (2 : ℝ) ^ (-(5 : ℤ))
      · have hα16_eq : α16 = α / 2 := by
          dsimp only [α16]
          rw [min_eq_right hα_small]; ring
        rw [hα16_eq]
        have hc1 : calL (α / 2) ≤ 2 * calL α := calL_half_le hα_pos hα_le1
        have hc2 : (α / 2)⁻¹ = 2 * α⁻¹ := by field_simp [hα_pos.ne']
        rw [hc2]
        have h1 := mul_le_mul_of_nonneg_right hc1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr hα_pos.le))
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 19)
        have hnn : 0 ≤ calL α * α⁻¹ := mul_nonneg hcalLα_pos.le (inv_nonneg.mpr hα_pos.le)
        linarith
      · push Not at hα_small
        have hα16_eq : α16 = (2 : ℝ) ^ (-(6 : ℤ)) := by
          dsimp only [α16]
          rw [min_eq_left hα_small.le]
          norm_num
        rw [hα16_eq]
        have hcal64 : calL ((2 : ℝ) ^ (-(6 : ℤ))) ≤ 4 * calL α := by
          have hlog64 : Real.log (1 / (2 : ℝ) ^ (-(6 : ℤ))) ≤ 6 := by
            have h1 : 1 / (2 : ℝ) ^ (-(6 : ℤ)) = 64 := by norm_num
            rw [h1, Real.log_le_iff_le_exp (by norm_num)]
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he6 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
            have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he2 6
            have hexp : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
            linarith
          have hceil : (⌈Real.log (1 / (2 : ℝ) ^ (-(6 : ℤ)))⌉ : ℤ) ≤ 6 := Int.ceil_le.mpr (by exact_mod_cast hlog64)
          have hceilR : (⌈Real.log (1 / (2 : ℝ) ^ (-(6 : ℤ)))⌉ : ℝ) ≤ 6 := by exact_mod_cast hceil
          unfold calL at hcalLα_ge2 ⊢; linarith
        have hinv : ((2 : ℝ) ^ (-(6 : ℤ)))⁻¹ ≤ 64 * α⁻¹ := by
          have h1 : ((2 : ℝ) ^ (-(6 : ℤ)))⁻¹ = 64 := by norm_num
          have h2 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le1
          linarith
        have hcal64_nn : 0 ≤ calL ((2 : ℝ) ^ (-(6 : ℤ))) := by
          unfold calL
          have h1 : 0 ≤ Real.log (1 / (2 : ℝ) ^ (-(6 : ℤ))) :=
            Real.log_nonneg (by norm_num)
          have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / (2 : ℝ) ^ (-(6 : ℤ)))⌉ : ℝ) := by
            exact_mod_cast Int.ceil_nonneg h1
          linarith
        have hprod := mul_le_mul hcal64 hinv (by norm_num) (mul_nonneg (by norm_num) hcalLα_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 19)
        have hnn : 0 ≤ calL α * α⁻¹ := mul_nonneg hcalLα_pos.le (inv_nonneg.mpr hα_pos.le)
        linarith
    linarith


-- ============================================================
-- Proof of claim_18 (Theorem 7.1: density increment on Bohr sets)
-- ============================================================

private lemma bohrSetZModFin_symmetric {N : ℕ} [NeZero N]
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ) :
    IsSymmetric (bohrSetZModFin Γ ρ) := by
  intro n hn
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
  intro γ hγ
  have heq : ‖evalChar γ (-n) - 1‖ = ‖evalChar γ n - 1‖ := by
    rw [evalChar_neg_right]
    have h1 : star (evalChar γ n) - 1 = star (evalChar γ n - 1) := by simp
    rw [h1, norm_star]
  rw [heq]
  exact hn γ hγ

private lemma bohr_sumset_subset {N : ℕ} [NeZero N]
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ)
    (s t : ℝ) :
    sumset2 (bohrSetZModFin Γ (fun γ => s * ρ γ)) (bohrSetZModFin Γ (fun γ => t * ρ γ)) ⊆
      bohrSetZModFin Γ (fun γ => (s + t) * ρ γ) := by
  intro z hz
  simp only [sumset2, Finset.mem_image₂] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  intro γ hγ
  have h1 : evalChar γ (x + y) - 1 = evalChar γ x * (evalChar γ y - 1) + (evalChar γ x - 1) := by
    rw [evalChar_add_right]; ring
  have htri : ‖evalChar γ (x + y) - 1‖ ≤ ‖evalChar γ x - 1‖ + ‖evalChar γ y - 1‖ := by
    rw [h1]
    calc ‖evalChar γ x * (evalChar γ y - 1) + (evalChar γ x - 1)‖
        ≤ ‖evalChar γ x * (evalChar γ y - 1)‖ + ‖evalChar γ x - 1‖ := norm_add_le _ _
      _ = ‖evalChar γ y - 1‖ + ‖evalChar γ x - 1‖ := by rw [norm_mul, evalChar_norm, one_mul]
      _ = ‖evalChar γ x - 1‖ + ‖evalChar γ y - 1‖ := add_comm _ _
  have hxγ := hx γ hγ
  have hyγ := hy γ hγ
  linarith

private lemma bohr_doubling_iter {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ) (k : ℕ) :
    (bohrSetZModFin Γ ρ).card ≤
      32 ^ (k * Γ.card) * (bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) ^ k * ρ γ)).card := by
  induction k generalizing ρ with
  | zero => simp
  | succ m ih =>
    have h1 := bohr_doubling_32 Γ ρ hρ
    have hρ2 : ∀ γ ∈ Γ, 0 < (1 / 2 : ℝ) * ρ γ := fun γ hγ => mul_pos (by norm_num) (hρ γ hγ)
    have h2 := ih (fun γ => (1 / 2 : ℝ) * ρ γ) hρ2
    have hfn : (fun γ => (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) * ρ γ)) =
        (fun γ => (1 / 2 : ℝ) ^ (m + 1) * ρ γ) := by
      funext γ; rw [pow_succ]; ring
    rw [hfn] at h2
    calc (bohrSetZModFin Γ ρ).card
        ≤ 32 ^ Γ.card * (bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) * ρ γ)).card := h1
      _ ≤ 32 ^ Γ.card * (32 ^ (m * Γ.card) * (bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) ^ (m + 1) * ρ γ)).card) :=
          Nat.mul_le_mul_left _ h2
      _ = 32 ^ ((m + 1) * Γ.card) * (bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) ^ (m + 1) * ρ γ)).card := by
          rw [← mul_assoc, ← pow_add, Nat.succ_mul, add_comm]

private lemma bohr_scale_lower {N : ℕ} [NeZero N] (Γ : Finset (DualGroup (ZMod N)))
    (ρ : DualGroup (ZMod N) → ℝ) (hρ : ∀ γ ∈ Γ, 0 < ρ γ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ((bohrSetZModFin Γ ρ).card : ℝ) ≤
      ((1024 : ℝ) / lam ^ 5) ^ Γ.card * ((bohrSetZModFin Γ (fun γ => lam * ρ γ)).card : ℝ) := by
  let m : ℕ := Nat.ceil (1 / lam)
  let k : ℕ := Nat.clog 2 m
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
    have h2 : (1 : ℝ) ≤ (m : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hpow_ge : (1 / lam) ≤ (2 : ℝ) ^ k := by
    have h1 : m ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) m
    have h1R : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
    exact le_trans (Nat.le_ceil _) h1R
  have hhalf_le : (1 / 2 : ℝ) ^ k ≤ lam := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have h1 : 1 ≤ lam * (2 : ℝ) ^ k := by
      have := mul_le_mul_of_nonneg_left hpow_ge hlam0.le
      rwa [mul_one_div_cancel hlam0.ne'] at this
    rw [one_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' h2k).mpr (by linarith)
  have h2k_le : (2 : ℝ) ^ k ≤ 4 / lam := by
    have h4 : 4 / lam = 4 * (1 / lam) := by ring
    rw [h4]
    cases hk : k with
    | zero =>
      rw [pow_zero]
      have : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
      linarith
    | succ j =>
      have hjlt : 2 ^ j < m := by
        have hlt : j < Nat.clog 2 m := by omega
        exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
      have hjltR : (2 : ℝ) ^ j < (m : ℝ) := by exact_mod_cast hjlt
      have hm_lt : (m : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (one_div_pos.mpr hlam0).le
      have h1 : (1 : ℝ) ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
      rw [pow_succ]
      linarith
  have h32_le : ((32 : ℝ) ^ k) ≤ (1024 : ℝ) / lam ^ 5 := by
    have h32eq : (32 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 5 := by
      have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [this, ← pow_mul, mul_comm, pow_mul]
    rw [h32eq]
    have h5 := pow_le_pow_left₀ (pow_nonneg (by norm_num) k) h2k_le 5
    refine le_trans h5 (le_of_eq ?_)
    rw [div_pow]; norm_num
  have hiter := bohr_doubling_iter Γ ρ hρ k
  have hmono := bohr_card_mono Γ ρ (fun γ hγ => (hρ γ hγ).le) hhalf_le
  have hnat : (bohrSetZModFin Γ ρ).card ≤ 32 ^ (k * Γ.card) * (bohrSetZModFin Γ (fun γ => lam * ρ γ)).card :=
    le_trans hiter (Nat.mul_le_mul_left _ hmono)
  have hR : ((bohrSetZModFin Γ ρ).card : ℝ) ≤
      ((32 : ℝ) ^ k) ^ Γ.card * ((bohrSetZModFin Γ (fun γ => lam * ρ γ)).card : ℝ) := by
    have hcast : ((32 ^ (k * Γ.card) : ℕ) : ℝ) = ((32 : ℝ) ^ k) ^ Γ.card := by
      push_cast; rw [pow_mul]
    rw [← hcast]
    exact_mod_cast hnat
  exact le_trans hR (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (by norm_num) k) h32_le Γ.card) (Nat.cast_nonneg _))

private lemma bohr_add_chars_lower {N : ℕ} [NeZero N]
    (Γ Λ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ)
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ) {r : ℝ} (hr : 0 < r) :
    let M : ℕ := Nat.ceil (4 / r) + 1
    (bohrSetZModFin Γ ρ).card ≤
      32 ^ Γ.card * (M ^ 2) ^ Λ.card *
        (bohrSetZModFin Γ ρ ∩ bohrSetZModFin Λ (fun _ => r)).card := by
  intro M
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_gt : 4 / r < (M : ℝ) := by
    have h1 : 4 / r ≤ (Nat.ceil (4 / r) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / r) : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self (Nat.ceil (4 / r))
    linarith
  let Bhalf := bohrSetZModFin Γ (fun γ => (1 / 2 : ℝ) * ρ γ)
  let Btgt := bohrSetZModFin Γ ρ ∩ bohrSetZModFin Λ (fun _ => r)
  let Box := ∀ _γ : Λ, Fin M × Fin M
  have hBox_card : Fintype.card Box = (M ^ 2) ^ Λ.card := by
    simp [Box, Fintype.card_pi, Fintype.card_prod, sq]
  let φ : ZMod N → Box := fun n γ =>
    let z := evalChar γ.val n
    let i := min (M - 1) ⌊(M : ℝ) * (z.re + 1) / 2⌋₊
    let j := min (M - 1) ⌊(M : ℝ) * (z.im + 1) / 2⌋₊
    (⟨i, by omega⟩, ⟨j, by omega⟩)
  have hbin : ∀ (a b : ℝ), -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
      min (M - 1) ⌊(M : ℝ) * (a + 1) / 2⌋₊ = min (M - 1) ⌊(M : ℝ) * (b + 1) / 2⌋₊ →
      |a - b| ≤ 2 / (M : ℝ) := by
    intro a b ha1 ha2 hb1 hb2 heq
    let u := (M : ℝ) * (a + 1) / 2
    let v := (M : ℝ) * (b + 1) / 2
    have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hM_posR.le (by linarith)) (by norm_num)
    have huM : u ≤ (M : ℝ) := by
      dsimp only [u]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
    have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hM_posR.le (by linarith)) (by norm_num)
    have hvM : v ≤ (M : ℝ) := by
      dsimp only [v]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
    have hclamp : ∀ x : ℝ, 0 ≤ x → x ≤ (M : ℝ) →
        ((min (M - 1) ⌊x⌋₊ : ℕ) : ℝ) ≤ x ∧ x ≤ ((min (M - 1) ⌊x⌋₊ : ℕ) : ℝ) + 1 := by
      intro x hx0 hxM
      have hfx : ⌊x⌋₊ ≤ M := Nat.floor_le_of_le hxM
      by_cases hx_eq : ⌊x⌋₊ = M
      · have hxval : x = (M : ℝ) := le_antisymm hxM (by
          have := (Nat.le_floor_iff hx0).mp (show M ≤ ⌊x⌋₊ by omega)
          exact_mod_cast this)
        have hmin : min (M - 1) ⌊x⌋₊ = M - 1 := by omega
        rw [hmin, hxval]
        have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        rw [hsub]; constructor <;> linarith
      · have hlt : ⌊x⌋₊ ≤ M - 1 := by omega
        rw [Nat.min_eq_right hlt]
        exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
    have hcu := hclamp u hu0 huM
    have hcv := hclamp v hv0 hvM
    have heqR : ((min (M - 1) ⌊u⌋₊ : ℕ) : ℝ) = ((min (M - 1) ⌊v⌋₊ : ℕ) : ℝ) := by exact_mod_cast heq
    have huv : |u - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hsub : u - v = (M : ℝ) * (a - b) / 2 := by dsimp only [u, v]; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos hM_posR, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at huv
    rw [le_div_iff₀ hM_posR]
    linarith
  have hfiber : ∀ b : Box, (Bhalf.filter (fun n => φ n = b)).card ≤ Btgt.card := by
    intro b
    by_cases hne : (Bhalf.filter (fun n => φ n = b)).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      have hn₀_mem : n₀ ∈ Bhalf := (Finset.mem_filter.mp hn₀).1
      have hn₀_phi : φ n₀ = b := (Finset.mem_filter.mp hn₀).2
      have hinc : (Bhalf.filter (fun n => φ n = b)).image (· - n₀) ⊆ Btgt := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        have hn_mem : n ∈ Bhalf := (Finset.mem_filter.mp hn).1
        have hn_phi : φ n = b := (Finset.mem_filter.mp hn).2
        have hnorm_sub : ∀ γ : DualGroup (ZMod N), ‖evalChar γ (n - n₀) - 1‖ = ‖evalChar γ n - evalChar γ n₀‖ := by
          intro γ
          have hfac : evalChar γ n - evalChar γ n₀ = (evalChar γ (n - n₀) - 1) * evalChar γ n₀ := by
            rw [sub_mul, one_mul, evalChar_sub_right, mul_assoc, Complex.star_def,
              Complex.conj_mul', evalChar_norm]; simp
          rw [hfac, norm_mul, evalChar_norm, mul_one]
        rw [Finset.mem_inter]
        constructor
        · simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
          intro γ hγ
          rw [hnorm_sub γ]
          have h1 : ‖evalChar γ n - 1‖ < (1 / 2 : ℝ) * ρ γ := (Finset.mem_filter.mp hn_mem).2 γ hγ
          have h0 : ‖evalChar γ n₀ - 1‖ < (1 / 2 : ℝ) * ρ γ := (Finset.mem_filter.mp hn₀_mem).2 γ hγ
          have htri : ‖evalChar γ n - evalChar γ n₀‖ ≤ ‖evalChar γ n - 1‖ + ‖evalChar γ n₀ - 1‖ := by
            have heq : evalChar γ n - evalChar γ n₀ = (evalChar γ n - 1) - (evalChar γ n₀ - 1) := by ring
            rw [heq]; exact norm_sub_le _ _
          linarith
        · simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
          intro γ hγ
          rw [hnorm_sub γ]
          have heq_box : φ n ⟨γ, hγ⟩ = φ n₀ ⟨γ, hγ⟩ := by rw [hn_phi, hn₀_phi]
          have hi_eq := congrArg (fun p => p.1.val) heq_box
          have hj_eq := congrArg (fun p => p.2.val) heq_box
          have hre_bd : ∀ m : ZMod N, -1 ≤ (evalChar γ m).re ∧ (evalChar γ m).re ≤ 1 := fun m =>
            abs_le.mp (le_trans (Complex.abs_re_le_norm _) (le_of_eq (evalChar_norm γ m)))
          have him_bd : ∀ m : ZMod N, -1 ≤ (evalChar γ m).im ∧ (evalChar γ m).im ≤ 1 := fun m =>
            abs_le.mp (le_trans (Complex.abs_im_le_norm _) (le_of_eq (evalChar_norm γ m)))
          have hre_d := hbin _ _ (hre_bd n).1 (hre_bd n).2 (hre_bd n₀).1 (hre_bd n₀).2 hi_eq
          have him_d := hbin _ _ (him_bd n).1 (him_bd n).2 (him_bd n₀).1 (him_bd n₀).2 hj_eq
          have h2M : 2 / (M : ℝ) < r / 2 := by
            rw [div_lt_div_iff₀ hM_posR (by norm_num : (0 : ℝ) < 2)]
            have := (div_lt_iff₀ hr).mp hM_gt
            linarith
          have hsq : ‖evalChar γ n - evalChar γ n₀‖ ^ 2 < r ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im]
            have hre_sq : ((evalChar γ n).re - (evalChar γ n₀).re) ^ 2 ≤ (r / 2) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hre_d h2M.le) 2
            have him_sq : ((evalChar γ n).im - (evalChar γ n₀).im) ^ 2 ≤ (r / 2) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (le_trans him_d h2M.le) 2
            nlinarith
          nlinarith [norm_nonneg (evalChar γ n - evalChar γ n₀)]
      calc (Bhalf.filter (fun n => φ n = b)).card
          = ((Bhalf.filter (fun n => φ n = b)).image (· - n₀)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)).symm
        _ ≤ Btgt.card := Finset.card_le_card hinc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hBhalf_le : Bhalf.card ≤ (M ^ 2) ^ Λ.card * Btgt.card := by
    calc Bhalf.card = ∑ b : Box, (Bhalf.filter (fun n => φ n = b)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext n; simp
          · intro b₁ _ b₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro n hn1 hn2
            exact hne ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
      _ ≤ ∑ _b : Box, Btgt.card := Finset.sum_le_sum (fun b _ => hfiber b)
      _ = Fintype.card Box * Btgt.card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (M ^ 2) ^ Λ.card * Btgt.card := by rw [hBox_card]
  have hdub := bohr_doubling_32 Γ ρ hρ
  calc (bohrSetZModFin Γ ρ).card ≤ 32 ^ Γ.card * Bhalf.card := hdub
    _ ≤ 32 ^ Γ.card * ((M ^ 2) ^ Λ.card * Btgt.card) := Nat.mul_le_mul_left _ hBhalf_le
    _ = 32 ^ Γ.card * (M ^ 2) ^ Λ.card * Btgt.card := by ring

private lemma innerCount_swap_13 {G : Type*} [AddCommGroup G] [Fintype G]
    (A₁ A₂ A₃ : Finset G) :
    (innerCount G (convFun G (indFun A₃) (indFun (A₂.image (-·)))) (indFun A₁)).re =
      (innerCount G (convFun G (indFun A₁) (indFun A₂)) (indFun A₃)).re := by
  have hrew : ∀ (X Y Z : Finset G),
      (innerCount G (convFun G (indFun X) (indFun Y)) (indFun Z)).re =
        ∑ a ∈ X, ∑ b ∈ Y, if a + b ∈ Z then (1 : ℝ) else 0 := by
    intro X Y Z
    have h1 : (innerCount G (convFun G (indFun X) (indFun Y)) (indFun Z)).re =
        ∑ x : G, ∑ y : G, if x - y ∈ X ∧ y ∈ Y ∧ x ∈ Z then (1 : ℝ) else 0 := by
      simp only [innerCount, convFun, indFun, Complex.re_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp_all)
    rw [h1, Finset.sum_comm]
    have h2 : (∑ y : G, ∑ x : G, if x - y ∈ X ∧ y ∈ Y ∧ x ∈ Z then (1 : ℝ) else 0) =
        ∑ y : G, ∑ u : G, if u ∈ X ∧ y ∈ Y ∧ u + y ∈ Z then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun y _ => Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => by simp))
    rw [h2, Finset.sum_comm]
    trans ∑ u : G, if u ∈ X then (∑ y : G, if y ∈ Y then (if u + y ∈ Z then (1 : ℝ) else 0) else 0) else 0
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs with hu
      · refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp_all)
      · exact Finset.sum_eq_zero (fun y _ => by simp [hu])
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrew A₃ (A₂.image (-·)) A₁, hrew A₁ A₂ A₃]
  have hL : (∑ a₃ ∈ A₃, ∑ y ∈ A₂.image (-·), if a₃ + y ∈ A₁ then (1 : ℝ) else 0) =
      ∑ a₃ ∈ A₃, ∑ a₂ ∈ A₂, if a₃ - a₂ ∈ A₁ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun a₃ _ => ?_)
    rw [Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
    refine Finset.sum_congr rfl (fun a₂ _ => by rw [← sub_eq_add_neg])
  rw [hL, Finset.sum_comm]
  rw [Finset.sum_comm (s := A₁)]
  refine Finset.sum_congr rfl (fun a₂ _ => ?_)
  have h1 : (∑ a₃ ∈ A₃, if a₃ - a₂ ∈ A₁ then (1 : ℝ) else 0) =
      ∑ a₃ ∈ A₃, ∑ a₁ ∈ A₁, if a₁ + a₂ = a₃ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun a₃ _ => ?_)
    have heq : ∀ a₁ : G, (a₁ + a₂ = a₃) ↔ (a₁ = a₃ - a₂) := fun a₁ => eq_sub_iff_add_eq.symm
    simp_rw [heq]
    rw [Finset.sum_ite_eq' A₁ (a₃ - a₂) (fun _ => (1 : ℝ))]
  have h2 : (∑ a₁ ∈ A₁, if a₁ + a₂ ∈ A₃ then (1 : ℝ) else 0) =
      ∑ a₁ ∈ A₁, ∑ a₃ ∈ A₃, if a₁ + a₂ = a₃ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun a₁ _ => ?_)
    rw [Finset.sum_ite_eq A₃ (a₁ + a₂) (fun _ => (1 : ℝ))]
  rw [h1, h2, Finset.sum_comm]

private lemma claim_18_vol_arith (α α16 δ sΓ lam rΛ : ℝ) (d L : ℕ)
    (hα_pos : 0 < α) (hα_le : α ≤ (2 : ℝ) ^ (-(18 : ℤ)))
    (hα16_ge : α / 2 ≤ α16) (hα16_le : α16 ≤ 1)
    (hd_le : (d : ℝ) ≤ Real.exp ((2 : ℝ) ^ (-(18 : ℤ)) * (calL α) ^ 2))
    (hδ_ge : d ≠ 0 → (2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α / 4 ≤ δ)
    (hsΓ_ge : d = 0 ∨
      min ((2 : ℝ) ^ (-(26 : ℤ)) * (d : ℝ)⁻¹ * α16)
          (δ * ((2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)))) ≤ sΓ)
    (hsΓ_pos : 0 < sΓ)
    (hlam_ge : (1 / 2 : ℝ) ≤ lam)
    (hL_le : (L : ℝ) ≤ (2 : ℝ) ^ 21 * calL α * α⁻¹)
    (hrΛ_eq : rΛ = (4 * (max 1 L : ℝ))⁻¹) :
    ((1024 : ℝ) / (lam * sΓ) ^ 5) ^ d * (32 : ℝ) ^ d *
      (((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2) ^ L ≤
    Real.exp ((2 : ℝ) ^ 32 * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹)) := by
  have hα_le1 : α ≤ 1 := le_trans hα_le (by norm_num)
  have hcalLα_ge2 : 2 ≤ calL α := by
    unfold calL
    have h1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
    have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
    linarith
  have hcalLα_pos : 0 < calL α := by linarith
  have hinvα_le_exp : α⁻¹ ≤ Real.exp (calL α) := by
    have h1 : Real.log (1 / α) ≤ calL α := by
      unfold calL; linarith [Int.le_ceil (Real.log (1 / α))]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (one_div_pos.mpr hα_pos), one_div] at h2
    exact h2
  have hα_ge_exp : Real.exp (-calL α) ≤ α := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by
      have h1 := mul_le_mul_of_nonneg_left hinvα_le_exp hα_pos.le
      rwa [mul_inv_cancel₀ hα_pos.ne'] at h1)
  have hcalLα16_le : calL α16 ≤ 2 * calL α :=
    le_trans (calL_anti (by positivity) hα16_ge) (calL_half_le hα_pos hα_le1)
  have hcalLα16_nn : 0 ≤ calL α16 := by
    unfold calL
    have h1 : 0 ≤ Real.log (1 / α16) := Real.log_nonneg ((one_le_div (by linarith)).mpr hα16_le)
    have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α16)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
    linarith
  -- Part 1: d-factor ≤ exp(2^12 * (calL α)^2 * d)
  have hd_fac : ((1024 : ℝ) / (lam * sΓ) ^ 5) ^ d * (32 : ℝ) ^ d ≤
      Real.exp ((2 : ℝ) ^ 12 * (calL α) ^ 2 * (d : ℝ)) := by
    rcases hsΓ_ge with rfl | hsΓ_lb
    · simp
    · by_cases hd0 : d = 0
      · subst hd0; simp
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hd_inv : Real.exp (-((calL α) ^ 2)) ≤ (d : ℝ)⁻¹ := by
        have h218 : (2 : ℝ) ^ (-(18 : ℤ)) ≤ 1 := by norm_num
        have h1 : (d : ℝ) ≤ Real.exp ((calL α) ^ 2) :=
          le_trans hd_le (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (calL α)]))
        rw [Real.exp_neg]
        exact inv_anti₀ hd_pos h1
      have h2_31 : Real.exp (-((22 : ℝ))) ≤ (2 : ℝ) ^ (-(31 : ℤ)) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : (2 : ℝ) ^ 31 ≤ Real.exp 22 := by
          have he3 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : (2.71 : ℝ) ^ 22 ≤ (Real.exp 1) ^ 22 := pow_le_pow_left₀ (by norm_num) he3 22
          have hexp : (Real.exp 1) ^ 22 = Real.exp 22 := by rw [← Real.exp_nat_mul]; norm_num
          have hnum : (2 : ℝ) ^ 31 ≤ (2.71 : ℝ) ^ 22 := by norm_num
          linarith
        rw [Real.exp_neg]
        have h2 : (2 : ℝ) ^ (-(31 : ℤ)) = ((2 : ℝ) ^ 31)⁻¹ := by norm_num
        rw [h2]
        exact inv_anti₀ (by norm_num) h1
      have hsΓ_exp : Real.exp (-(200 * (calL α) ^ 2)) ≤ sΓ := by
        refine le_trans ?_ hsΓ_lb
        refine le_min ?_ ?_
        · -- κ₁ ≥ exp(-200 (calL α)^2)
          have h1 : (2 : ℝ) ^ (-(31 : ℤ)) * Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α) ≤
              (2 : ℝ) ^ (-(26 : ℤ)) * (d : ℝ)⁻¹ * α16 := by
            have h26 : (2 : ℝ) ^ (-(31 : ℤ)) ≤ (2 : ℝ) ^ (-(27 : ℤ)) := by norm_num
            have ha1 : (2 : ℝ) ^ (-(27 : ℤ)) * α ≤ (2 : ℝ) ^ (-(26 : ℤ)) * α16 := by
              have : (2 : ℝ) ^ (-(27 : ℤ)) = (2 : ℝ) ^ (-(26 : ℤ)) * (1 / 2) := by norm_num
              rw [this]; nlinarith [hα16_ge]
            have hb : Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α) ≤ (d : ℝ)⁻¹ * α :=
              mul_le_mul hd_inv hα_ge_exp (Real.exp_pos _).le (inv_nonneg.mpr hd_pos.le)
            calc (2 : ℝ) ^ (-(31 : ℤ)) * Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α)
                = (2 : ℝ) ^ (-(31 : ℤ)) * (Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α)) := by ring
              _ ≤ (2 : ℝ) ^ (-(27 : ℤ)) * (Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α)) :=
                  mul_le_mul_of_nonneg_right h26 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              _ ≤ (2 : ℝ) ^ (-(27 : ℤ)) * ((d : ℝ)⁻¹ * α) :=
                  mul_le_mul_of_nonneg_left hb (by norm_num)
              _ = (2 : ℝ) ^ (-(27 : ℤ)) * α * (d : ℝ)⁻¹ := by ring
              _ ≤ (2 : ℝ) ^ (-(26 : ℤ)) * α16 * (d : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right ha1 (inv_nonneg.mpr hd_pos.le)
              _ = (2 : ℝ) ^ (-(26 : ℤ)) * (d : ℝ)⁻¹ * α16 := by ring
          refine le_trans ?_ h1
          have h2 : Real.exp (-22) * (Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α)) ≤
              (2 : ℝ) ^ (-(31 : ℤ)) * (Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α)) :=
            mul_le_mul_of_nonneg_right h2_31 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          refine le_trans ?_ (by linarith [h2] : Real.exp (-22) * Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α) ≤
              (2 : ℝ) ^ (-(31 : ℤ)) * Real.exp (-((calL α) ^ 2)) * Real.exp (-calL α))
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hcalLα_ge2])
        · -- δ * κ₂ ≥ exp(-200 (calL α)^2)
          have hδ := hδ_ge hd0
          have hsq16 : (calL α16) ^ 2 ≤ 4 * (calL α) ^ 2 := by
            have := pow_le_pow_left₀ hcalLα16_nn hcalLα16_le 2
            linarith
          have hexp16 : Real.exp (-(128 * (calL α) ^ 2)) ≤ Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) :=
            Real.exp_le_exp.mpr (by linarith)
          have hprod : (2 : ℝ) ^ (-(31 : ℤ)) * ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ * α * Real.exp (-(128 * (calL α) ^ 2))) ≤
              δ * ((2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2))) := by
            have h1 : (2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-(128 * (calL α) ^ 2)) ≤
                (2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp16 (mul_nonneg (by norm_num) (inv_nonneg.mpr hd_pos.le))
            have h2 := mul_le_mul hδ h1
              (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hd_pos.le)) (Real.exp_pos _).le)
              (le_trans (by positivity) hδ)
            refine le_trans ?_ h2
            have heq : (2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α / 4 *
                ((2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-(128 * (calL α) ^ 2))) =
                (2 : ℝ) ^ (-(30 : ℤ)) * ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ * α * Real.exp (-(128 * (calL α) ^ 2))) := by
              have hnum : (2 : ℝ) ^ (-(18 : ℤ)) / 4 * (2 : ℝ) ^ (-(10 : ℤ)) = (2 : ℝ) ^ (-(30 : ℤ)) := by norm_num
              calc (2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α / 4 *
                    ((2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-(128 * (calL α) ^ 2)))
                  = ((2 : ℝ) ^ (-(18 : ℤ)) / 4 * (2 : ℝ) ^ (-(10 : ℤ))) *
                    ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ * α * Real.exp (-(128 * (calL α) ^ 2))) := by ring
                _ = (2 : ℝ) ^ (-(30 : ℤ)) * ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ * α * Real.exp (-(128 * (calL α) ^ 2))) := by rw [hnum]
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by norm_num)
              (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hd_pos.le) (inv_nonneg.mpr hd_pos.le)) hα_pos.le) (Real.exp_pos _).le)
          refine le_trans ?_ hprod
          have hcore : Real.exp (-22) * (Real.exp (-((calL α) ^ 2)) * Real.exp (-((calL α) ^ 2)) *
              Real.exp (-calL α) * Real.exp (-(128 * (calL α) ^ 2))) ≤
              (2 : ℝ) ^ (-(31 : ℤ)) * ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ * α * Real.exp (-(128 * (calL α) ^ 2))) := by
            have hd2 := mul_le_mul hd_inv hd_inv (Real.exp_pos _).le (inv_nonneg.mpr hd_pos.le)
            have hd2a := mul_le_mul hd2 hα_ge_exp (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr hd_pos.le) (inv_nonneg.mpr hd_pos.le))
            have hd2ae := mul_le_mul_of_nonneg_right hd2a (Real.exp_pos (-(128 * (calL α) ^ 2))).le
            exact mul_le_mul h2_31 hd2ae
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le)
              (by norm_num)
          refine le_trans ?_ hcore
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hcalLα_ge2])
      have hbase : (1024 : ℝ) / (lam * sΓ) ^ 5 * 32 ≤ Real.exp ((2 : ℝ) ^ 12 * (calL α) ^ 2) := by
        have hlam_s : (1 / 2 : ℝ) * Real.exp (-(200 * (calL α) ^ 2)) ≤ lam * sΓ :=
          mul_le_mul hlam_ge hsΓ_exp (Real.exp_pos _).le (by linarith)
        have hpow5 : ((1 / 2 : ℝ) * Real.exp (-(200 * (calL α) ^ 2))) ^ 5 ≤ (lam * sΓ) ^ 5 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le) hlam_s 5
        have hdiv : (1024 : ℝ) / (lam * sΓ) ^ 5 * 32 ≤
            (1024 : ℝ) / ((1 / 2 : ℝ) * Real.exp (-(200 * (calL α) ^ 2))) ^ 5 * 32 := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact div_le_div_of_nonneg_left (by norm_num)
            (pow_pos (mul_pos (by norm_num) (Real.exp_pos _)) 5) hpow5
        refine le_trans hdiv ?_
        have hsimp : (1024 : ℝ) / ((1 / 2 : ℝ) * Real.exp (-(200 * (calL α) ^ 2))) ^ 5 * 32 =
            (2 : ℝ) ^ 20 * Real.exp (1000 * (calL α) ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have h1 : Real.exp (↑(5 : ℕ) * -(200 * (calL α) ^ 2)) = (Real.exp (1000 * (calL α) ^ 2))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; push_cast; ring
          rw [h1, div_mul_eq_div_div, div_inv_eq_mul]
          norm_num; ring
        rw [hsimp]
        have h220 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h1 := pow_le_pow_left₀ (by norm_num) he2 20
          have h2 : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        refine le_trans (mul_le_mul_of_nonneg_right h220 (Real.exp_pos _).le) ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hcalLα_ge2])
      rw [← mul_pow]
      have hpowd := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by norm_num)
        (pow_nonneg (mul_nonneg (by linarith) hsΓ_pos.le) 5)) (by norm_num)) hbase d
      refine le_trans hpowd (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
  -- Part 2: L-factor ≤ exp(2^28 * (calL α)^3 * α⁻¹)
  have hL_fac : (((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2) ^ L ≤
      Real.exp ((2 : ℝ) ^ 28 * (calL α) ^ 2 * (calL α * α⁻¹)) := by
    have hmax_le : (max 1 L : ℝ) ≤ (2 : ℝ) ^ 21 * calL α * α⁻¹ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 21 * calL α * α⁻¹ := by
        have hinv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le1
        have hca : 2 ≤ calL α * α⁻¹ := by
          have := mul_le_mul_of_nonneg_left hinv1 hcalLα_pos.le
          linarith
        linarith
      exact max_le h1 hL_le
    have hM_le : ((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 27 * calL α * α⁻¹ := by
      have hmax_pos : (0 : ℝ) < (max 1 L : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left 1 (L : ℝ))
      have hrΛ_pos : 0 < rΛ := by rw [hrΛ_eq]; exact inv_pos.mpr (mul_pos (by norm_num) hmax_pos)
      have hdiv_le : 4 / (lam * rΛ) ≤ 32 * (max 1 L : ℝ) := by
        have h1 : 4 / (lam * rΛ) ≤ 4 / ((1 / 2 : ℝ) * rΛ) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hrΛ_pos)
            (mul_le_mul_of_nonneg_right hlam_ge hrΛ_pos.le)
        have h2 : 4 / ((1 / 2 : ℝ) * rΛ) = 32 * (max 1 L : ℝ) := by
          rw [hrΛ_eq, div_mul_eq_div_div, div_inv_eq_mul]; ring
        linarith
      have hceil_lt : (Nat.ceil (4 / (lam * rΛ)) : ℝ) < 4 / (lam * rΛ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by norm_num) (mul_nonneg (by linarith) hrΛ_pos.le))
      have hcast : ((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) = (Nat.ceil (4 / (lam * rΛ)) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]
      have h1 : (1 : ℝ) ≤ (max 1 L : ℝ) := le_max_left 1 (L : ℝ)
      linarith
    have hM_exp : ((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ≤ Real.exp (16 * calL α) := by
      refine le_trans hM_le ?_
      have hcal_exp : calL α ≤ Real.exp (calL α) := by linarith [Real.add_one_le_exp (calL α)]
      have h227 : (2 : ℝ) ^ 27 ≤ Real.exp (14 * calL α) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 := pow_le_pow_left₀ (by norm_num) he2 27
        have h2 : (Real.exp 1) ^ 27 = Real.exp 27 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 27 ≤ Real.exp (14 * calL α) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hprod1 := mul_le_mul hcal_exp hinvα_le_exp (inv_nonneg.mpr hα_pos.le) (Real.exp_pos _).le
      have hprod2 := mul_le_mul h227 hprod1 (mul_nonneg hcalLα_pos.le (inv_nonneg.mpr hα_pos.le)) (Real.exp_pos _).le
      have hprod2' : (2 : ℝ) ^ 27 * calL α * α⁻¹ ≤ Real.exp (14 * calL α) * (Real.exp (calL α) * Real.exp (calL α)) := by
        linarith [hprod2]
      refine le_trans hprod2' ?_
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hM2 : ((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (32 * calL α) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_exp 2
      refine le_trans h1 (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hpowL := pow_le_pow_left₀ (sq_nonneg _) hM2 L
    refine le_trans hpowL ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ 32 * calL α)
    have h2 : (L : ℝ) * (32 * calL α) ≤ (2 : ℝ) ^ 26 * (calL α) ^ 2 * α⁻¹ := by
      have heq : 32 * calL α * ((2 : ℝ) ^ 21 * calL α * α⁻¹) = (2 : ℝ) ^ 26 * (calL α) ^ 2 * α⁻¹ := by ring
      linarith
    have h3 : (2 : ℝ) ^ 26 * (calL α) ^ 2 * α⁻¹ ≤ (2 : ℝ) ^ 28 * (calL α) ^ 2 * (calL α * α⁻¹) := by
      have hnn : 0 ≤ (calL α) ^ 2 * α⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hα_pos.le)
      have ha : (2 : ℝ) ^ 26 * ((calL α) ^ 2 * α⁻¹) ≤ (2 : ℝ) ^ 26 * calL α * ((calL α) ^ 2 * α⁻¹) := by
        have : (2 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 26 * calL α := by linarith
        exact mul_le_mul_of_nonneg_right this hnn
      have hb : (2 : ℝ) ^ 26 * calL α * ((calL α) ^ 2 * α⁻¹) ≤ (2 : ℝ) ^ 28 * calL α * ((calL α) ^ 2 * α⁻¹) := by
        have : (2 : ℝ) ^ 26 * calL α ≤ (2 : ℝ) ^ 28 * calL α := by linarith
        exact mul_le_mul_of_nonneg_right this hnn
      linarith
    linarith
  -- Combine Part 1 and Part 2
  have hcomb := mul_le_mul hd_fac hL_fac (pow_nonneg (sq_nonneg _) L) (Real.exp_pos _).le
  refine le_trans hcomb ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hca_nn : 0 ≤ calL α * α⁻¹ := mul_nonneg hcalLα_pos.le (inv_nonneg.mpr hα_pos.le)
  have hsq_nn : 0 ≤ (calL α) ^ 2 := sq_nonneg _
  have h1 : (2 : ℝ) ^ 12 * (calL α) ^ 2 * (d : ℝ) ≤ (2 : ℝ) ^ 32 * (calL α) ^ 2 * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hsq_nn) hd_nn
  have h2 : (2 : ℝ) ^ 28 * (calL α) ^ 2 * (calL α * α⁻¹) ≤ (2 : ℝ) ^ 32 * (calL α) ^ 2 * (calL α * α⁻¹) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hsq_nn) hca_nn
  linarith

private lemma sdiff_card_decEq_irrel {α : Type*} (s t : Finset α)
    (d₁ d₂ : DecidableEq α) :
    (@sdiff (Finset α) (@Finset.instSDiff α d₁) s t).card =
      (@sdiff (Finset α) (@Finset.instSDiff α d₂) s t).card := by
  congr 1; ext x; simp

private lemma bohr_reg_sumset_bound {N : ℕ} [NeZero N]
    (Γ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ)
    (X : Finset (ZMod N)) (κ : ℝ)
    (hρ_pos : ∀ γ ∈ Γ, 0 < ρ γ)
    (hreg : IsRegularBohr Γ ρ)
    (hκ_pos : 0 < κ)
    (hκ_reg : κ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹)
    (hX_sub : X ⊆ bohrSetZModFin Γ (fun γ => κ * ρ γ)) :
    ((sumset2 X (bohrSetZModFin Γ ρ) \ bohrSetZModFin Γ ρ).card : ℝ) ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * κ * ((bohrSetZModFin Γ ρ).card : ℝ) := by
  let B := bohrSetZModFin Γ ρ
  have hXB : sumset2 X B ⊆ bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ) := by
    have h1 : sumset2 X B ⊆
        sumset2 (bohrSetZModFin Γ (fun γ => κ * ρ γ)) (bohrSetZModFin Γ (fun γ => 1 * ρ γ)) := by
      intro z hz
      simp only [sumset2, Finset.mem_image₂] at hz ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact ⟨x, hX_sub hx, y, by simpa [B, bohrSetZModFin] using hy, rfl⟩
    refine Finset.Subset.trans h1 ?_
    have h2 := bohr_sumset_subset Γ ρ κ 1
    have hadd : (fun γ => (κ + 1) * ρ γ) = (fun γ => (1 + κ) * ρ γ) := by funext γ; ring
    rwa [hadd] at h2
  have hB_sub : B ⊆ bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ) := by
    intro n hn
    simp only [B, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    intro γ hγ; exact lt_of_lt_of_le (hn γ hγ) (by nlinarith [hρ_pos γ hγ])
  have h1 : (sumset2 X B \ B).card ≤ (bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ) \ B).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hXB (Finset.Subset.refl B))
  have h2 := Finset.card_sdiff_add_card_eq_card hB_sub
  have h1R : ((sumset2 X B \ B).card : ℝ) ≤ ((bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ) \ B).card : ℝ) :=
    Nat.cast_le.mpr h1
  have h2R : ((bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ) \ B).card : ℝ) + (B.card : ℝ) =
      ((bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ)).card : ℝ) := by exact_mod_cast h2
  have hreg' := hreg κ (by rwa [abs_of_pos hκ_pos])
  rw [abs_of_pos hκ_pos] at hreg'
  have habs : ((bohrSetZModFin Γ (fun γ => (1 + κ) * ρ γ)).card : ℝ) - (B.card : ℝ) ≤
      (2 : ℝ) ^ 6 * (Γ.card : ℝ) * κ * (B.card : ℝ) := le_trans (le_abs_self _) hreg'
  linarith

private lemma inter_image_card_decEq_irrel {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → β) (d₁ d₂ : DecidableEq β) :
    (letI := d₁; (s.image f) ∩ t).card = (letI := d₂; (s.image f) ∩ t).card := by
  congr 1; ext y; simp

private lemma claim_18_construct_bohr {N : ℕ} [NeZero N] (hNprime : Nat.Prime N)
    (Γ Λ : Finset (DualGroup (ZMod N))) (ρ : DualGroup (ZMod N) → ℝ)
    (δ α α16 : ℝ)
    (hΓne : Γ.Nonempty)
    (hρ_bd : ∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2)
    (hρ_pos : ∀ γ ∈ Γ, 0 < ρ γ)
    (hregB : IsRegularBohr Γ ρ)
    (hregBδ : IsRegularBohr Γ (fun γ => δ * ρ γ))
    (hBpos : (0 : ℝ) < ((bohrSetZModFin Γ ρ).card : ℝ))
    (hBδpos : (0 : ℝ) < ((bohrSetZModFin Γ (fun γ => δ * ρ γ)).card : ℝ))
    (hα_pos : 0 < α) (hα_le_c : α ≤ (2 : ℝ) ^ (-(18 : ℤ)))
    (hα16_ge : α / 2 ≤ α16) (hα16_pos : 0 < α16) (hα16_le : α16 ≤ 1)
    (hd_le : (Γ.card : ℝ) ≤ Real.exp ((2 : ℝ) ^ (-(18 : ℤ)) * (calL α) ^ 2))
    (hδ_lb : (2 : ℝ) ^ (-(18 : ℤ)) * (Γ.card : ℝ)⁻¹ * α / 4 ≤ δ)
    (hΛ_bd : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 21 * calL α * α⁻¹) :
    let B := bohrSetZModFin Γ ρ
    let Bδ := bohrSetZModFin Γ (fun γ => δ * ρ γ)
    ∃ (Γ' : Finset (DualGroup (ZMod N))) (ρ' : DualGroup (ZMod N) → ℝ),
      let B'' := bohrSetZModFin Γ' ρ'
      Γ'.Nonempty ∧
      (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
      IsRegularBohr Γ' ρ' ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + (2 : ℝ) ^ 21 * calL α * α⁻¹ ∧
      (B''.card : ℝ) ≥ Real.exp (-((2 : ℝ) ^ 32 * (calL α) ^ 2 * ((Γ.card : ℝ) + calL α * α⁻¹))) * (B.card : ℝ) ∧
      HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) ∧
      ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(19 : ℤ)) * α16 * (B.card : ℝ) ∧
      ((sumset2 B'' Bδ \ Bδ).card : ℝ) ≤
        (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) * (Bδ.card : ℝ) := by
  intro B Bδ
  let d : ℕ := Γ.card
  let Γ' : Finset (DualGroup (ZMod N)) := Γ ∪ Λ
  let rΛ : ℝ := (4 * (max 1 Λ.card : ℝ))⁻¹
  have hrΛ_pos : 0 < rΛ := inv_pos.mpr (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left 1 _)))
  have hrΛ_le2 : rΛ ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (max 1 Λ.card : ℝ) := le_max_left 1 _
    have h2 : (4 : ℝ) ≤ 4 * (max 1 Λ.card : ℝ) := by linarith
    have h3 : (4 * (max 1 Λ.card : ℝ))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  let κ₁ : ℝ := (2 : ℝ) ^ (-(26 : ℤ)) * (d : ℝ)⁻¹ * α16
  let κ₂ : ℝ := (2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2))
  let sΓ : ℝ := if d = 0 then 1 else min κ₁ (δ * κ₂)
  have hsΓ_pos : 0 < sΓ := by
    dsimp only [sΓ]
    split_ifs with hd0
    · norm_num
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hδ_pos : 0 < δ :=
        lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) hα_pos) (by norm_num)) hδ_lb
      exact lt_min (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) hα16_pos)
        (mul_pos hδ_pos (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) (Real.exp_pos _)))
  have hsΓ_le1 : sΓ ≤ 1 := by
    dsimp only [sΓ]
    split_ifs with hd0
    · exact le_rfl
    · refine le_trans (min_le_left _ _) ?_
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
      have h1 := mul_le_mul_of_nonneg_left hdi (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-(26 : ℤ)))
      have h2 := mul_le_mul h1 hα16_le hα16_pos.le (by norm_num)
      have h3 : (2 : ℝ) ^ (-(26 : ℤ)) * 1 * 1 ≤ 1 := by norm_num
      dsimp only [κ₁]
      linarith
  let ρ₀ : DualGroup (ZMod N) → ℝ := rhoMeet Γ Λ (fun γ => sΓ * ρ γ) (fun _ => rΛ)
  have hρ₀_bd : ∀ γ ∈ Γ', 0 ≤ ρ₀ γ ∧ ρ₀ γ ≤ 2 := by
    intro γ hγ
    simp only [ρ₀, rhoMeet]
    rcases Finset.mem_union.mp hγ with hγΓ | hγΛ
    · simp only [hγΓ, ite_true]
      split_ifs with h2
      · exact ⟨le_min (mul_nonneg hsΓ_pos.le (hρ_bd γ hγΓ).1) hrΛ_pos.le,
          le_trans (min_le_right _ _) hrΛ_le2⟩
      · exact ⟨mul_nonneg hsΓ_pos.le (hρ_bd γ hγΓ).1,
          le_trans (mul_le_mul_of_nonneg_right hsΓ_le1 (hρ_bd γ hγΓ).1) (by linarith [(hρ_bd γ hγΓ).2])⟩
    · by_cases h1 : γ ∈ Γ
      · simp only [h1, hγΛ, ite_true]
        exact ⟨le_min (mul_nonneg hsΓ_pos.le (hρ_bd γ h1).1) hrΛ_pos.le,
          le_trans (min_le_right _ _) hrΛ_le2⟩
      · simp only [h1, ite_false]; exact ⟨hrΛ_pos.le, hrΛ_le2⟩
  have hΓ'ne : Γ'.Nonempty := hΓne.mono Finset.subset_union_left
  obtain ⟨lam, hlam_lb, hlam_ub, hreg'⟩ := prove_claim_11 N hNprime Γ' ρ₀ hΓ'ne hρ₀_bd
  let ρ' : DualGroup (ZMod N) → ℝ := fun γ => lam * ρ₀ γ
  let B'' : Finset (ZMod N) := bohrSetZModFin Γ' ρ'
  have hρ'_bd : ∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2 := fun γ hγ =>
    ⟨mul_nonneg (by linarith) (hρ₀_bd γ hγ).1,
      le_trans (mul_le_mul_of_nonneg_right hlam_ub (hρ₀_bd γ hγ).1) (by linarith [(hρ₀_bd γ hγ).2])⟩
  have hΓ'_card : (Γ'.card : ℝ) ≤ (d : ℝ) + (2 : ℝ) ^ 21 * calL α * α⁻¹ := by
    have h1 : (Γ'.card : ℝ) ≤ (d : ℝ) + (Λ.card : ℝ) := by exact_mod_cast Finset.card_union_le Γ Λ
    linarith
  have hB''_ctrl : HasControl B'' Λ ((4 * (Λ.card : ℝ))⁻¹) := by
    intro x hx γ hγ
    have hγ' : γ ∈ Γ' := Finset.mem_union_right Γ hγ
    have hlt : ‖evalChar γ x - 1‖ < ρ' γ := (Finset.mem_filter.mp hx).2 γ hγ'
    have hρ₀_le : ρ₀ γ ≤ rΛ := by
      simp only [ρ₀, rhoMeet]
      by_cases h1 : γ ∈ Γ
      · simp only [h1, hγ, ite_true]; exact min_le_right _ _
      · simp only [h1, ite_false]; exact le_rfl
    have hΛpos : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨γ, hγ⟩
    have hmax_eq : (max (1 : ℝ) (Λ.card : ℝ)) = (Λ.card : ℝ) := max_eq_right (by exact_mod_cast hΛpos)
    have hrΛ_eq : rΛ = (4 * (Λ.card : ℝ))⁻¹ := by dsimp only [rΛ]; rw [hmax_eq]
    have hnorm : ‖(1 : ℂ) - evalChar γ x‖ = ‖evalChar γ x - 1‖ := norm_sub_rev _ _
    rw [hnorm]
    have hρ'_le : ρ' γ ≤ rΛ := le_trans (mul_le_mul_of_nonneg_right hlam_ub (hρ₀_bd γ hγ').1) (by linarith)
    linarith
  have hB''_diffB : ((sumset2 (sumset2 B'' B'') B \ B).card : ℝ) ≤
      (2 : ℝ) ^ (-(19 : ℤ)) * α16 * (B.card : ℝ) := by
    by_cases hd0 : d = 0
    · have hΓ0 : Γ = ∅ := Finset.card_eq_zero.mp hd0
      have hBu : B = Finset.univ := by ext n; simp [B, bohrSetZModFin, hΓ0]
      rw [show sumset2 (sumset2 B'' B'') B \ B = ∅ by rw [hBu]; simp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hα16_pos.le) hBpos.le
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hB''_sub_κ1 : B'' ⊆ bohrSetZModFin Γ (fun γ => κ₁ * ρ γ) := by
        intro n hn
        simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
        intro γ hγ
        have hlt := (Finset.mem_filter.mp hn).2 γ (Finset.mem_union_left Λ hγ)
        have hρ₀_le : ρ₀ γ ≤ sΓ * ρ γ := by
          simp only [ρ₀, rhoMeet, hγ, ite_true]
          split_ifs; exact min_le_left _ _; exact le_rfl
        have hsΓ_le_κ1 : sΓ ≤ κ₁ := by simp only [sΓ, hd0, ite_false]; exact min_le_left _ _
        have h1 : ρ' γ ≤ κ₁ * ρ γ := by
          have ha := mul_le_mul_of_nonneg_right hlam_ub (hρ₀_bd γ (Finset.mem_union_left Λ hγ)).1
          have hb := mul_le_mul_of_nonneg_right hsΓ_le_κ1 (hρ_pos γ hγ).le
          linarith
        exact lt_of_lt_of_le hlt h1
      have h2B'' : sumset2 B'' B'' ⊆ bohrSetZModFin Γ (fun γ => (2 * κ₁) * ρ γ) := by
        have h1 : sumset2 B'' B'' ⊆ sumset2 (bohrSetZModFin Γ (fun γ => κ₁ * ρ γ))
            (bohrSetZModFin Γ (fun γ => κ₁ * ρ γ)) := by
          intro z hz
          simp only [sumset2, Finset.mem_image₂] at hz ⊢
          obtain ⟨x, hx, y, hy, rfl⟩ := hz
          exact ⟨x, hB''_sub_κ1 hx, y, hB''_sub_κ1 hy, rfl⟩
        refine Finset.Subset.trans h1 ?_
        have h2 := bohr_sumset_subset Γ ρ κ₁ κ₁
        have hadd : (fun γ => (κ₁ + κ₁) * ρ γ) = (fun γ => (2 * κ₁) * ρ γ) := by funext γ; ring
        rwa [hadd] at h2
      have h2κ1_pos : 0 < 2 * κ₁ := mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) hα16_pos)
      have h2κ1_reg : 2 * κ₁ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := by
        have h1 : 2 * (2 : ℝ) ^ (-(26 : ℤ)) * α16 ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
          have ha := mul_le_mul_of_nonneg_left hα16_le (by norm_num : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(26 : ℤ)))
          have hb : 2 * (2 : ℝ) ^ (-(26 : ℤ)) * 1 ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by norm_num
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hd_pos.le)
        dsimp only [κ₁, d] at h2 ⊢; linarith
      have hbd := bohr_reg_sumset_bound Γ ρ (sumset2 B'' B'') (2 * κ₁) hρ_pos hregB h2κ1_pos h2κ1_reg h2B''
      have hcalc : (2 : ℝ) ^ 6 * (d : ℝ) * (2 * κ₁) * (B.card : ℝ) =
          (2 : ℝ) ^ (-(19 : ℤ)) * α16 * (B.card : ℝ) := by
        dsimp only [κ₁]
        have hd_c : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
        have hpow : (2 : ℝ) ^ 6 * 2 * (2 : ℝ) ^ (-(26 : ℤ)) = (2 : ℝ) ^ (-(19 : ℤ)) := by norm_num
        calc (2 : ℝ) ^ 6 * (d : ℝ) * (2 * ((2 : ℝ) ^ (-(26 : ℤ)) * (d : ℝ)⁻¹ * α16)) * (B.card : ℝ)
            = ((2 : ℝ) ^ 6 * 2 * (2 : ℝ) ^ (-(26 : ℤ))) * ((d : ℝ) * (d : ℝ)⁻¹) * α16 * (B.card : ℝ) := by ring
          _ = (2 : ℝ) ^ (-(19 : ℤ)) * α16 * (B.card : ℝ) := by rw [hpow, hd_c, mul_one]
      exact hcalc ▸ hbd
  have hB''_diffBδ : ((sumset2 B'' Bδ \ Bδ).card : ℝ) ≤
      (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) * (Bδ.card : ℝ) := by
    by_cases hd0 : d = 0
    · have hΓ0 : Γ = ∅ := Finset.card_eq_zero.mp hd0
      have hBδu : Bδ = Finset.univ := by ext n; simp [Bδ, bohrSetZModFin, hΓ0]
      rw [show sumset2 B'' Bδ \ Bδ = ∅ by rw [hBδu]; simp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hBδpos.le
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hδ_pos : 0 < δ :=
        lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) hα_pos) (by norm_num)) hδ_lb
      have hκ2_pos : 0 < κ₂ := mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) (Real.exp_pos _)
      have hB''_sub_κ2 : B'' ⊆ bohrSetZModFin Γ (fun γ => κ₂ * (δ * ρ γ)) := by
        intro n hn
        simp only [bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
        intro γ hγ
        have hlt := (Finset.mem_filter.mp hn).2 γ (Finset.mem_union_left Λ hγ)
        have hρ₀_le : ρ₀ γ ≤ sΓ * ρ γ := by
          simp only [ρ₀, rhoMeet, hγ, ite_true]
          split_ifs; exact min_le_left _ _; exact le_rfl
        have hsΓ_le : sΓ ≤ δ * κ₂ := by simp only [sΓ, hd0, ite_false]; exact min_le_right _ _
        have h1 : ρ' γ ≤ κ₂ * (δ * ρ γ) := by
          have ha := mul_le_mul_of_nonneg_right hlam_ub (hρ₀_bd γ (Finset.mem_union_left Λ hγ)).1
          have hb := mul_le_mul_of_nonneg_right hsΓ_le (hρ_pos γ hγ).le
          linarith
        exact lt_of_lt_of_le hlt h1
      have hκ2_reg : κ₂ ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := by
        have hexp1 : Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (calL α16)])
        have h1 : (2 : ℝ) ^ (-(10 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
          have ha := mul_le_mul_of_nonneg_left hexp1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-(10 : ℤ)))
          have hb : (2 : ℝ) ^ (-(10 : ℤ)) * 1 ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by norm_num
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hd_pos.le)
        dsimp only [κ₂, d] at h2 ⊢; linarith
      have hbd := bohr_reg_sumset_bound Γ (fun γ => δ * ρ γ) B'' κ₂
        (fun γ hγ => mul_pos hδ_pos (hρ_pos γ hγ)) hregBδ hκ2_pos hκ2_reg hB''_sub_κ2
      have hcalc : (2 : ℝ) ^ 6 * (d : ℝ) * κ₂ * (Bδ.card : ℝ) =
          (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) * (Bδ.card : ℝ) := by
        dsimp only [κ₂]
        have hd_c : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
        have hpow : (2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(10 : ℤ)) = (2 : ℝ) ^ (-(4 : ℤ)) := by norm_num
        calc (2 : ℝ) ^ 6 * (d : ℝ) * ((2 : ℝ) ^ (-(10 : ℤ)) * (d : ℝ)⁻¹ * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2))) * (Bδ.card : ℝ)
            = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(10 : ℤ))) * ((d : ℝ) * (d : ℝ)⁻¹) *
              Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) * (Bδ.card : ℝ) := by ring
          _ = (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) * (Bδ.card : ℝ) := by
              rw [hpow, hd_c, mul_one]
      exact hcalc ▸ hbd
  have hvol : (B''.card : ℝ) ≥
      Real.exp (-((2 : ℝ) ^ 32 * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹))) * (B.card : ℝ) := by
    have hinc : bohrSetZModFin Γ (fun γ => (lam * sΓ) * ρ γ) ∩
        bohrSetZModFin Λ (fun _ => lam * rΛ) ⊆ B'' := by
      intro n hn
      rw [Finset.mem_inter] at hn
      simp only [B'', bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and]
      intro γ hγ
      simp only [ρ', ρ₀, rhoMeet]
      rcases Finset.mem_union.mp hγ with hγΓ | hγΛ
      · simp only [hγΓ, ite_true]
        have h1 := (Finset.mem_filter.mp hn.1).2 γ hγΓ
        split_ifs with h2
        · have h2' := (Finset.mem_filter.mp hn.2).2 γ h2
          rw [mul_min_of_nonneg _ _ (by linarith)]
          exact lt_min (by linarith) h2'
        · linarith
      · by_cases h1 : γ ∈ Γ
        · simp only [h1, hγΛ, ite_true]
          have h1' := (Finset.mem_filter.mp hn.1).2 γ h1
          have h2' := (Finset.mem_filter.mp hn.2).2 γ hγΛ
          rw [mul_min_of_nonneg _ _ (by linarith)]
          exact lt_min (by linarith) h2'
        · simp only [h1, ite_false]
          exact (Finset.mem_filter.mp hn.2).2 γ hγΛ
    have hlam_sΓ_pos : 0 < lam * sΓ := mul_pos (by linarith) hsΓ_pos
    have hlam_sΓ_le1 : lam * sΓ ≤ 1 := by nlinarith [hlam_ub, hsΓ_le1, hsΓ_pos]
    have hscale := bohr_scale_lower Γ ρ hρ_pos hlam_sΓ_pos hlam_sΓ_le1
    have hadd := bohr_add_chars_lower Γ Λ (fun γ => (lam * sΓ) * ρ γ)
      (fun γ hγ => mul_pos hlam_sΓ_pos (hρ_pos γ hγ))
      (mul_pos (by linarith : (0 : ℝ) < lam) hrΛ_pos)
    have haddR : ((bohrSetZModFin Γ (fun γ => (lam * sΓ) * ρ γ)).card : ℝ) ≤
        (32 : ℝ) ^ d * (((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2) ^ Λ.card * (B''.card : ℝ) := by
      have h1 : (bohrSetZModFin Γ (fun γ => (lam * sΓ) * ρ γ)).card ≤
          32 ^ d * ((Nat.ceil (4 / (lam * rΛ)) + 1) ^ 2) ^ Λ.card * B''.card :=
        le_trans hadd (Nat.mul_le_mul_left _ (Finset.card_le_card hinc))
      exact_mod_cast h1
    have hB_le : (B.card : ℝ) ≤
        ((1024 : ℝ) / (lam * sΓ) ^ 5) ^ d * (32 : ℝ) ^ d *
          (((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2) ^ Λ.card * (B''.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left haddR
        (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1024) (pow_nonneg hlam_sΓ_pos.le 5)) d)
      have hassoc : ((1024 : ℝ) / (lam * sΓ) ^ 5) ^ d *
          ((32 : ℝ) ^ d * (((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2) ^ Λ.card * (B''.card : ℝ)) =
          ((1024 : ℝ) / (lam * sΓ) ^ 5) ^ d * (32 : ℝ) ^ d *
          (((Nat.ceil (4 / (lam * rΛ)) + 1 : ℕ) : ℝ) ^ 2) ^ Λ.card * (B''.card : ℝ) := by ring
      exact le_trans hscale (hassoc ▸ h1)
    have harith := claim_18_vol_arith α α16 δ sΓ lam rΛ d Λ.card hα_pos hα_le_c hα16_ge hα16_le
      hd_le (fun _ => hδ_lb) (by
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · exact Or.inr (by simp only [sΓ, hd0, ite_false]; exact le_rfl)) hsΓ_pos hlam_lb hΛ_bd rfl
    have hB_exp : (B.card : ℝ) ≤
        Real.exp ((2 : ℝ) ^ 32 * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹)) * (B''.card : ℝ) :=
      le_trans hB_le (mul_le_mul_of_nonneg_right harith (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hB_exp
      (Real.exp_pos (-((2 : ℝ) ^ 32 * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  exact ⟨Γ', ρ', hΓ'ne, hρ'_bd, hreg', hΓ'_card, hvol, hB''_ctrl, hB''_diffB, hB''_diffBδ⟩

theorem prove_claim_18 : claim_18 := by
  refine ⟨(2 : ℝ) ^ (-(18 : ℤ)), (2 : ℝ) ^ (-(2 : ℤ)), (2 : ℝ) ^ 21, (2 : ℝ) ^ 32,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro N _ hNprime Γ ρ δ hΓne hρ_bd hregB d B Bδ A₁ A₂ A₃ hA₁ hA₂ hA₃
    _hBne _hBδne _hA₁ne _hA₂ne _hA₃ne α₁ α₂ α₃ α
    hd_le hregBδ hδ_lb hδ_ub
  by_cases hempty : A₁ = ∅ ∨ A₂ = ∅ ∨ A₃ = ∅
  · left
    have h0 : α₁ * α₂ * α₃ = 0 := by
      rcases hempty with rfl | rfl | rfl <;> simp [α₁, α₂, α₃]
    rw [show (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (Bδ.card : ℝ) =
        (2 : ℝ) ^ (-(2 : ℤ)) * (α₁ * α₂ * α₃) * (B.card : ℝ) * (Bδ.card : ℝ) by ring, h0]
    simp only [mul_zero, zero_mul, ge_iff_le]
    exact innerCount_conv_indFun_nonneg A₁ A₂ A₃
  push Not at hempty
  obtain ⟨hA₁ne, hA₂ne, hA₃ne⟩ := hempty
  have hBne : B.Nonempty := hA₁ne.mono hA₁
  have hBδne : Bδ.Nonempty := hA₃ne.mono hA₃
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hBδpos : (0 : ℝ) < (Bδ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBδne)
  have hα₁_pos : 0 < α₁ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₁ne)) hBpos
  have hα₂_pos : 0 < α₂ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₂ne)) hBpos
  have hα₃_pos : 0 < α₃ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA₃ne)) hBδpos
  have hα_pos : 0 < α := lt_min (by norm_num) (lt_min hα₁_pos (lt_min hα₂_pos hα₃_pos))
  have hα_le_c : α ≤ (2 : ℝ) ^ (-(18 : ℤ)) := min_le_left _ _
  have hα_le1 : α ≤ 1 := le_trans hα_le_c (by norm_num)
  have hρ_pos : ∀ γ ∈ Γ, 0 < ρ γ := by
    intro γ hγ
    by_contra hle
    push Not at hle
    obtain ⟨b, hb⟩ := hBne
    have hlt := (Finset.mem_filter.mp hb).2 γ hγ
    linarith [norm_nonneg (evalChar γ b - 1)]
  -- Establish Bδ ⊆ B and |(Bδ + B) \ B| ≤ 2^(-2) * α16 * |B|
  let A₂neg : Finset (ZMod N) := A₂.image (-·)
  have hA₂neg_card : A₂neg.card = A₂.card :=
    Finset.card_image_of_injective A₂ neg_injective
  have hA₂neg_sub : A₂neg ⊆ B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact bohrSetZModFin_symmetric Γ ρ a (hA₂ ha)
  let α16 : ℝ := (2 : ℝ)⁻¹ * min ((2 : ℝ) ^ (-(5 : ℤ)))
    (min ((A₃.card : ℝ) / (Bδ.card : ℝ)) (min ((A₂neg.card : ℝ) / (B.card : ℝ)) ((A₁.card : ℝ) / (B.card : ℝ))))
  have hα16_ge : α / 2 ≤ α16 := by
    dsimp only [α16]
    rw [hA₂neg_card]
    have hmin : α ≤ min ((2 : ℝ) ^ (-(5 : ℤ))) (min α₃ (min α₂ α₁)) := by
      refine le_min (le_trans (min_le_left _ _) (by norm_num)) ?_
      refine le_min (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) ?_
      refine le_min (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) ?_
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    linarith
  have hα16_pos : 0 < α16 := by linarith
  have hα16_le : α16 ≤ 1 := by
    have h1 : min ((2 : ℝ) ^ (-(5 : ℤ)))
        (min ((A₃.card : ℝ) / (Bδ.card : ℝ)) (min ((A₂neg.card : ℝ) / (B.card : ℝ)) ((A₁.card : ℝ) / (B.card : ℝ)))) ≤
        (2 : ℝ) ^ (-(5 : ℤ)) := min_le_left _ _
    have h2 : (2 : ℝ) ^ (-(5 : ℤ)) = 1 / 32 := by norm_num
    dsimp only [α16]
    linarith
  have hBδ_sub : Bδ ⊆ B := by
    by_cases hd0 : d = 0
    · have hΓ0 : Γ = ∅ := Finset.card_eq_zero.mp hd0
      intro n _; simp [B, bohrSetZModFin, hΓ0]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hδ_le1 : δ ≤ 1 := by
        have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
        have h2 : (2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α ≤ (2 : ℝ) ^ (-(18 : ℤ)) * 1 * 1 := by
          have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-(18 : ℤ)))
          exact mul_le_mul ha hα_le1 hα_pos.le (by norm_num)
        have h3 : (2 : ℝ) ^ (-(18 : ℤ)) * 1 * 1 ≤ 1 := by norm_num
        linarith
      intro n hn
      simp only [B, Bδ, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      intro γ hγ
      exact lt_of_lt_of_le (hn γ hγ) (by nlinarith [hρ_pos γ hγ])
  have hDiff_Bδ : ((sumset2 Bδ B \ B).card : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α16 * (B.card : ℝ) := by
    by_cases hd0 : d = 0
    · have hΓ0 : Γ = ∅ := Finset.card_eq_zero.mp hd0
      have hB_univ : B = Finset.univ := by ext n; simp [B, bohrSetZModFin, hΓ0]
      have hemp : sumset2 Bδ B \ B = ∅ := by rw [hB_univ]; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hα16_pos.le) hBpos.le
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hδ_pos : 0 < δ :=
        lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num) (inv_pos.mpr hd_pos)) hα_pos) (by norm_num)) hδ_lb
      have hinc : sumset2 Bδ B ⊆ bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ) := by
        have h1 := bohr_sumset_subset Γ ρ δ 1
        have hB1 : bohrSetZModFin Γ (fun γ => 1 * ρ γ) = B := by simp [B, bohrSetZModFin]
        have hadd : (fun γ => (δ + 1) * ρ γ) = (fun γ => (1 + δ) * ρ γ) := by funext γ; ring
        rw [hB1, hadd] at h1
        exact h1
      have hB_sub_1δ : B ⊆ bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ) := by
        have h := bohr_card_mono Γ ρ (fun γ hγ => (hρ_pos γ hγ).le) (by linarith : (1 : ℝ) ≤ 1 + δ)
        intro n hn
        simp only [B, bohrSetZModFin, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
        intro γ hγ; exact lt_of_lt_of_le (hn γ hγ) (by nlinarith [hρ_pos γ hγ])
      have hsdiff_le : ((sumset2 Bδ B \ B).card : ℝ) ≤
          ((bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ)).card : ℝ) - (B.card : ℝ) := by
        have h1 : sumset2 Bδ B \ B ⊆ bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ) \ B :=
          Finset.sdiff_subset_sdiff hinc (Finset.Subset.refl B)
        have h2 : (sumset2 Bδ B \ B).card ≤ (bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ) \ B).card :=
          Finset.card_le_card h1
        have h3 := Finset.card_sdiff_add_card_eq_card hB_sub_1δ
        have h2R : ((sumset2 Bδ B \ B).card : ℝ) ≤ ((bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ) \ B).card : ℝ) :=
          Nat.cast_le.mpr h2
        have h3R : ((bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ) \ B).card : ℝ) + (B.card : ℝ) =
            ((bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ)).card : ℝ) := by exact_mod_cast h3
        linarith
      have hδ_reg : |δ| ≤ (2 : ℝ) ^ (-(6 : ℤ)) * (Γ.card : ℝ)⁻¹ := by
        rw [abs_of_pos hδ_pos]
        refine le_trans hδ_ub ?_
        have h1 : (2 : ℝ) ^ (-(18 : ℤ)) * α ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by
          have : (2 : ℝ) ^ (-(18 : ℤ)) * 1 ≤ (2 : ℝ) ^ (-(6 : ℤ)) := by norm_num
          have := mul_le_mul_of_nonneg_left hα_le1 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-(18 : ℤ)))
          linarith
        have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hd_pos.le)
        linarith
      have hreg := hregB δ hδ_reg
      rw [abs_of_pos hδ_pos] at hreg
      have hdiff_abs : ((bohrSetZModFin Γ (fun γ => (1 + δ) * ρ γ)).card : ℝ) - (B.card : ℝ) ≤
          (2 : ℝ) ^ 6 * (d : ℝ) * δ * (B.card : ℝ) := le_trans (le_abs_self _) hreg
      have hbound : (2 : ℝ) ^ 6 * (d : ℝ) * δ ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α16 := by
        have h1 := mul_le_mul_of_nonneg_left hδ_ub (mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 6) hd_pos.le)
        have hsimp : (2 : ℝ) ^ 6 * (d : ℝ) * ((2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α) =
            (2 : ℝ) ^ (-(12 : ℤ)) * α := by
          have hd_cancel : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
          have hpow : (2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(18 : ℤ)) = (2 : ℝ) ^ (-(12 : ℤ)) := by norm_num
          calc (2 : ℝ) ^ 6 * (d : ℝ) * ((2 : ℝ) ^ (-(18 : ℤ)) * (d : ℝ)⁻¹ * α)
              = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (-(18 : ℤ))) * ((d : ℝ) * (d : ℝ)⁻¹) * α := by ring
            _ = (2 : ℝ) ^ (-(12 : ℤ)) * α := by rw [hpow, hd_cancel, mul_one]
        have h2 : (2 : ℝ) ^ (-(12 : ℤ)) * α ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α16 := by
          have h12 : (2 : ℝ) ^ (-(12 : ℤ)) = (1 / 4096 : ℝ) := by norm_num
          have h2' : (2 : ℝ) ^ (-(2 : ℤ)) = (1 / 4 : ℝ) := by norm_num
          rw [h12, h2']; linarith [hα16_ge]
        exact le_trans h1 (hsimp ▸ h2)
      exact le_trans hsdiff_le (le_trans hdiff_abs (mul_le_mul_of_nonneg_right hbound hBpos.le))
  -- Apply prove_claim_16 to (B, Bδ, A₃, A₂neg, A₁)
  have hDiff_Bδ' : ((@sdiff (Finset (ZMod N)) (@Finset.instSDiff (ZMod N) (Classical.decEq _))
      (sumset2 Bδ B) B).card : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℤ)) * α16 * (B.card : ℝ) := by
    rw [sdiff_card_decEq_irrel _ _ (Classical.decEq _) (ZMod.decidableEq N)]
    exact hDiff_Bδ
  have h16 := prove_claim_16 (ZMod N) B Bδ A₃ A₂neg A₁ hBδ_sub hA₃ hA₂neg_sub hA₁
    hBne hBδne hA₃ne (hA₂ne.image _) hA₁ne hDiff_Bδ'
  rcases h16 with hgood | ⟨Λ, hΛcard, hΛinc⟩
  · left
    have hswap := innerCount_swap_13 A₁ A₂ A₃
    have hA₂_eq : A₂neg = @Finset.image (ZMod N) (ZMod N) (Classical.decEq _) (-·) A₂ := by
      ext y; simp [A₂neg]
    rw [hA₂neg_card] at hgood
    rw [hA₂_eq, hswap] at hgood
    have heq : (2 : ℝ) ^ (-(2 : ℤ)) * (A₃.card / Bδ.card) * (A₂.card / B.card) * (A₁.card / B.card) * (B.card : ℝ) * (Bδ.card : ℝ) =
        (2 : ℝ) ^ (-(2 : ℤ)) * α₁ * α₂ * α₃ * (B.card : ℝ) * (Bδ.card : ℝ) := by
      dsimp only [α₁, α₂, α₃]; ring
    exact le_trans (le_of_eq heq.symm) hgood
  · right
    -- Bound Λ.card ≤ 2^21 * calL α * α⁻¹
    have hΛ_bd : (Λ.card : ℝ) ≤ (2 : ℝ) ^ 21 * calL α * α⁻¹ := by
      refine le_trans hΛcard ?_
      change (2 : ℝ) ^ 19 * calL α16 * α16⁻¹ ≤ (2 : ℝ) ^ 21 * calL α * α⁻¹
      have hc1 : calL α16 ≤ 2 * calL α :=
        le_trans (calL_anti (div_pos hα_pos (by norm_num)) hα16_ge) (calL_half_le hα_pos hα_le1)
      have hc2 : α16⁻¹ ≤ 2 * α⁻¹ := by
        have h1 := inv_anti₀ (div_pos hα_pos (by norm_num)) hα16_ge
        have h2 : (α / 2)⁻¹ = 2 * α⁻¹ := by field_simp [hα_pos.ne']
        linarith
      have hcalLα_nn : 0 ≤ calL α := by
        unfold calL
        have h1 : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
        have h2 : (0 : ℝ) ≤ (⌈Real.log (1 / α)⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg h1
        linarith
      have hprod := mul_le_mul hc1 hc2 (inv_nonneg.mpr hα16_pos.le) (mul_nonneg (by norm_num) hcalLα_nn)
      have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 19)
      linarith
    -- Construct Γ', ρ' via claim_18_construct_bohr
    obtain ⟨Γ', ρ', hΓ'ne, hρ'_bd, hreg', hΓ'_card, hvol, hB''_ctrl, hB''_diffB, hB''_diffBδ⟩ :=
      claim_18_construct_bohr hNprime Γ Λ ρ δ α α16 hΓne hρ_bd hρ_pos hregB hregBδ hBpos hBδpos
        hα_pos hα_le_c hα16_ge hα16_pos hα16_le hd_le hδ_lb hΛ_bd
    let B'' : Finset (ZMod N) := bohrSetZModFin Γ' ρ'
    -- Apply hΛinc B'' and map A₂neg back to A₂ via symmetry of B''
    have hB''_diffB' : ((@sdiff (Finset (ZMod N)) (@Finset.instSDiff (ZMod N) (Classical.decEq _))
        (sumset2 (sumset2 B'' B'') B) B).card : ℝ) ≤ (2 : ℝ) ^ (-(19 : ℤ)) * α16 * (B.card : ℝ) := by
      rw [sdiff_card_decEq_irrel _ _ (Classical.decEq _) (ZMod.decidableEq N)]
      exact hB''_diffB
    have hB''_diffBδ' : ((@sdiff (Finset (ZMod N)) (@Finset.instSDiff (ZMod N) (Classical.decEq _))
        (sumset2 B'' Bδ) Bδ).card : ℝ) ≤
        (2 : ℝ) ^ (-(4 : ℤ)) * Real.exp (-((2 : ℝ) ^ 5 * (calL α16) ^ 2)) * (Bδ.card : ℝ) := by
      rw [sdiff_card_decEq_irrel _ _ (Classical.decEq _) (ZMod.decidableEq N)]
      exact hB''_diffBδ
    obtain ⟨x, hx⟩ := hΛinc B'' (bohrSetZModFin_symmetric Γ' ρ') hB''_ctrl hB''_diffB' hB''_diffBδ'
    have hvol' : (B''.card : ℝ) ≥
        Real.exp (-((2 : ℝ) ^ 32) * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹)) * (B.card : ℝ) := by
      have heq : -((2 : ℝ) ^ 32) * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹) =
          -((2 : ℝ) ^ 32 * (calL α) ^ 2 * ((d : ℝ) + calL α * α⁻¹)) := by ring
      rw [heq]; exact hvol
    refine ⟨Γ', ρ', hΓ'ne, hρ'_bd, hreg', hΓ'_card, hvol', ?_⟩
    rcases hx with h2 | h1
    · refine ⟨-x, Or.inr ?_⟩
      rw [hA₂neg_card] at h2
      rw [inter_image_card_decEq_irrel A₂neg B'' (· - x) (Classical.decEq _) (ZMod.decidableEq N)] at h2
      have hcard_eq : ((A₂neg.image (· - x)) ∩ B'').card =
          ((A₂.image (· - (-x))) ∩ B'').card := by
        refine Finset.card_bij (fun y _ => -y) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_inter, Finset.mem_image] at hy ⊢
          obtain ⟨⟨z, hz, rfl⟩, hyB⟩ := hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
          exact ⟨⟨a, ha, by abel⟩, bohrSetZModFin_symmetric Γ' ρ' _ hyB⟩
        · intro y₁ _ y₂ _ h; exact neg_inj.mp h
        · intro w hw
          rw [Finset.mem_inter, Finset.mem_image] at hw
          obtain ⟨⟨a, ha, rfl⟩, hwB⟩ := hw
          refine ⟨-(a - -x), ?_, neg_neg _⟩
          rw [Finset.mem_inter, Finset.mem_image]
          exact ⟨⟨-a, Finset.mem_image_of_mem _ ha, by abel⟩, bohrSetZModFin_symmetric Γ' ρ' _ hwB⟩
      rw [hcard_eq] at h2
      exact h2
    · refine ⟨x, Or.inl ?_⟩
      rw [inter_image_card_decEq_irrel A₁ B'' (· - x) (Classical.decEq _) (ZMod.decidableEq N)] at h1
      exact h1

end Audit.A3491
