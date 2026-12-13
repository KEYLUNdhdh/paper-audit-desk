import Mathlib

set_option autoImplicit false

namespace Audit.A2790

open scoped Pointwise

/-! ### Common definitions for math/0501313v2 -/

def bernoulliMat (n : ℕ) (M : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if M i j then 1 else -1

noncomputable def singularityProb (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) Bool =>
    (bernoulliMat n M).det = 0)).card : ℝ) / (2 : ℝ) ^ (n * n)

def signVec {n p : ℕ} (b : Fin n → Bool) : Fin n → ZMod p :=
  fun i => if b i then 1 else -1

def pmCube (n p : ℕ) [NeZero p] : Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun x => ∀ i : Fin n, x i = 1 ∨ x i = -1)

def isNonTrivialHyperplane (n p : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Module.finrank (ZMod p) V = n - 1 ∧
  Submodule.span (ZMod p) ({x : Fin n → ZMod p | x ∈ V ∧ x ∈ pmCube n p}) = V

open Classical in
noncomputable def combGrassmannian (n p k : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin n → ZMod p)) :=
  letI : Finite (Submodule (ZMod p) (Fin n → ZMod p)) :=
    Finite.of_injective
      (SetLike.coe : Submodule (ZMod p) (Fin n → ZMod p) → Set (Fin n → ZMod p))
      SetLike.coe_injective
  (Set.toFinite {V : Submodule (ZMod p) (Fin n → ZMod p) |
    isNonTrivialHyperplane n p V ∧
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) <
      (((pmCube n p).filter (· ∈ V)).card : ℝ) ∧
    (((pmCube n p).filter (· ∈ V)).card : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) / (n : ℝ))}).toFinset

open Classical in
private lemma mem_combGrassmannian {n p k : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} :
    V ∈ combGrassmannian n p k ↔
      isNonTrivialHyperplane n p V ∧
      (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) <
        (((pmCube n p).filter (· ∈ V)).card : ℝ) ∧
      (((pmCube n p).filter (· ∈ V)).card : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) := by
  simp [combGrassmannian]

open Classical in
noncomputable def probXIn (n p : ℕ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n

open Classical in
noncomputable def probAV (n p : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
    Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) /
    (2 : ℝ) ^ (n * n)

noncomputable def tritWeight (μ : ℝ) (t : Fin 3) : ℝ :=
  match t with
  | 0 => 1 - μ
  | 1 => μ / 2
  | 2 => μ / 2

def tritVal (p : ℕ) (t : Fin 3) : ZMod p :=
  match t with
  | 0 => 0
  | 1 => 1
  | 2 => -1

def tritVec {n p : ℕ} (y : Fin n → Fin 3) : Fin n → ZMod p :=
  fun i => tritVal p (y i)

noncomputable def tritVecWeight {n : ℕ} (μ : ℝ) (y : Fin n → Fin 3) : ℝ :=
  ∏ i : Fin n, tritWeight μ (y i)

open Classical in
noncomputable def probYIn (n p : ℕ) (μ : ℝ)
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ y : Fin n → Fin 3, if tritVec y ∈ W then tritVecWeight μ y else 0

open Classical in
noncomputable def probBVm (n p : ℕ) [Fact p.Prime] (μ : ℝ) (m : ℕ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ Y : Fin m → Fin n → Fin 3,
    if LinearIndependent (ZMod p) (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∧
       ∀ j : Fin m, tritVec (Y j) ∈ V
    then ∏ j : Fin m, tritVecWeight μ (Y j)
    else 0

def isUnexceptional (n p : ℕ) (μ ε₁ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  probXIn n p V < ε₁ * probYIn n p μ V

def isExceptional (n p : ℕ) (μ ε₁ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  ε₁ * probYIn n p μ V ≤ probXIn n p V

def iterSum {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => iterSum A k + A

noncomputable def realChoose (x : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (Nat.factorial m : ℝ)

noncomputable def specF {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

noncomputable def specG {n p : ℕ} (a : Fin n → ZMod p) (μ : ℝ) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, ((1 - μ) + μ * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

open Classical in
noncomputable def spectrum {n p : ℕ} [NeZero p] (a : Fin n → ZMod p) (ε₂ : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun ξ => ε₂ ≤ specF a ξ)

noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

noncomputable def bohrNorm {p : ℕ} (Λ : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) *
    ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2)

open Classical in
noncomputable def bohrSet {p : ℕ} [NeZero p] (Λ : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => bohrNorm Λ x ≤ 1 / 100)

def linComb {G : Type} [AddCommGroup G] {d : ℕ} (v : Fin d → G) (m : Fin d → ℤ) : G :=
  ∑ j : Fin d, m j • v j

open Classical in
noncomputable def symBox {d : ℕ} (N : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun j => Finset.Icc (-(N j : ℤ)) (N j : ℤ))).filter
    (fun m => ∀ j : Fin d, -(N j : ℝ) / 2 ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ (N j : ℝ) / 2)

open Classical in
noncomputable def symProg {G : Type} [AddCommGroup G] [DecidableEq G] {d : ℕ}
    (N : Fin d → ℕ) (v : Fin d → G) : Finset G :=
  (symBox N).image (linComb v)

def isProperSymProg {G : Type} [AddCommGroup G] {d : ℕ}
    (N : Fin d → ℕ) (v : Fin d → G) : Prop :=
  Set.InjOn (linComb v) (symBox N : Set (Fin d → ℤ))

/-! ### Formalized Claims -/

/-- Theorem 1.2: Singularity probability of random Bernoulli matrices is at most (3/4 + o(1))^n. -/
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → singularityProb n ≤ (3 / 4 + ε) ^ n

open Classical in
/-- Lemma 2.3 (Small combinatorial dimension estimate). -/
def claim_2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (α : ℝ), 0 < α → α < 1 →
    ∑ k ∈ (Finset.Icc n (n * n)).filter (fun (k : ℕ) => (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ α ^ n),
      ∑ V ∈ combGrassmannian n p k, probAV n p V ≤ (n : ℝ) * α ^ n

open Classical in
/-- Lemma 4.1 (Unexceptional space estimate). -/
def claim_3 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∀ (δ : ℝ), 0 < δ →
  ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (k : ℕ), n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
    ∑ V ∈ (combGrassmannian n p k).filter (isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁),
      probAV n p V ≤ (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100)

/-- Lemma 4.3 (Weighted Odlyzko lemma). -/
def claim_4 : Prop :=
  ∀ (n d : ℕ), d ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (μ : ℝ), 0 < μ → μ < 1 / 4 →
  ∀ (W : Submodule (ZMod p) (Fin n → ZMod p)),
    Module.finrank (ZMod p) W = d →
    probYIn n p μ W ≤ (1 - μ) ^ (n - d)

/-- Lemma 4.4 (Lower bound on P(B_{V,m}) for unexceptional V). -/
def claim_5 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∀ (δ : ℝ), 0 < δ →
  ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (k : ℕ), n ≤ k → k ≤ n * n →
    (3 / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) →
    (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)),
    V ∈ combGrassmannian n p k →
    isUnexceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    probBVm n p (1 / 4 - ε₀ / 100) (Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2)) V ≥
      (2 : ℝ) ^ (-(δ * (n : ℝ))) *
        ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^
          (Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2))

/-- Lemma 6.4 (Ruzsa sum set estimates). -/
def claim_6 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G) (C : ℝ),
    1 ≤ C → -A = A → ((iterSum A 4).card : ℝ) ≤ C * (A.card : ℝ) →
    ∀ (k : ℕ), 4 ≤ k →
      ((iterSum A k).card : ℝ) ≤ realChoose (C + (k : ℝ) - 3) (k - 2) * C * (A.card : ℝ)

/-- Lemma 7.1 (Comparison between f and g). -/
def claim_7 : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) (μ : ℝ),
    0 < μ → μ < 1 / 4 →
    ∀ (ξ : ZMod p), specF a ξ ≤ (specG a μ ξ) ^ (1 / (4 * μ))

/-- Lemma 7.2 (Spectrum cardinality and iterated sumset bounds). -/
def claim_8 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∃ (ε₂_max : ℝ), 0 < ε₂_max ∧
  ∀ (ε₂ : ℝ), 0 < ε₂ → ε₂ < ε₂_max →
  ∃ (C : ℕ), 1 ≤ C ∧
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (dnum : ℕ), n ≤ dnum → dnum ≤ n * n →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p),
    V ∈ combGrassmannian n p dnum →
    isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
    ((C : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - (dnum : ℝ) / (n : ℝ))) * (p : ℝ) ≤
        ((spectrum a ε₂).card : ℝ) ∧
     ((spectrum a ε₂).card : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - (dnum : ℝ) / (n : ℝ))) * (p : ℝ) ∧
     ∀ (k : ℕ), 4 ≤ k →
       ((iterSum (spectrum a ε₂) k).card : ℝ) ≤
         (Nat.choose (C + k - 3) (k - 2) : ℝ) * (C : ℝ) *
           (2 : ℝ) ^ (-((n : ℝ) - (dnum : ℝ) / (n : ℝ))) * (p : ℝ))

/-- Lemma 7.4 (Bohr set doubling bound). -/
def claim_9 : Prop :=
  ∀ (ε₀ : ℝ), 0 < ε₀ → ε₀ < 25 →
  ∀ (ε₁ : ℝ), 0 < ε₁ →
  ∃ (ε₂_max : ℝ), 0 < ε₂_max ∧
  ∀ (ε₂ : ℝ), 0 < ε₂ → ε₂ < ε₂_max →
  ∃ (C : ℝ), 0 < C ∧
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (dnum : ℕ), n ≤ dnum → dnum ≤ n * n →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p),
    V ∈ combGrassmannian n p dnum →
    isExceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
    let A := bohrSet (spectrum a ε₂)
    C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - (dnum : ℝ) / (n : ℝ)) ≤ (A.card : ℝ) ∧
    (A.card : ℝ) ≤ ((A + A).card : ℝ) ∧
    ((A + A).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - (dnum : ℝ) / (n : ℝ))

/-- Lemma 9.3 (Symmetric progression inside symmetric proper progression, as printed). -/
def claim_10 : Prop :=
  ∃ C₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (d : ℕ), 1 ≤ d →
    ∀ (N : Fin d → ℕ) (v : Fin d → G),
      (∀ j : Fin d, 1 ≤ N j) → (∀ j : Fin d, v j ≠ 0) →
      let P := symProg N v
      (∀ g : G, g ≠ 0 → ∀ k : ℕ, 0 < k →
        (k : ℝ) < (d : ℝ) ^ (C₀ * (d : ℝ) ^ 3) * (P.card : ℝ) → k • g ≠ 0) →
      ∃ (r : ℕ) (_ : r ≤ d) (M : Fin r → ℕ) (w : Fin r → G),
        isProperSymProg M w ∧ P ⊆ symProg M w ∧
        ((symProg M w).card : ℝ) ≤ (d : ℝ) ^ (C₀ * (d : ℝ) ^ 3) * (P.card : ℝ)

/-! ### Part 1: Refutation of claim_10 (Lemma 9.3) -/

private lemma symBox_eq_piFinset {d : ℕ} (N : Fin d → ℕ) :
    symBox N = Fintype.piFinset (fun j => Finset.Icc (-((N j / 2 : ℕ) : ℤ)) ((N j / 2 : ℕ) : ℤ)) := by
  ext m
  simp only [symBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩ j
    have h1 := (h j).1
    have h2 := (h j).2
    have hq' : N j ≤ (N j / 2 : ℕ) * 2 + 1 := by omega
    have hqr : (N j : ℝ) ≤ ((N j / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast hq'
    have hlo : -((N j / 2 : ℕ) : ℤ) ≤ m j := by
      by_contra hlt
      push Not at hlt
      have hle : m j ≤ -((N j / 2 : ℕ) : ℤ) - 1 := by omega
      have hler : (m j : ℝ) ≤ -((N j / 2 : ℕ) : ℝ) - 1 := by
        have h' := (Int.cast_le (R := ℝ)).mpr hle
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at h'
        exact h'
      linarith
    have hhi : m j ≤ ((N j / 2 : ℕ) : ℤ) := by
      by_contra hlt
      push Not at hlt
      have hge : ((N j / 2 : ℕ) : ℤ) + 1 ≤ m j := by omega
      have hger : ((N j / 2 : ℕ) : ℝ) + 1 ≤ (m j : ℝ) := by
        have h' := (Int.cast_le (R := ℝ)).mpr hge
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at h'
        exact h'
      linarith
    exact ⟨hlo, hhi⟩
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hj := h j
      have hq : N j / 2 ≤ N j := Nat.div_le_self (N j) 2
      omega
    · have hj := h j
      have hq : (N j / 2 : ℕ) * 2 ≤ N j := Nat.div_mul_le_self (N j) 2
      have hqr : ((N j / 2 : ℕ) : ℝ) * 2 ≤ (N j : ℝ) := by exact_mod_cast hq
      have hlo : -((N j / 2 : ℕ) : ℝ) ≤ (m j : ℝ) := by
        have h' := (Int.cast_le (R := ℝ)).mpr hj.1
        simp only [Int.cast_neg, Int.cast_natCast] at h'
        exact h'
      have hhi : (m j : ℝ) ≤ ((N j / 2 : ℕ) : ℝ) := by
        have h' := (Int.cast_le (R := ℝ)).mpr hj.2
        simp only [Int.cast_natCast] at h'
        exact h'
      constructor <;> linarith

private lemma odd_card_symBox {d : ℕ} (N : Fin d → ℕ) : Odd (symBox N).card := by
  rw [symBox_eq_piFinset, Fintype.card_piFinset]
  have hodd : ∀ j : Fin d, Odd (Finset.Icc (-((N j / 2 : ℕ) : ℤ)) ((N j / 2 : ℕ) : ℤ)).card := by
    intro j
    rw [Int.card_Icc]
    have hsub : ((N j / 2 : ℕ) : ℤ) + 1 - -((N j / 2 : ℕ) : ℤ) =
        ((2 * (N j / 2) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub, Int.toNat_natCast]
    exact ⟨N j / 2, rfl⟩
  induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact (hodd a).mul ih

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  rcases h with ⟨C₀, hC₀⟩
  have hinst := hC₀ (ZMod 2) 1 (le_refl 1) (fun _ => 2) (fun _ => (1 : ZMod 2))
    (fun _ => by decide) (fun _ => by decide)
  have hP : symProg (fun _ : Fin 1 => 2) (fun _ : Fin 1 => (1 : ZMod 2)) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, symProg, Finset.mem_image]
    fin_cases x
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · rw [symBox_eq_piFinset]
        simp
      · simp [linComb]; rfl
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · rw [symBox_eq_piFinset]
        simp
      · simp [linComb]; rfl
  have hPcard : (symProg (fun _ : Fin 1 => 2) (fun _ : Fin 1 => (1 : ZMod 2))).card = 2 := by
    rw [hP]
    decide
  have hord : ∀ g : ZMod 2, g ≠ 0 → ∀ k : ℕ, 0 < k →
      (k : ℝ) < ((1 : ℕ) : ℝ) ^ (C₀ * ((1 : ℕ) : ℝ) ^ 3) *
        ((symProg (fun _ : Fin 1 => 2) (fun _ : Fin 1 => (1 : ZMod 2))).card : ℝ) →
      k • g ≠ 0 := by
    intro g hg k hk hlt
    rw [hPcard] at hlt
    norm_num at hlt
    have hk1 : k = 1 := by
      have hk2 : (k : ℝ) < ((2 : ℕ) : ℝ) := by simpa using hlt
      have : k < 2 := Nat.cast_lt.mp hk2
      omega
    subst hk1
    simpa using hg
  rcases hinst hord with ⟨r, _, M, w, hprop, hsub, _⟩
  have hQuniv : symProg M w = Finset.univ :=
    Finset.eq_univ_of_forall fun x => hsub (by rw [hP]; exact Finset.mem_univ x)
  have hQcard : (symProg M w).card = 2 := by
    rw [hQuniv]
    decide
  have hboxcard : (symBox M).card = 2 := by
    rw [← hQcard, symProg, Finset.card_image_of_injOn hprop]
  have hodd : Odd (symBox M).card := odd_card_symBox M
  rw [hboxcard] at hodd
  exact (by decide : ¬ Odd 2) hodd

/-! ### Part 2: Proof of claim_7 (Lemma 7.1) -/

private lemma factor_f_le_g_rpow (θ μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) :
    Real.sqrt (1 / 2 + 1 / 2 * Real.cos θ) ≤ ((1 - μ) + μ * Real.cos θ) ^ (1 / (4 * μ)) := by
  set x : ℝ := (1 - Real.cos θ) / 2
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hx0 : 0 ≤ x := by simp only [x]; linarith
  have hx1 : x ≤ 1 := by simp only [x]; linarith
  have h1mx : 1 / 2 + 1 / 2 * Real.cos θ = 1 - x := by simp only [x]; ring
  have h1m2 : (1 - μ) + μ * Real.cos θ = 1 - 2 * μ * x := by simp only [x]; ring
  rw [h1mx, h1m2]
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have hbernoulli : (1 - x) ^ (2 * μ) ≤ 1 - 2 * μ * x := by
    have hw := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 2 * μ by linarith) (show 0 ≤ 1 - 2 * μ by linarith)
      h1mx_nn (show (0 : ℝ) ≤ 1 by norm_num) (by ring)
    simp only [Real.one_rpow, mul_one] at hw
    linarith
  have hpow : ((1 - x) ^ (2 * μ)) ^ (1 / (4 * μ)) ≤ (1 - 2 * μ * x) ^ (1 / (4 * μ)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg h1mx_nn _) hbernoulli (by positivity)
  rw [← Real.rpow_mul h1mx_nn] at hpow
  have hexp : 2 * μ * (1 / (4 * μ)) = 1 / 2 := by
    field_simp
    ring
  rw [hexp, ← Real.sqrt_eq_rpow] at hpow
  exact hpow

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem prove_claim_7 : claim_7 := by
  intro n p _ a μ hμ0 hμ1 ξ
  unfold specF specG
  have hg_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (1 - μ) + μ * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) := by
    intro j _
    have := Real.neg_one_le_cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith
  rw [prod_rpow_nonneg _ _ _ hg_nn]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    exact Real.sqrt_nonneg _
  · intro j _
    exact factor_f_le_g_rpow _ μ hμ0 hμ1

/-! ### Part 3: Proof of claim_6 (Lemma 6.4 - Ruzsa sum set estimates) -/

private lemma iterSum_empty {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (hk : 1 ≤ k) :
    iterSum (∅ : Finset G) k = ∅ := by
  cases k with
  | zero => omega
  | succ k' => simp [iterSum]

private lemma iterSum_one {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    iterSum A 1 = A := by
  ext x
  simp [iterSum, Finset.mem_add]

private lemma iterSum_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (k l : ℕ) : iterSum A (k + l) = iterSum A k + iterSum A l := by
  induction l with
  | zero =>
    ext x
    simp [iterSum, Finset.mem_add]
  | succ l ih =>
    rw [← Nat.add_assoc, iterSum, ih, iterSum, add_assoc]

private lemma card_iterSum_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (l : ℕ) (hl : 1 ≤ l) :
    (iterSum X l).card ≤ Nat.choose (X.card + l - 1) l := by
  by_cases hX : X = ∅
  · subst hX
    rw [iterSum_empty l hl]
    simp
  · let f : Sym X l → G := fun s => (s.1.map Subtype.val).sum
    have hsub : iterSum X l ⊆ (Finset.univ : Finset (Sym X l)).image f := by
      clear hX
      induction l with
      | zero => omega
      | succ l ih =>
        intro z hz
        cases l with
        | zero =>
          rw [iterSum_one] at hz
          rw [Finset.mem_image]
          refine ⟨Sym.cons ⟨z, hz⟩ Sym.nil, Finset.mem_univ _, ?_⟩
          change ((⟨z, hz⟩ ::ₘ (0 : Multiset X)).map Subtype.val).sum = z
          simp
        | succ l' =>
          rw [iterSum] at hz
          rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
          have hu' := ih (by omega) hu
          rw [Finset.mem_image] at hu'
          rcases hu' with ⟨s, _, rfl⟩
          rw [Finset.mem_image]
          refine ⟨Sym.cons ⟨v, hv⟩ s, Finset.mem_univ _, ?_⟩
          change ((⟨v, hv⟩ ::ₘ s.1).map Subtype.val).sum = (s.1.map Subtype.val).sum + v
          simp [add_comm]
    calc
      (iterSum X l).card ≤ ((Finset.univ : Finset (Sym X l)).image f).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Sym X l)).card := Finset.card_image_le
      _ = Fintype.card (Sym X l) := Finset.card_univ
      _ = Nat.multichoose (Fintype.card X) l := by rw [Sym.card_sym_eq_multichoose]
      _ = Nat.choose (X.card + l - 1) l := by
        rw [Fintype.card_coe, Nat.multichoose_eq]

private lemma realChoose_nat_eq (n m : ℕ) :
    realChoose (n : ℝ) m = (Nat.choose n m : ℝ) := by
  unfold realChoose
  have hdesc : ∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ)) = (Nat.descFactorial n m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases h : m ≤ n
      · push_cast [Nat.cast_sub h]
        ring
      · push Not at h
        have h0 : Nat.descFactorial n m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
        rw [h0]
        simp
  rw [hdesc, Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : Nat.factorial m ∣ Nat.descFactorial n m := Nat.factorial_dvd_descFactorial n m
  rw [Nat.cast_div hdvd (by positivity)]

private lemma realChoose_mono {x y : ℝ} {m : ℕ} (hxy : x ≤ y)
    (hx : (m : ℝ) - 1 ≤ x) : realChoose x m ≤ realChoose y m := by
  unfold realChoose
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    have hi' : (i : ℝ) ≤ (m : ℝ) - 1 := by
      have : i + 1 ≤ m := Finset.mem_range.mp hi
      have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    linarith
  · intro i _
    linarith

theorem prove_claim_6 : claim_6 := by
  classical
  intro G _ _ A C hC hsym h4A k hk
  by_cases hA : A = ∅
  · subst hA
    rw [iterSum_empty k (by omega)]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    exact le_refl 0
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    let validSets : Finset (Finset G) :=
      (iterSum A 3).powerset.filter (fun X =>
        (X : Set G).PairwiseDisjoint (fun x => x +ᵥ A))
    have hne_valid : validSets.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
      simp
    rcases Finset.exists_max_image validSets Finset.card hne_valid with ⟨X, hXmem, hXmax⟩
    have hXsub : X ⊆ iterSum A 3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hXmem).1
    have hXdisj : (X : Set G).PairwiseDisjoint (fun x => x +ᵥ A) :=
      (Finset.mem_filter.mp hXmem).2
    have hbiU_sub : X.biUnion (fun x => x +ᵥ A) ⊆ iterSum A 4 := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzx⟩
      rcases Finset.mem_vadd_finset.mp hzx with ⟨a, ha, rfl⟩
      have hx3 : x ∈ iterSum A 3 := hXsub hx
      rw [iterSum]
      exact Finset.mem_add.mpr ⟨x, hx3, a, ha, rfl⟩
    have hXcard_mul : (X.card : ℝ) * (A.card : ℝ) ≤ C * (A.card : ℝ) := by
      have h1 : X.card * A.card = (X.biUnion (fun x => x +ᵥ A)).card := by
        rw [Finset.card_biUnion hXdisj]
        simp [Finset.card_vadd_finset]
      have h2 : (X.biUnion (fun x => x +ᵥ A)).card ≤ (iterSum A 4).card :=
        Finset.card_le_card hbiU_sub
      have h12 : (X.card : ℝ) * (A.card : ℝ) ≤ ((iterSum A 4).card : ℝ) := by
        exact_mod_cast (h1.trans_le h2)
      exact h12.trans h4A
    have hXleC : (X.card : ℝ) ≤ C := le_of_mul_le_mul_right hXcard_mul hApos
    have hcover : iterSum A 3 ⊆ iterSum A 2 + X := by
      intro ξ hξ
      have hex : ∃ η ∈ X, ¬ Disjoint (η +ᵥ A) (ξ +ᵥ A) := by
        by_contra hnone
        push Not at hnone
        by_cases hξX : ξ ∈ X
        · have hdisj_self := hnone ξ hξX
          rcases hAne with ⟨a0, ha0⟩
          have hmem : ξ +ᵥ a0 ∈ ξ +ᵥ A := Finset.vadd_mem_vadd_finset ha0
          exact Finset.disjoint_left.mp hdisj_self hmem hmem
        · have hX'mem : insert ξ X ∈ validSets := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hξ hXsub), ?_⟩
            rw [Finset.coe_insert]
            refine hXdisj.insert fun η hη _ => ?_
            exact (hnone η hη).symm
          have hle := hXmax (insert ξ X) hX'mem
          rw [Finset.card_insert_of_notMem hξX] at hle
          omega
      rcases hex with ⟨η, hη, hndisj⟩
      rcases Finset.not_disjoint_iff.mp hndisj with ⟨z, hz1, hz2⟩
      rcases Finset.mem_vadd_finset.mp hz1 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_vadd_finset.mp hz2 with ⟨a2, ha2, heq⟩
      have hneg_a2 : -a2 ∈ A := by
        rw [← hsym]
        exact Finset.mem_neg.mpr ⟨a2, ha2, rfl⟩
      have h2A : a1 + (-a2) ∈ iterSum A 2 := by
        rw [iterSum, iterSum_one]
        exact Finset.mem_add.mpr ⟨a1, ha1, -a2, hneg_a2, rfl⟩
      refine Finset.mem_add.mpr ⟨a1 + (-a2), h2A, η, hη, ?_⟩
      change (a1 + -a2) + η = ξ
      have heq' : ξ + a2 = η + a1 := by simpa [vadd_eq_add, add_comm] using heq
      have hsub := congrArg (fun t => t - a2) heq'
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub.symm
    have hiter : ∀ m : ℕ, 2 ≤ m → iterSum A m ⊆ iterSum A 2 + iterSum X (m - 2) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : m = 1
        · subst hm2
          intro z hz
          exact Finset.mem_add.mpr ⟨z, hz, 0, by simp [iterSum], add_zero z⟩
        · have hmge2 : 2 ≤ m := by omega
          have hsub1 := ih hmge2
          have hstep1 : iterSum A (m + 1) ⊆ (iterSum A 2 + iterSum X (m - 2)) + A := by
            rw [iterSum]
            exact Finset.add_subset_add_right hsub1
          have hstep2 : (iterSum A 2 + iterSum X (m - 2)) + A = iterSum A 3 + iterSum X (m - 2) := by
            change (iterSum A 2 + iterSum X (m - 2)) + A = (iterSum A 2 + A) + iterSum X (m - 2)
            rw [add_right_comm]
          have hstep3 : iterSum A 3 + iterSum X (m - 2) ⊆ (iterSum A 2 + X) + iterSum X (m - 2) :=
            Finset.add_subset_add_right hcover
          have hstep4 : (iterSum A 2 + X) + iterSum X (m - 2) =
              iterSum A 2 + iterSum X (m + 1 - 2) := by
            have hidx : m + 1 - 2 = (m - 2) + 1 := by omega
            rw [hidx, show iterSum X ((m - 2) + 1) = iterSum X (m - 2) + X from rfl,
              add_assoc, add_comm X (iterSum X (m - 2))]
          exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4.le))
    have hksub := hiter k (by omega)
    have h2Ale4A : (iterSum A 2).card ≤ (iterSum A 4).card := by
      rcases hAne with ⟨a0, ha0⟩
      have hsub24 : (a0 + a0) +ᵥ iterSum A 2 ⊆ iterSum A 4 := by
        intro z hz
        rcases Finset.mem_vadd_finset.mp hz with ⟨u, hu, rfl⟩
        have h2a0 : a0 + a0 ∈ iterSum A 2 := by
          rw [iterSum, iterSum_one]
          exact Finset.mem_add.mpr ⟨a0, ha0, a0, ha0, rfl⟩
        have h4 : iterSum A 4 = iterSum A 2 + iterSum A 2 := iterSum_add A 2 2
        rw [h4]
        exact Finset.mem_add.mpr ⟨a0 + a0, h2a0, u, hu, rfl⟩
      calc
        (iterSum A 2).card = ((a0 + a0) +ᵥ iterSum A 2).card := (Finset.card_vadd_finset _ _).symm
        _ ≤ (iterSum A 4).card := Finset.card_le_card hsub24
    have h2AleCA : ((iterSum A 2).card : ℝ) ≤ C * (A.card : ℝ) :=
      (Nat.cast_le.mpr h2Ale4A).trans h4A
    have hcard_k : ((iterSum A k).card : ℝ) ≤
        ((iterSum A 2).card : ℝ) * ((iterSum X (k - 2)).card : ℝ) := by
      have hle1 : (iterSum A k).card ≤ (iterSum A 2 + iterSum X (k - 2)).card :=
        Finset.card_le_card hksub
      have hle2 : (iterSum A 2 + iterSum X (k - 2)).card ≤
          (iterSum A 2).card * (iterSum X (k - 2)).card := Finset.card_add_le
      exact_mod_cast hle1.trans hle2
    have hXchoose : ((iterSum X (k - 2)).card : ℝ) ≤ realChoose (C + (k : ℝ) - 3) (k - 2) := by
      have hc1 : (iterSum X (k - 2)).card ≤ Nat.choose (X.card + (k - 2) - 1) (k - 2) :=
        card_iterSum_le_choose X (k - 2) (by omega)
      have hc1r : ((iterSum X (k - 2)).card : ℝ) ≤
          realChoose ((X.card + (k - 2) - 1 : ℕ) : ℝ) (k - 2) := by
        rw [realChoose_nat_eq]
        exact_mod_cast hc1
      refine hc1r.trans (realChoose_mono ?_ ?_)
      · have hcast : ((X.card + (k - 2) - 1 : ℕ) : ℝ) = (X.card : ℝ) + (k : ℝ) - 3 := by
          have hk2 : 2 ≤ k := by omega
          have hge1 : 1 ≤ X.card + (k - 2) := by omega
          rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_sub hk2]
          push_cast
          ring
        rw [hcast]
        linarith
      · have hcast : ((X.card + (k - 2) - 1 : ℕ) : ℝ) = (X.card : ℝ) + ((k - 2 : ℕ) : ℝ) - 1 := by
          have hge1 : 1 ≤ X.card + (k - 2) := by omega
          rw [Nat.cast_sub hge1, Nat.cast_add]
          push_cast
          ring
        rw [hcast]
        have : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
        linarith
    calc
      ((iterSum A k).card : ℝ) ≤ ((iterSum A 2).card : ℝ) * ((iterSum X (k - 2)).card : ℝ) :=
        hcard_k
      _ ≤ (C * (A.card : ℝ)) * realChoose (C + (k : ℝ) - 3) (k - 2) :=
        mul_le_mul h2AleCA hXchoose (Nat.cast_nonneg _) (by positivity)
      _ = realChoose (C + (k : ℝ) - 3) (k - 2) * C * (A.card : ℝ) := by ring

/-! ### Part 4: Proof of claim_4 (Lemma 4.3 - Weighted Odlyzko lemma) -/

private lemma tritWeight_nonneg {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (t : Fin 3) :
    0 ≤ tritWeight μ t := by
  fin_cases t <;> simp only [tritWeight] <;> linarith

private lemma tritVecWeight_nonneg {n : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (y : Fin n → Fin 3) : 0 ≤ tritVecWeight μ y :=
  Finset.prod_nonneg fun i _ => tritWeight_nonneg hμ0 hμ1 (y i)

private lemma sum_tritWeight (μ : ℝ) : ∑ t : Fin 3, tritWeight μ t = 1 := by
  rw [Fin.sum_univ_three]
  simp only [tritWeight]
  ring

private lemma sum_tritVecWeight (n : ℕ) (μ : ℝ) : ∑ y : Fin n → Fin 3, tritVecWeight μ y = 1 := by
  unfold tritVecWeight
  rw [← Fintype.prod_sum]
  simp [sum_tritWeight]

private lemma sum_tritWeight_eq_val_le_prime {p : ℕ} [Fact p.Prime] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (c : ZMod p) :
    (∑ t : Fin 3, if tritVal p t = c then tritWeight μ t else 0) ≤ 1 - μ := by
  rw [Fin.sum_univ_three]
  change (if (0 : ZMod p) = c then 1 - μ else 0) +
    (if (1 : ZMod p) = c then μ / 2 else 0) +
    (if (-1 : ZMod p) = c then μ / 2 else 0) ≤ 1 - μ
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm10 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  by_cases h0 : (0 : ZMod p) = c
  · subst h0
    simp [h10, hm10]
  · rw [if_neg h0, zero_add]
    have hA : (if (1 : ZMod p) = c then μ / 2 else 0) ≤ μ / 2 := by split_ifs <;> linarith
    have hB : (if (-1 : ZMod p) = c then μ / 2 else 0) ≤ μ / 2 := by split_ifs <;> linarith
    linarith

private lemma exists_coord_basis {n p d : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hd : Module.finrank (ZMod p) W = d) :
    ∃ S : Finset (Fin n), S.card = d ∧
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, (∀ i ∈ S, w₁ i = w₂ i) → w₁ = w₂ := by
  classical
  let φ : Fin n → Module.Dual (ZMod p) W := fun i => (LinearMap.proj i).comp W.subtype
  have hspan_top : Submodule.span (ZMod p) (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.injective_subtype)
    let F : Module.Dual (ZMod p) (Fin n → ZMod p) := f.comp g
    have hF : f = ∑ i : Fin n, F (Pi.single i 1) • φ i := by
      ext ⟨w, hw⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, φ,
        LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, F]
      have hwg : g w = ⟨w, hw⟩ := by
        have := congrArg (fun T => T ⟨w, hw⟩) hg
        simpa using this
      calc
        f ⟨w, hw⟩ = f (g w) := by rw [hwg]
        _ = f (g (∑ i : Fin n, w i • Pi.single i (1 : ZMod p))) := by
          congr 2; ext j; simp [Finset.sum_apply, Pi.single_apply]
        _ = ∑ i : Fin n, w i * f (g (Pi.single i 1)) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, smul_eq_mul]
        _ = ∑ i : Fin n, f (g (Pi.single i 1)) * w i := by
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hF]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, hIsub, hIspan, hIli⟩ := exists_linearIndependent (ZMod p) (Set.range φ)
  have hIspan_top : Submodule.span (ZMod p) I = ⊤ := by
    rw [hIspan, hspan_top]
  let b : Module.Basis I (ZMod p) (Module.Dual (ZMod p) W) :=
    Module.Basis.mk hIli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hIspan_top])
  haveI : Finite (Module.Dual (ZMod p) W) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Fintype I := Fintype.ofFinite I
  have hIcard : Fintype.card I = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Subspace.dual_finrank_eq, hd] at h1
    exact h1.symm
  choose idx hidx using fun x : I => hIsub x.2
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let S : Finset (Fin n) := Finset.univ.image idx
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hIcard]
  refine ⟨S, hScard, fun w₁ hw₁ w₂ hw₂ heq => ?_⟩
  have hI_sub_phiS : I ⊆ φ '' (S : Set (Fin n)) := by
    intro f hf
    refine ⟨idx ⟨f, hf⟩, ?_, hidx ⟨f, hf⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem idx (Finset.mem_univ _))
  have hspan_phiS : Submodule.span (ZMod p) (φ '' (S : Set (Fin n))) = ⊤ := by
    rw [eq_top_iff, ← hIspan_top]
    exact Submodule.span_mono hI_sub_phiS
  let v : W := ⟨w₁ - w₂, W.sub_mem hw₁ hw₂⟩
  have hkill : ∀ f ∈ Submodule.span (ZMod p) (φ '' (S : Set (Fin n))), f v = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, hi, rfl⟩
      simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, v,
        Pi.sub_apply]
      exact sub_eq_zero.mpr (heq i (Finset.mem_coe.mp hi))
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  ext j
  have hmem : φ j ∈ Submodule.span (ZMod p) (φ '' (S : Set (Fin n))) := by
    rw [hspan_phiS]; trivial
  have hvj := hkill (φ j) hmem
  simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, v,
    Pi.sub_apply] at hvj
  exact sub_eq_zero.mp hvj

theorem prove_claim_4 : claim_4 := by
  intro n d hdn p _ _ μ hμ0 hμ1 W hd
  classical
  obtain ⟨S, hScard, hSuniq⟩ := exists_coord_basis W hd
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin 3)
  have hprob_eq : probYIn n p μ W =
      ∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
        (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) *
        ∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          if tritVec (e.symm (y₁, y₂)) ∈ W
          then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
          else 0 := by
    unfold probYIn
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have hprod : tritVecWeight μ (e.symm (y₁, y₂)) =
        (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) *
        (∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)) := by
      unfold tritVecWeight
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => i ∈ S)]
      congr 1
      · convert Fintype.prod_congr
            (fun i : {i : Fin n // i ∈ S} => tritWeight μ (e.symm (y₁, y₂) i.1))
            (fun i : {i : Fin n // i ∈ S} => tritWeight μ (y₁ i)) fun i => by
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
      · convert Fintype.prod_congr
            (fun j : {i : Fin n // i ∉ S} => tritWeight μ (e.symm (y₁, y₂) j.1))
            (fun j : {i : Fin n // i ∉ S} => tritWeight μ (y₂ j)) fun j => by
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
    split_ifs <;> simp [hprod]
  rw [hprob_eq]
  have hcard_compl : Fintype.card {i : Fin n // i ∉ S} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  have hinner : ∀ y₁ : {i : Fin n // i ∈ S} → Fin 3,
      (∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
        if tritVec (e.symm (y₁, y₂)) ∈ W
        then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
        else 0) ≤ (1 - μ) ^ (n - d) := by
    intro y₁
    by_cases hex : ∃ w ∈ W, ∀ i : {i : Fin n // i ∈ S}, w i.1 = tritVal p (y₁ i)
    · rcases hex with ⟨w, hw, hwS⟩
      have hiff : ∀ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          tritVec (e.symm (y₁, y₂)) ∈ W ↔
          ∀ j : {i : Fin n // i ∉ S}, tritVal p (y₂ j) = w j.1 := by
        intro y₂
        constructor
        · intro hmem j
          have heqS : ∀ i ∈ S, tritVec (e.symm (y₁, y₂)) i = w i := by
            intro i hi
            have hi' : e.symm (y₁, y₂) i = y₁ ⟨i, hi⟩ := by
              simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
            simp only [tritVec, hi', hwS ⟨i, hi⟩]
          have hvec := hSuniq _ hmem _ hw heqS
          have hj' : e.symm (y₁, y₂) j.1 = y₂ j := by
            simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
          have := congrFun hvec j.1
          simpa [tritVec, hj'] using this
        · intro hmatch
          have hvec : tritVec (e.symm (y₁, y₂)) = w := by
            ext k
            by_cases hk : k ∈ S
            · have hk' : e.symm (y₁, y₂) k = y₁ ⟨k, hk⟩ := by
                simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
              simp only [tritVec, hk', hwS ⟨k, hk⟩]
            · have hk' : e.symm (y₁, y₂) k = y₂ ⟨k, hk⟩ := by
                simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
              simp only [tritVec, hk', hmatch ⟨k, hk⟩]
          rw [hvec]
          exact hw
      have hrew : (∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          if tritVec (e.symm (y₁, y₂)) ∈ W
          then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
          else 0) =
          ∏ j : {i : Fin n // i ∉ S},
            ∑ t : Fin 3, if tritVal p t = w j.1 then tritWeight μ t else 0 := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        by_cases hall : ∀ j : {i : Fin n // i ∉ S}, tritVal p (y₂ j) = w j.1
        · rw [if_pos ((hiff y₂).mpr hall)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [if_pos (hall j)]
        · rw [if_neg (fun h => hall ((hiff y₂).mp h))]
          push Not at hall
          rcases hall with ⟨j₀, hj₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
      rw [hrew]
      calc
        (∏ j : {i : Fin n // i ∉ S},
            ∑ t : Fin 3, if tritVal p t = w j.1 then tritWeight μ t else 0)
          ≤ ∏ _j : {i : Fin n // i ∉ S}, (1 - μ) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro j _
            exact Finset.sum_nonneg fun t _ => by
              split_ifs
              · exact tritWeight_nonneg hμ0 hμ1 t
              · exact le_refl 0
          · intro j _
            exact sum_tritWeight_eq_val_le_prime hμ0 hμ1 (w j.1)
        _ = (1 - μ) ^ (n - d) := by
          rw [Finset.prod_const, Finset.card_univ, hcard_compl]
    · have hzero : ∀ y₂ : {i : Fin n // i ∉ S} → Fin 3, tritVec (e.symm (y₁, y₂)) ∉ W := by
        intro y₂ hmem
        apply hex
        refine ⟨tritVec (e.symm (y₁, y₂)), hmem, fun i => ?_⟩
        have hi' : e.symm (y₁, y₂) i.1 = y₁ i := by
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
        simp [tritVec, hi']
      have hsum0 : (∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
          if tritVec (e.symm (y₁, y₂)) ∈ W
          then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun y₂ _ => ?_
        simp [hzero y₂]
      rw [hsum0]
      exact pow_nonneg (by linarith) _
  calc
    (∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
      (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) *
      ∑ y₂ : {i : Fin n // i ∉ S} → Fin 3,
        if tritVec (e.symm (y₁, y₂)) ∈ W
        then ∏ j : {i : Fin n // i ∉ S}, tritWeight μ (y₂ j)
        else 0)
      ≤ ∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
        (∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) * (1 - μ) ^ (n - d) := by
      refine Finset.sum_le_sum fun y₁ _ => ?_
      exact mul_le_mul_of_nonneg_left (hinner y₁)
        (Finset.prod_nonneg fun i _ => tritWeight_nonneg hμ0 hμ1 (y₁ i))
    _ = (∑ y₁ : {i : Fin n // i ∈ S} → Fin 3,
        ∏ i : {i : Fin n // i ∈ S}, tritWeight μ (y₁ i)) * (1 - μ) ^ (n - d) := by
      rw [← Finset.sum_mul]
    _ = (1 - μ) ^ (n - d) := by
      rw [← Fintype.prod_sum]
      simp [sum_tritWeight]

/-! ### Part 5: Proof of claim_2 (Lemma 2.3 - Small combinatorial dimension estimate) -/

private lemma two_lt_p_of_combGrassmannian {n p k : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hp : (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ))
    {V : Submodule (ZMod p) (Fin n → ZMod p)} (hV : V ∈ combGrassmannian n p k) :
    2 ≤ n ∧ 2 < p := by
  classical
  have hV' := mem_combGrassmannian.mp hV
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hfr : Module.finrank (ZMod p) V = 0 := by simpa using hV'.1.1
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hfr
    have hfilt : (pmCube 1 p).filter (· ∈ V) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hmem
      rw [hVbot, Submodule.mem_bot] at hmem
      have hx0 : x 0 = 0 := congrFun hmem 0
      have hcube : x 0 = 1 ∨ x 0 = -1 := (Finset.mem_filter.mp hx).2 0
      rcases hcube with h1 | h1
      · exact one_ne_zero (h1.symm.trans hx0)
      · exact (neg_ne_zero.mpr one_ne_zero) (h1.symm.trans hx0)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / (1 : ℝ) - 1 / (1 : ℝ)) := by positivity
    have hlt0 := hV'.2.1
    rw [hfilt, Finset.card_empty, Nat.cast_zero] at hlt0
    linarith
  have hp2 : 2 < p := by
    have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (n : ℝ) ^ (1 : ℝ) := by simpa using h1
        _ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) h2
    have hltp : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hge2 hp
    exact_mod_cast hltp
  exact ⟨hn2, hp2⟩

private lemma one_ne_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (1 : ZMod p) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have := congrArg (· + (1 : ZMod p)) h
    simpa [one_add_one_eq_two] using this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma signVec_injective {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Function.Injective (signVec (n := n) (p := p)) := by
  intro b₁ b₂ h
  ext i
  have hi := congrFun h i
  simp only [signVec] at hi
  have hne := one_ne_neg_one_zmod hp2
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢
  · exact absurd hi.symm hne
  · exact absurd hi hne

open Classical in
private lemma probXIn_eq_card_cube_div {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    probXIn n p V = (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n := by
  unfold probXIn
  congr 1
  congr 1
  symm
  have himg : ((Finset.univ : Finset (Fin n → Bool)).filter (fun b => signVec b ∈ V)).image
      (signVec (n := n) (p := p)) = (pmCube n p).filter (· ∈ V) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pmCube]
    constructor
    · rintro ⟨b, hbV, rfl⟩
      exact ⟨fun i => by cases h : b i <;> simp [signVec, h], hbV⟩
    · rintro ⟨hcube, hxV⟩
      have hseq : signVec (p := p) (fun i => decide (x i = 1)) = x := by
        ext i
        rcases hcube i with h1 | h1
        · simp [signVec, h1]
        · simp [signVec, h1, (one_ne_neg_one_zmod hp2).symm]
      refine ⟨fun i => decide (x i = 1), ?_, hseq⟩
      rwa [hseq]
  rw [← himg, Finset.card_image_of_injective _ (signVec_injective hp2)]

private lemma exists_omit_span {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1)
    (X : Fin n → Fin n → ZMod p) (hspan : Submodule.span (ZMod p) (Set.range X) = V) :
    ∃ i : Fin n, Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} => X j.1)) = V := by
  classical
  have hmem : ∀ j : Fin n, X j ∈ V := fun j => by
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Xv : Fin n → V := fun j => ⟨X j, hmem j⟩
  have hspanV : Submodule.span (ZMod p) (Set.range Xv) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert hspan using 2
    ext x
    simp [Xv]
  obtain ⟨I, hIsub, hIspan, hIli⟩ := exists_linearIndependent (ZMod p) (Set.range Xv)
  have hIspan_top : Submodule.span (ZMod p) I = ⊤ := by rw [hIspan, hspanV]
  let b : Module.Basis I (ZMod p) V :=
    Module.Basis.mk hIli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hIspan_top])
  have hIcard : Fintype.card I = n - 1 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [hdim] at h1
    exact h1.symm
  choose idx hidx using fun x : I => hIsub x.2
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let S : Finset (Fin n) := Finset.univ.image idx
  have hScard : S.card = n - 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hIcard]
  have hSlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [hScard, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hmem j.1
  · intro x hx
    have hx' : (⟨x, hx⟩ : V) ∈ Submodule.span (ZMod p) I := by rw [hIspan_top]; trivial
    have hmap : x ∈ Submodule.map V.subtype (Submodule.span (ZMod p) I) := ⟨⟨x, hx⟩, hx', rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨u, huI, rfl⟩
    have hidx_mem : idx ⟨u, huI⟩ ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ _)
    have hne : idx ⟨u, huI⟩ ≠ i := fun heq => hiS (heq ▸ hidx_mem)
    refine ⟨⟨idx ⟨u, huI⟩, hne⟩, ?_⟩
    have := congrArg Subtype.val (hidx ⟨u, huI⟩)
    simpa [Xv] using this

open Classical in
private noncomputable def probOmitSpan (n p : ℕ) [Fact p.Prime] (i : Fin n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
    Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
    (2 : ℝ) ^ (n * (n - 1))

private lemma probAV_le_sum_omit {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1) :
    probAV n p V ≤ (∑ i : Fin n, probOmitSpan n p i V) * probXIn n p V := by
  classical
  unfold probAV probOmitSpan probXIn
  rw [Finset.sum_mul]
  have hpow : (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ n := by
    rw [← pow_add]
    congr 1
    have : n * (n - 1) + n = n * ((n - 1) + 1) := by ring
    rw [this, Nat.sub_add_cancel hn]
  have hsub : Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V) ⊆
      Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} =>
          (signVec (X j.1) : Fin n → ZMod p))) = V ∧ signVec (X i) ∈ V)) := by
    intro X hX
    have hsp : Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V :=
      (Finset.mem_filter.mp hX).2
    obtain ⟨i, hi⟩ := exists_omit_span hn V hdim (fun j => signVec (X j)) hsp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hi, ?_⟩⟩
    rw [← hsp]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hcard_i : ∀ i : Fin n,
      (Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} =>
          (signVec (X j.1) : Fin n → ZMod p))) = V ∧ signVec (X i) ∈ V)).card =
      (Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card *
      (Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card := by
    intro i
    let e := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ≠ i) (fun _ => Fin n → Bool)
    let e2 : ({j : Fin n // ¬ j ≠ i} → Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun f => f ⟨i, not_not.mpr rfl⟩
        invFun := fun b _ => b
        left_inv := fun f => by ext ⟨j, hj⟩ k; have : j = i := not_not.mp hj; subst this; rfl
        right_inv := fun b => rfl }
    let E := e.trans (Equiv.prodCongr (Equiv.refl _) e2)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun X _ => E X) ?_ ?_ ?_
    · intro X hX
      rcases (Finset.mem_filter.mp hX).2 with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · intro X₁ _ X₂ _ hEq
      exact E.injective hEq
    · rintro ⟨X', b⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      refine ⟨E.symm (X', b), ?_, E.apply_symm_apply _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hpart : (fun j : {j : Fin n // j ≠ i} => (signVec (E.symm (X', b) j.1) : Fin n → ZMod p)) =
            (fun j => (signVec (X' j) : Fin n → ZMod p)) := by
          ext j k
          simp [E, e, signVec, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
        rw [hpart]
        exact (Finset.mem_filter.mp h1).2
      · have hpart : E.symm (X', b) i = b := by
          ext k
          simp [E, e, e2, Equiv.piEquivPiSubtypeProd_symm_apply]
        simpa [hpart] using (Finset.mem_filter.mp h2).2
  have hle_card : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V)).card : ℝ) ≤
      ∑ i : Fin n,
        ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
        ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1r : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V)).card : ℝ) ≤
        ∑ i : Fin n, ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun j : {j : Fin n // j ≠ i} =>
            (signVec (X j.1) : Fin n → ZMod p))) = V ∧ signVec (X i) ∈ V)).card : ℝ) := by
      exact_mod_cast h1
    refine h1r.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact_mod_cast hcard_i i
  rw [hpow]
  calc
    ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X j) : Fin n → ZMod p))) = V)).card : ℝ) /
      ((2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ n)
      ≤ (∑ i : Fin n,
          ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
            Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
          ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ)) /
        ((2 : ℝ) ^ (n * (n - 1)) * (2 : ℝ) ^ n) :=
      div_le_div_of_nonneg_right hle_card (by positivity)
    _ = ∑ i : Fin n,
          ((Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
            Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
          (2 : ℝ) ^ (n * (n - 1)) *
          (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring

private lemma sum_probOmitSpan_le_one {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (i : Fin n)
    (𝒮 : Finset (Submodule (ZMod p) (Fin n → ZMod p))) :
    ∑ V ∈ 𝒮, probOmitSpan n p i V ≤ 1 := by
  classical
  unfold probOmitSpan
  rw [← Finset.sum_div, div_le_one (by positivity)]
  have hdisj : (𝒮 : Set (Submodule (ZMod p) (Fin n → ZMod p))).PairwiseDisjoint
      (fun V => Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)) := by
    intro V₁ _ V₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X' h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard : (∑ V ∈ 𝒮, (Finset.univ.filter (fun X' : {j : Fin n // j ≠ i} → Fin n → Bool =>
      Submodule.span (ZMod p) (Set.range (fun j => (signVec (X' j) : Fin n → ZMod p))) = V)).card) ≤
      Fintype.card ({j : Fin n // j ≠ i} → Fin n → Bool) := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hfcard : Fintype.card ({j : Fin n // j ≠ i} → Fin n → Bool) = 2 ^ (n * (n - 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsub : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hsub, ← pow_mul]
  rw [hfcard] at hcard
  exact_mod_cast hcard

private lemma combGrassmannian_disjoint {n p k₁ k₂ : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hne : k₁ ≠ k₂) :
    Disjoint (combGrassmannian n p k₁) (combGrassmannian n p k₂) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  have h1' := (mem_combGrassmannian.mp h1).2
  have h2' := (mem_combGrassmannian.mp h2).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) - 1 := by
      have : k₁ + 1 ≤ k₂ := hlt
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast this
      linarith
    have hexp : (k₁ : ℝ) / (n : ℝ) ≤ (k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hle hn_pos.le
    have hpow : (2 : ℝ) ^ ((k₁ : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((k₂ : ℝ) / (n : ℝ) - 1 / (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    linarith
  · have hle : (k₂ : ℝ) ≤ (k₁ : ℝ) - 1 := by
      have : k₂ + 1 ≤ k₁ := hgt
      have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast this
      linarith
    have hexp : (k₂ : ℝ) / (n : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hle hn_pos.le
    have hpow : (2 : ℝ) ^ ((k₂ : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    linarith

theorem prove_claim_2 : claim_2 := by
  classical
  intro n hn p _ hp α hα0 hα1
  set K := (Finset.Icc n (n * n)).filter (fun (k : ℕ) => (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ α ^ n)
  have hstep : ∀ k ∈ K, ∀ V ∈ combGrassmannian n p k,
      probAV n p V ≤ (∑ i : Fin n, probOmitSpan n p i V) * α ^ n := by
    intro k hk V hV
    have h2 := two_lt_p_of_combGrassmannian hn hp hV
    have hV' := mem_combGrassmannian.mp hV
    have hprobX : probXIn n p V ≤ α ^ n := by
      rw [probXIn_eq_card_cube_div h2.2]
      have hdiv : (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n ≤
          (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hV'.2.2 (by positivity)
      have hrpow : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n =
          (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      rw [hrpow] at hdiv
      exact hdiv.trans (Finset.mem_filter.mp hk).2
    have hsum_nn : 0 ≤ ∑ i : Fin n, probOmitSpan n p i V :=
      Finset.sum_nonneg fun i _ => by unfold probOmitSpan; positivity
    exact (probAV_le_sum_omit hn V hV'.1.1).trans (mul_le_mul_of_nonneg_left hprobX hsum_nn)
  have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k => combGrassmannian n p k) :=
    fun k₁ _ k₂ _ hne => combGrassmannian_disjoint hn hne
  calc
    ∑ k ∈ K, ∑ V ∈ combGrassmannian n p k, probAV n p V
      ≤ ∑ k ∈ K, ∑ V ∈ combGrassmannian n p k, (∑ i : Fin n, probOmitSpan n p i V) * α ^ n :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun V hV => hstep k hk V hV
    _ = (∑ V ∈ K.biUnion (fun k => combGrassmannian n p k), ∑ i : Fin n, probOmitSpan n p i V) * α ^ n := by
        rw [Finset.sum_biUnion hdisj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = (∑ i : Fin n, ∑ V ∈ K.biUnion (fun k => combGrassmannian n p k), probOmitSpan n p i V) * α ^ n := by
        rw [Finset.sum_comm]
    _ ≤ (∑ _i : Fin n, (1 : ℝ)) * α ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0.le n)
        exact Finset.sum_le_sum fun i _ => sum_probOmitSpan_le_one hn i _
    _ = (n : ℝ) * α ^ n := by simp

/-! ### Part 6: Proof of claim_5 (Lemma 4.4) and claim_3 (Lemma 4.1) -/

private lemma linearIndependent_snoc_iff {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] {i : ℕ} (v : Fin i → E) (x : E) (hv : LinearIndependent K v) :
    LinearIndependent K (Fin.snoc v x) ↔ x ∉ Submodule.span K (Set.range v) := by
  constructor
  · intro hli hx
    rw [Fintype.linearIndependent_iff] at hli
    have hx' : x ∈ Submodule.span K (Set.range v) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    rcases hx' with ⟨c, hc⟩
    let g : Fin (i + 1) → K := Fin.snoc c (-1)
    have hsum : ∑ j : Fin (i + 1), g j • (Fin.snoc (α := fun _ => E) v x j) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [g, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
      rw [hc]
      abel
    have hlast := hli g hsum (Fin.last i)
    simp only [g, Fin.snoc_last] at hlast
    exact neg_ne_zero.mpr one_ne_zero hlast
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hglast : g (Fin.last i) = 0 := by
      by_contra hne
      have hx : x = ∑ k : Fin i, (-(g (Fin.last i))⁻¹ * g k.castSucc) • v k := by
        have h1 : g (Fin.last i) • x = -(∑ k : Fin i, g k.castSucc • v k) :=
          eq_neg_of_add_eq_zero_right hg
        have h2 := congrArg ((g (Fin.last i))⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, neg_mul, neg_smul]
      apply hnot
      rw [hx]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hglast, zero_smul, add_zero] at hg
    rw [Fintype.linearIndependent_iff] at hv
    refine Fin.lastCases hglast (fun k => hv (fun r => g r.castSucc) hg k) j

private lemma probBVm_ge_pow {n p m : ℕ} [Fact p.Prime] (hmn : m ≤ n)
    (hp : (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ))
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (hpos : 0 ≤ probYIn n p μ V - (1 - μ) ^ (n - m)) :
    (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ m ≤ probBVm n p μ m V := by
  classical
  have haux : ∀ i : ℕ, i ≤ m →
      (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ i ≤ probBVm n p μ i V := by
    intro i him
    induction i with
    | zero =>
      simp only [pow_zero, probBVm]
      have huniq : ∀ Y : Fin 0 → Fin n → Fin 3,
          LinearIndependent (ZMod p) (fun j : Fin 0 => (tritVec (Y j) : Fin n → ZMod p)) ∧
          ∀ j : Fin 0, tritVec (Y j) ∈ V := by
        intro Y
        exact ⟨linearIndependent_empty_type, fun j => Fin.elim0 j⟩
      simp [huniq]
    | succ i ih =>
      have him' : i ≤ m := by omega
      have hstep : (probYIn n p μ V - (1 - μ) ^ (n - m)) * probBVm n p μ i V ≤
          probBVm n p μ (i + 1) V := by
        let e : ((Fin i → Fin n → Fin 3) × (Fin n → Fin 3)) ≃ (Fin (i + 1) → Fin n → Fin 3) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun Y => (fun j => Y j.castSucc, Y (Fin.last i))
            left_inv := fun ⟨Y, y⟩ => by ext j k <;> simp
            right_inv := fun Y => by
              ext j k
              refine Fin.lastCases ?_ ?_ j <;> simp }
        unfold probBVm
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun Y _ => ?_
        by_cases hY : LinearIndependent (ZMod p) (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)) ∧
            ∀ j : Fin i, tritVec (Y j) ∈ V
        · rw [if_pos hY]
          have hinner_eq : ∀ y : Fin n → Fin 3,
              (if LinearIndependent (ZMod p) (fun j : Fin (i + 1) => (tritVec (e (Y, y) j) : Fin n → ZMod p)) ∧
                  ∀ j : Fin (i + 1), tritVec (e (Y, y) j) ∈ V
               then ∏ j : Fin (i + 1), tritVecWeight μ (e (Y, y) j)
               else 0) =
              (∏ j : Fin i, tritVecWeight μ (Y j)) *
              (if tritVec y ∈ V ∧ tritVec y ∉ Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))
               then tritVecWeight μ y else 0) := by
            intro y
            have hsnoc : (fun j : Fin (i + 1) => (tritVec (e (Y, y) j) : Fin n → ZMod p)) =
                Fin.snoc (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)) (tritVec y) := by
              ext j k
              refine Fin.lastCases ?_ ?_ j <;> simp [e, tritVec]
            have hiff : (LinearIndependent (ZMod p) (fun j : Fin (i + 1) => (tritVec (e (Y, y) j) : Fin n → ZMod p)) ∧
                ∀ j : Fin (i + 1), tritVec (e (Y, y) j) ∈ V) ↔
                (tritVec y ∈ V ∧ tritVec y ∉ Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))) := by
              rw [hsnoc, linearIndependent_snoc_iff _ _ hY.1]
              constructor
              · rintro ⟨hnot, hall⟩
                exact ⟨by simpa [e] using hall (Fin.last i), hnot⟩
              · rintro ⟨hyV, hnot⟩
                refine ⟨hnot, fun j => Fin.lastCases ?_ ?_ j⟩
                · simpa [e] using hyV
                · intro k; simpa [e] using hY.2 k
            have hprod : ∏ j : Fin (i + 1), tritVecWeight μ (e (Y, y) j) =
                (∏ j : Fin i, tritVecWeight μ (Y j)) * tritVecWeight μ y := by
              rw [Fin.prod_univ_castSucc]
              simp [e]
            by_cases hc : tritVec y ∈ V ∧ tritVec y ∉ Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))
            · rw [if_pos (hiff.mpr hc), if_pos hc, hprod]
            · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
          simp_rw [hinner_eq, ← Finset.mul_sum]
          rw [mul_comm (probYIn n p μ V - (1 - μ) ^ (n - m))]
          refine mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j))
          set W : Submodule (ZMod p) (Fin n → ZMod p) :=
            Submodule.span (ZMod p) (Set.range (fun j : Fin i => (tritVec (Y j) : Fin n → ZMod p)))
          have hWleV : W ≤ V := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact hY.2 j
          have hdiff : (∑ y : Fin n → Fin 3, if tritVec y ∈ V ∧ tritVec y ∉ W then tritVecWeight μ y else 0) =
              probYIn n p μ V - probYIn n p μ W := by
            unfold probYIn
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyW : tritVec y ∈ W
            · have hyV : tritVec y ∈ V := hWleV hyW
              simp [hyW, hyV]
            · by_cases hyV : tritVec y ∈ V <;> simp [hyW, hyV]
          rw [hdiff]
          have hWdim : Module.finrank (ZMod p) W = i := by
            have := finrank_span_eq_card hY.1
            simpa [W] using this
          have hWle : probYIn n p μ W ≤ (1 - μ) ^ (n - i) :=
            prove_claim_4 n i (by omega) p hp μ hμ0 hμ1 W hWdim
          have hpowle : (1 - μ) ^ (n - i) ≤ (1 - μ) ^ (n - m) :=
            pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
          linarith
        · simp only [hY, ↓reduceIte, mul_zero]
          refine Finset.sum_nonneg fun y _ => ?_
          split_ifs
          · exact Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 _
          · exact le_refl 0
      calc
        (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ (i + 1)
          = (probYIn n p μ V - (1 - μ) ^ (n - m)) * (probYIn n p μ V - (1 - μ) ^ (n - m)) ^ i := by
            rw [pow_succ']
        _ ≤ (probYIn n p μ V - (1 - μ) ^ (n - m)) * probBVm n p μ i V :=
            mul_le_mul_of_nonneg_left (ih him') hpos
        _ ≤ probBVm n p μ (i + 1) V := hstep
  exact haux m (le_refl m)

private lemma base_ratio_lt_one {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀8 : ε₀ < 1 / 8) :
    (3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100) < 3 / 4 + 2 * ε₀ := by
  set a : ℝ := 3 / 4 + ε₀ / 100
  set t : ℝ := ε₀ / 100
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  have ht0 : 0 < t := by simp only [t]; linarith
  have ht1 : t < 1 / 800 := by simp only [t]; linarith
  have hlog : -1 < Real.log a := by
    have h34 : (3 / 4 : ℝ) < a := by simp only [a]; linarith
    have he : Real.exp (-1) < 3 / 4 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [h2]
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [inv_lt_comm₀ hexp_pos (by norm_num)]
      linarith
    have hlt : Real.exp (-1) < a := he.trans h34
    exact (Real.lt_log_iff_exp_lt ha0).mpr hlt
  have hpow_gt : 1 - t < a ^ t := by
    rw [Real.rpow_def_of_pos ha0]
    have hlin : 1 - t < 1 + Real.log a * t := by nlinarith
    exact hlin.trans_le (by linarith [Real.add_one_le_exp (Real.log a * t)])
  have hmul : a < (3 / 4 + 2 * ε₀) * a ^ t := by
    have h1 : a < (3 / 4 + 2 * ε₀) * (1 - t) := by
      simp only [a, t]
      nlinarith
    have h2 : (3 / 4 + 2 * ε₀) * (1 - t) < (3 / 4 + 2 * ε₀) * a ^ t :=
      mul_lt_mul_of_pos_left hpow_gt (by linarith)
    exact h1.trans h2
  have hsplit : a = a ^ (1 - t) * a ^ t := by
    rw [← Real.rpow_add ha0]
    ring_nf
    exact (Real.rpow_one a).symm
  have hmul' : a ^ (1 - t) * a ^ t < (3 / 4 + 2 * ε₀) * a ^ t := hsplit ▸ hmul
  exact lt_of_mul_lt_mul_right hmul' (Real.rpow_pos_of_pos ha0 t).le

theorem prove_claim_5 : claim_5 := by
  classical
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0 δ hδ0
  by_cases hε₀8 : ε₀ < 1 / 8
  · set μ : ℝ := 1 / 4 - ε₀ / 100
    have hμ0 : 0 < μ := by simp only [μ]; linarith
    have hμ1 : μ < 1 / 4 := by simp only [μ]; linarith
    have h1mμ : 1 - μ = 3 / 4 + ε₀ / 100 := by simp only [μ]; ring
    set r : ℝ := (3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100) / (3 / 4 + 2 * ε₀)
    have hr0 : 0 < r := by
      simp only [r]
      exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
    have hr1 : r < 1 := by
      simp only [r]
      rw [div_lt_one (by linarith)]
      exact base_ratio_lt_one hε₀0 hε₀8
    set c_gap : ℝ := 1 - (2 : ℝ) ^ (-(δ / 2))
    have hc_gap : 0 < c_gap := by
      simp only [c_gap]
      have : (2 : ℝ) ^ (-(δ / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    set Kconst : ℝ := 2 * ε₁ * (3 / 4 + ε₀ / 100)⁻¹
    have hKpos : 0 < Kconst := by simp only [Kconst]; positivity
    have htend : Filter.Tendsto (fun n : ℕ => Kconst * r ^ n) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul Kconst
      simpa using this
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₁, hN₁⟩ := htend c_gap hc_gap
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
    refine ⟨max (max N₁ N₂) 2, fun n hn p _ hp k hkn hkn2 hlow hhigh V hV hunex => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := by omega
    have h2 := two_lt_p_of_combGrassmannian hn1 hp hV
    have hV' := mem_combGrassmannian.mp hV
    set m : ℕ := Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2)
    have hm_le_r : (m : ℝ) ≤ ε₀ * (n : ℝ) / 100 + 1 / 2 :=
      Nat.floor_le (by positivity)
    have hmn : m ≤ n := by
      have : (m : ℝ) < (n : ℝ) := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      exact_mod_cast this.le
    have hprobX_lb : (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) <
        probXIn n p V := by
      rw [probXIn_eq_card_cube_div h2.2]
      have hdiv : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n <
          (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n :=
        div_lt_div_of_pos_right hV'.2.1 (by positivity)
      have heq : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - 1 / (n : ℝ)) / (2 : ℝ) ^ n =
          (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rwa [heq] at hdiv
    have hprobY_lb : (2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) <
        probYIn n p μ V := by
      have hun : probXIn n p V < ε₁ * probYIn n p μ V := hunex
      have hlt := hprobX_lb.trans hun
      have hrew : (2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) =
          ((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) / ε₁ := by ring
      rw [hrew]
      exact (div_lt_iff₀' hε₁0).mpr hlt
    have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      have h1 : (-1 : ℝ) ≤ -(1 / (n : ℝ)) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this (by linarith)
        linarith
      calc
        (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h1mμ_le : (1 - μ) ^ (n - m) ≤ Kconst * r ^ n *
        ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
      have ha_pos : 0 < 3 / 4 + ε₀ / 100 := by linarith
      have ha_le1 : 3 / 4 + ε₀ / 100 ≤ 1 := by linarith
      have hexp_ge : (1 - ε₀ / 100) * (n : ℝ) - 1 ≤ ((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmn]
        linarith
      have hpow1 : (1 - μ) ^ (n - m) ≤ (3 / 4 + ε₀ / 100) ^ ((1 - ε₀ / 100) * (n : ℝ) - 1) := by
        rw [h1mμ, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 hexp_ge
      have hpow2 : (3 / 4 + ε₀ / 100) ^ ((1 - ε₀ / 100) * (n : ℝ) - 1) =
          (3 / 4 + ε₀ / 100)⁻¹ * ((3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100)) ^ n := by
        rw [Real.rpow_sub ha_pos, Real.rpow_one, Real.rpow_mul ha_pos.le, Real.rpow_natCast]
        ring
      have hrn : ((3 / 4 + ε₀ / 100) ^ (1 - ε₀ / 100)) ^ n = r ^ n * (3 / 4 + 2 * ε₀) ^ n := by
        simp only [r]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n (by linarith))]
      have hlow_le : (3 / 4 + 2 * ε₀) ^ n ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := hlow.le
      calc
        (1 - μ) ^ (n - m) ≤ (3 / 4 + ε₀ / 100)⁻¹ * (r ^ n * (3 / 4 + 2 * ε₀) ^ n) := by
          rw [← hrn, ← hpow2]; exact hpow1
        _ ≤ (3 / 4 + ε₀ / 100)⁻¹ * (r ^ n * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow_le (pow_nonneg hr0.le n))
            (inv_nonneg.mpr ha_pos.le)
        _ = Kconst * r ^ n * ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
          simp only [Kconst]
          field_simp
        _ ≤ Kconst * r ^ n *
            ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2inv (by positivity))
            (mul_nonneg hKpos.le (pow_nonneg hr0.le n))
    have hKrn_lt : Kconst * r ^ n < c_gap := by
      have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hdist := hN₁ n hnN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hKpos.le (pow_nonneg hr0.le n))] at hdist
      exact hdist
    have h2n_ge : (2 : ℝ) ^ (-(δ / 2)) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_gt : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hnN2)
      have h1 : 1 / (n : ℝ) ≤ δ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hδ0).mp hn_gt
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbase_lb : (2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ≤
        probYIn n p μ V - (1 - μ) ^ (n - m) := by
      have hfac_pos : 0 < (2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) := by
        positivity
      have h1 : (1 - Kconst * r ^ n) *
          ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) ≤
          probYIn n p μ V - (1 - μ) ^ (n - m) := by linarith
      have h2' : (2 : ℝ) ^ (-(δ / 2)) ≤ 1 - Kconst * r ^ n := by
        simp only [c_gap] at hKrn_lt; linarith
      have h3 : (2 : ℝ) ^ (-δ) = (2 : ℝ) ^ (-(δ / 2)) * (2 : ℝ) ^ (-(δ / 2)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc
        (2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)
          = (2 : ℝ) ^ (-(δ / 2)) * ((2 : ℝ) ^ (-(δ / 2)) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) := by
            rw [h3, mul_assoc]
        _ ≤ (2 : ℝ) ^ (-(δ / 2)) * ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2n_ge (by positivity)) (by positivity)
        _ ≤ (1 - Kconst * r ^ n) * ((2 : ℝ) ^ (-(1 / (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) :=
            mul_le_mul_of_nonneg_right h2' hfac_pos.le
        _ ≤ probYIn n p μ V - (1 - μ) ^ (n - m) := h1
    have hdiff_nn : 0 ≤ probYIn n p μ V - (1 - μ) ^ (n - m) :=
      le_trans (by positivity) hbase_lb
    have hpow_ge : ((2 : ℝ) ^ (-δ) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁)) ^ m ≤
        probBVm n p μ m V :=
      (pow_le_pow_left₀ (by positivity) hbase_lb m).trans (probBVm_ge_pow hmn hp hμ0 hμ1 V hdiff_nn)
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow_ge
    have hexp_mn : -(δ * (n : ℝ)) ≤ -δ * (m : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
    have h2_mn : (2 : ℝ) ^ (-(δ * (n : ℝ))) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_mn
    exact (mul_le_mul_of_nonneg_right h2_mn (by positivity)).trans hpow_ge
  · push Not at hε₀8
    refine ⟨1, fun n hn p _ _ k _ hkn2 hlow _ _ _ _ => ?_⟩
    exfalso
    have hge1 : (1 : ℝ) ≤ (3 / 4 + 2 * ε₀) ^ n := one_le_pow₀ (by linarith)
    have hle1 : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hkn2r : (k : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hkn2
      have hdiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hn_pos).mpr hkn2r
      calc
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    linarith

private lemma exists_mixed_span {n p m : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1)
    (X : Fin n → Fin n → ZMod p) (hXspan : Submodule.span (ZMod p) (Set.range X) = V)
    (Y : Fin m → Fin n → ZMod p) (hYli : LinearIndependent (ZMod p) Y)
    (hYmem : ∀ j : Fin m, Y j ∈ V) :
    ∃ S : Finset (Fin n), S.card = n - m ∧
      Submodule.span (ZMod p) (Set.range Y ∪ X '' (S : Set (Fin n))) = V := by
  classical
  have hXmem : ∀ j : Fin n, X j ∈ V := fun j => by
    rw [← hXspan]; exact Submodule.subset_span ⟨j, rfl⟩
  let Xv : Fin n → V := fun j => ⟨X j, hXmem j⟩
  let Yv : Fin m → V := fun j => ⟨Y j, hYmem j⟩
  have hYvli : LinearIndependent (ZMod p) Yv :=
    LinearIndependent.of_comp V.subtype hYli
  have hYv_inj : Function.Injective Yv := hYvli.injective
  have hspan_top : Submodule.span (ZMod p) (Set.range Yv ∪ Set.range Xv) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hle : V ≤ Submodule.span (ZMod p) (V.subtype '' (Set.range Yv ∪ Set.range Xv)) := by
      intro x hx
      rw [← hXspan] at hx
      refine Submodule.span_mono ?_ hx
      rintro _ ⟨j, rfl⟩
      exact ⟨Xv j, Or.inr ⟨j, rfl⟩, rfl⟩
    refine le_antisymm ?_ hle
    rw [Submodule.span_le]
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hli_set : LinearIndepOn (ZMod p) id (Set.range Yv) := hYvli.linearIndepOn_id
  let I : Set V := hli_set.extend (Set.subset_union_left : Set.range Yv ⊆ Set.range Yv ∪ Set.range Xv)
  have hYv_sub_I : Set.range Yv ⊆ I := hli_set.subset_extend _
  have hI_sub : I ⊆ Set.range Yv ∪ Set.range Xv := hli_set.extend_subset _
  have hIspan : Submodule.span (ZMod p) I = Submodule.span (ZMod p) (Set.range Yv ∪ Set.range Xv) :=
    hli_set.span_extend_eq_span _
  have hIli : LinearIndependent (ZMod p) ((↑) : I → V) := hli_set.linearIndepOn_extend _
  have hIspan_top : Submodule.span (ZMod p) I = ⊤ := by rw [hIspan, hspan_top]
  let b : Module.Basis I (ZMod p) V :=
    Module.Basis.mk hIli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hIspan_top])
  have hIcard : Fintype.card I = n - 1 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [hdim] at h1
    exact h1.symm
  let Ifin : Finset V := I.toFinset
  let Yfin : Finset V := Finset.univ.image Yv
  have hIfin_card : Ifin.card = n - 1 := by
    rw [Set.toFinset_card, hIcard]
  have hYfin_card : Yfin.card = m := by
    rw [Finset.card_image_of_injective _ hYv_inj, Finset.card_univ, Fintype.card_fin]
  have hYsubI : Yfin ⊆ Ifin := by
    intro v hv
    rw [Set.mem_toFinset]
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact hYv_sub_I ⟨j, rfl⟩
  let J : Finset V := Ifin \ Yfin
  have hJcard : J.card = n - 1 - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYsubI, hIfin_card, hYfin_card]
  have hJsubX : ∀ u : J, ∃ j : Fin n, Xv j = u.1 := by
    intro u
    have huI : u.1 ∈ I := Set.mem_toFinset.mp (Finset.mem_sdiff.mp u.2).1
    have huNotY : u.1 ∉ Set.range Yv := by
      rintro ⟨k, hk⟩
      exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    rcases hI_sub huI with hY' | hX'
    · exact absurd hY' huNotY
    · exact hX'
  choose idx hidx using hJsubX
  let S₀ : Finset (Fin n) := Finset.univ.image idx
  have hS₀card : S₀.card ≤ n - m := by
    calc
      S₀.card ≤ (Finset.univ : Finset J).card := Finset.card_image_le
      _ = J.card := by simp
      _ = n - 1 - m := hJcard
      _ ≤ n - m := by omega
  have hnm_le : n - m ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀card hnm_le
  refine ⟨S, hScard, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro x (⟨j, rfl⟩ | ⟨j, _, rfl⟩)
    · exact hYmem j
    · exact hXmem j
  · intro x hx
    have hx' : (⟨x, hx⟩ : V) ∈ Submodule.span (ZMod p) I := by rw [hIspan_top]; trivial
    have hmap : x ∈ Submodule.map V.subtype (Submodule.span (ZMod p) I) := ⟨⟨x, hx⟩, hx', rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨u, huI, rfl⟩
    by_cases huY : u ∈ Yfin
    · rcases Finset.mem_image.mp huY with ⟨j, _, rfl⟩
      exact Or.inl ⟨j, rfl⟩
    · have huJ : u ∈ J := Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr huI, huY⟩
      refine Or.inr ⟨idx ⟨u, huJ⟩, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (hS₀S (Finset.mem_image_of_mem idx (Finset.mem_univ _)))
      · have := congrArg Subtype.val (hidx ⟨u, huJ⟩)
        simpa [Xv] using this

open Classical in
private noncomputable def probMixedSpan (n p m : ℕ) [Fact p.Prime] (μ : ℝ)
    (S : Finset (Fin n)) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ Y : Fin m → Fin n → Fin 3,
    (∏ j : Fin m, tritVecWeight μ (Y j)) *
    (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
      Submodule.span (ZMod p)
        (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
         Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
      (2 : ℝ) ^ (n * S.card))

private lemma sum_probMixedSpan_le_one {n p m : ℕ} [Fact p.Prime] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (S : Finset (Fin n))
    (𝒮 : Finset (Submodule (ZMod p) (Fin n → ZMod p))) :
    ∑ V ∈ 𝒮, probMixedSpan n p m μ S V ≤ 1 := by
  classical
  unfold probMixedSpan
  rw [Finset.sum_comm]
  have hY : ∀ Y : Fin m → Fin n → Fin 3,
      (∑ V ∈ 𝒮, (∏ j : Fin m, tritVecWeight μ (Y j)) *
        (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
          (2 : ℝ) ^ (n * S.card))) ≤ ∏ j : Fin m, tritVecWeight μ (Y j) := by
    intro Y
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j)) ?_
    rw [div_le_one (by positivity)]
    have hdisj : (𝒮 : Set (Submodule (ZMod p) (Fin n → ZMod p))).PairwiseDisjoint
        (fun V => Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)) := by
      intro V₁ _ V₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X' h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard : (∑ V ∈ 𝒮, (Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
        Submodule.span (ZMod p)
          (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
           Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card) ≤
        Fintype.card ({j : Fin n // j ∈ S} → Fin n → Bool) := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    have hfcard : Fintype.card ({j : Fin n // j ∈ S} → Fin n → Bool) = 2 ^ (n * S.card) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
        ← pow_mul]
    rw [hfcard] at hcard
    exact_mod_cast hcard
  calc
    ∑ Y : Fin m → Fin n → Fin 3, ∑ V ∈ 𝒮, _
      ≤ ∑ Y : Fin m → Fin n → Fin 3, ∏ j : Fin m, tritVecWeight μ (Y j) :=
        Finset.sum_le_sum fun Y _ => hY Y
    _ = 1 := by
        rw [← Fintype.prod_sum]
        simp [sum_tritVecWeight]

private lemma probAV_mul_probBVm_le {n p m : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (hdim : Module.finrank (ZMod p) V = n - 1) :
    probAV n p V * probBVm n p μ m V ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
        (probXIn n p V) ^ m := by
  classical
  unfold probAV probBVm probMixedSpan probXIn
  rw [mul_comm, Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)).powersetCard (n - m)),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun Y _ => ?_
  by_cases hY : LinearIndependent (ZMod p) (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∧
      ∀ j : Fin m, tritVec (Y j) ∈ V
  · rw [if_pos hY]
    have hrew : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        (∏ j : Fin m, tritVecWeight μ (Y j)) *
        (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
          (2 : ℝ) ^ (n * S.card))) *
        (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) ^ m =
        (∏ j : Fin m, tritVecWeight μ (Y j)) *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
            Submodule.span (ZMod p)
              (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
               Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
            (2 : ℝ) ^ (n * S.card)) *
          (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) ^ m) := by
      rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j))
    have hsub : Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V) ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard (n - m)).biUnion (fun S =>
          Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
            Submodule.span (ZMod p)
              (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
               (fun i => (signVec (X i) : Fin n → ZMod p)) '' (S : Set (Fin n))) = V ∧
            ∀ j ∉ S, signVec (X j) ∈ V)) := by
      intro X hX
      have hXsp : Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V :=
        (Finset.mem_filter.mp hX).2
      obtain ⟨S, hScard, hSsp⟩ :=
        exists_mixed_span hn hm V hdim (fun i => signVec (X i)) hXsp
          (fun j => tritVec (Y j)) hY.1 hY.2
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ X, hSsp, fun j _ => ?_⟩⟩
      rw [← hXsp]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hcard_S : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        (Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             (fun i => (signVec (X i) : Fin n → ZMod p)) '' (S : Set (Fin n))) = V ∧
          ∀ j ∉ S, signVec (X j) ∈ V)).card =
        (Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
          Submodule.span (ZMod p)
            (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
             Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card *
        (Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card ^ m := by
      intro S hS
      have hScard : S.card = n - m := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : Fintype.card {j : Fin n // j ∉ S} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
        omega
      let e := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ S) (fun _ => Fin n → Bool)
      let Bfin : Finset (Fin n → Bool) := Finset.univ.filter (fun b => signVec b ∈ V)
      have hpi_card : (Fintype.piFinset (fun _ : {j : Fin n // j ∉ S} => Bfin)).card = Bfin.card ^ m := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcompl_card]
      rw [← hpi_card, ← Finset.card_product]
      refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
      · intro X hX
        rcases (Finset.mem_filter.mp hX).2 with ⟨h1, h2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 j.1 j.2⟩⟩
        convert h1 using 2
        ext v
        simp [e]
      · intro X₁ _ X₂ _ hEq
        exact e.injective hEq
      · rintro ⟨X₁, X₂⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        refine ⟨e.symm (X₁, X₂), ?_, e.apply_symm_apply _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have himg : (fun i => (signVec (e.symm (X₁, X₂) i) : Fin n → ZMod p)) '' (S : Set (Fin n)) =
              Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X₁ j) : Fin n → ZMod p)) := by
            ext v
            simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨i, hi, rfl⟩
              refine ⟨i, hi, ?_⟩
              simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
            · rintro ⟨i, hi, rfl⟩
              refine ⟨i, hi, ?_⟩
              simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
          rw [himg]
          exact (Finset.mem_filter.mp h1).2
        · intro j hj
          have hmem2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h2 ⟨j, hj⟩)).2
          simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, hj] using hmem2
    have hcard_le : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
        Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          ((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
            Submodule.span (ZMod p)
              (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
               Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
          ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) ^ m := by
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h1r : ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) ≤
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
              Submodule.span (ZMod p)
                (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
                 (fun i => (signVec (X i) : Fin n → ZMod p)) '' (S : Set (Fin n))) = V ∧
              ∀ j ∉ S, signVec (X j) ∈ V)).card : ℝ) := by
        exact_mod_cast h1
      refine h1r.trans_eq (Finset.sum_congr rfl fun S hS => ?_)
      exact_mod_cast hcard_S S hS
    calc
      ((Finset.univ.filter (fun X : Fin n → Fin n → Bool =>
          Submodule.span (ZMod p) (Set.range (fun i => (signVec (X i) : Fin n → ZMod p))) = V)).card : ℝ) /
        (2 : ℝ) ^ (n * n)
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            ((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
              Submodule.span (ZMod p)
                (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
                 Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) *
            ((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) ^ m) /
          (2 : ℝ) ^ (n * n) :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
            (((Finset.univ.filter (fun X' : {j : Fin n // j ∈ S} → Fin n → Bool =>
              Submodule.span (ZMod p)
                (Set.range (fun j : Fin m => (tritVec (Y j) : Fin n → ZMod p)) ∪
                 Set.range (fun j : {j : Fin n // j ∈ S} => (signVec (X' j) : Fin n → ZMod p))) = V)).card : ℝ) /
              (2 : ℝ) ^ (n * S.card)) *
            (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) / (2 : ℝ) ^ n) ^ m := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hScard : S.card = n - m := (Finset.mem_powersetCard.mp hS).2
          have hpow : (2 : ℝ) ^ (n * n) = (2 : ℝ) ^ (n * S.card) * ((2 : ℝ) ^ n) ^ m := by
            rw [hScard, ← pow_mul, ← pow_add]
            congr 1
            have : n * (n - m) + n * m = n * ((n - m) + m) := by ring
            rw [this, Nat.sub_add_cancel (by omega)]
          rw [hpow, div_pow]
          ring
  · simp only [hY, ↓reduceIte, zero_mul]
    refine mul_nonneg ?_ (pow_nonneg (by positivity) m)
    refine Finset.sum_nonneg fun S _ => ?_
    exact mul_nonneg (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j)) (by positivity)

theorem prove_claim_3 : claim_3 := by
  classical
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0 δ hδ0
  by_cases hε₀8 : ε₀ < 1 / 8
  · obtain ⟨N₁, hN₁⟩ := prove_claim_5 ε₀ hε₀0 hε₀25 ε₁ hε₁0 (δ / 2) (by linarith)
    set Mconst : ℝ := max ε₁ ε₁⁻¹
    have hMpos : 0 < Mconst := lt_of_lt_of_le hε₁0 (le_max_left _ _)
    have hMge1 : 1 ≤ Mconst := by
      by_cases h1 : 1 ≤ ε₁
      · exact h1.trans (le_max_left _ _)
      · push Not at h1
        have : 1 ≤ ε₁⁻¹ := (one_le_inv₀ hε₁0).mpr h1.le
        exact this.trans (le_max_right _ _)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log Mconst / ((δ / 2) * Real.log 2))
    refine ⟨max (max N₁ N₂) 3, fun n hn p _ hp k hkn hkn2 hlow hhigh => ?_⟩
    set μ : ℝ := 1 / 4 - ε₀ / 100
    have hμ0 : 0 < μ := by simp only [μ]; linarith
    have hμ1 : μ < 1 / 4 := by simp only [μ]; linarith
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := by omega
    set m : ℕ := Nat.floor (ε₀ * (n : ℝ) / 100 + 1 / 2)
    have hm_le_r : (m : ℝ) ≤ ε₀ * (n : ℝ) / 100 + 1 / 2 := Nat.floor_le (by positivity)
    have hm_gt_r : ε₀ * (n : ℝ) / 100 - 1 / 2 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (ε₀ * (n : ℝ) / 100 + 1 / 2)
      linarith
    have hm_le_nm1 : m ≤ n - 1 := by
      have : (m : ℝ) < (n : ℝ) - 1 := by
        have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        nlinarith
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn1
      rw [← hcast] at this
      exact_mod_cast this.le
    set U := (combGrassmannian n p k).filter (isUnexceptional n p μ ε₁)
    have hV_step : ∀ V ∈ U,
        probAV n p V ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V := by
      intro V hVU
      have hV : V ∈ combGrassmannian n p k := (Finset.mem_filter.mp hVU).1
      have hunex : isUnexceptional n p μ ε₁ V := (Finset.mem_filter.mp hVU).2
      have h2 := two_lt_p_of_combGrassmannian hn1 hp hV
      have hV' := mem_combGrassmannian.mp hV
      have hBV_lb : (2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) *
          ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m ≤ probBVm n p μ m V :=
        hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) p hp k hkn hkn2 hlow hhigh V hV hunex
      have hprobX_ub : probXIn n p V ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
        rw [probXIn_eq_card_cube_div h2.2]
        have hdiv : (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n ≤
            (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hV'.2.2 (by positivity)
        have hrpow : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) / (2 : ℝ) ^ n =
            (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        rwa [hrpow] at hdiv
      have hprobX_nn : 0 ≤ probXIn n p V := by unfold probXIn; positivity
      have hprobAV_nn : 0 ≤ probAV n p V := by unfold probAV; positivity
      have hmixed_nn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          probMixedSpan n p m μ S V :=
        Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun Y _ =>
          mul_nonneg (Finset.prod_nonneg fun j _ => tritVecWeight_nonneg hμ0 hμ1 (Y j)) (by positivity)
      have hprod_le : probAV n p V *
          ((2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m) ≤
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
          ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) ^ m := by
        calc
          probAV n p V *
              ((2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) * ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m)
            ≤ probAV n p V * probBVm n p μ m V := mul_le_mul_of_nonneg_left hBV_lb hprobAV_nn
          _ ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
              (probXIn n p V) ^ m := probAV_mul_probBVm_le hn1 hm_le_nm1 hμ0 hμ1 V hV'.1.1
          _ ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V) *
              ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprobX_nn hprobX_ub m) hmixed_nn
      have hden_pos : 0 < (2 : ℝ) ^ (-((δ / 2) * (n : ℝ))) *
          ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) / ε₁) ^ m := by positivity
      have hdiv := (le_div_iff₀ hden_pos).mpr hprod_le
      refine hdiv.trans_eq ?_
      rw [div_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2ne : (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) ≠ 0 := by positivity
      have hdne : ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))) ^ m ≠ 0 := by positivity
      have hene : ε₁ ^ m ≠ 0 := by positivity
      field_simp
    have hsum_U : ∑ V ∈ U, probAV n p V ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m * (2 : ℝ) ^ n := by
      calc
        ∑ V ∈ U, probAV n p V
          ≤ ∑ V ∈ U, (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), probMixedSpan n p m μ S V :=
            Finset.sum_le_sum hV_step
        _ = (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), ∑ V ∈ U, probMixedSpan n p m μ S V := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m *
              ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun S _ => sum_probMixedSpan_le_one hμ0 hμ1 S U
        _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m * (2 : ℝ) ^ n := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin]
            exact_mod_cast Nat.choose_le_two_pow n (n - m)
    have hε₁_pow : ε₁ ^ m ≤ Mconst * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by
      have h1 : ε₁ ^ m = ε₁ ^ ((m : ℝ) - ε₀ * (n : ℝ) / 100) * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by
        rw [← Real.rpow_add hε₁0, ← Real.rpow_natCast]
        congr 1; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hε₁0 _).le
      have hdiff_le : (m : ℝ) - ε₀ * (n : ℝ) / 100 ≤ 1 := by linarith
      have hdiff_ge : -1 ≤ (m : ℝ) - ε₀ * (n : ℝ) / 100 := by linarith
      by_cases hε1 : 1 ≤ ε₁
      · calc
          ε₁ ^ ((m : ℝ) - ε₀ * (n : ℝ) / 100) ≤ ε₁ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hε1 hdiff_le
          _ = ε₁ := Real.rpow_one ε₁
          _ ≤ Mconst := le_max_left _ _
      · push Not at hε1
        calc
          ε₁ ^ ((m : ℝ) - ε₀ * (n : ℝ) / 100) ≤ ε₁ ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hε₁0 hε1.le hdiff_ge
          _ = ε₁⁻¹ := Real.rpow_neg_one ε₁
          _ ≤ Mconst := le_max_right _ _
    have hM_le : Mconst ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := by
      have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hgt : Real.log Mconst / ((δ / 2) * Real.log 2) < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast hnN2)
      have hlog_le : Real.log Mconst ≤ ((δ / 2) * (n : ℝ)) * Real.log 2 := by
        have := (div_lt_iff₀ (by positivity)).mp hgt
        linarith
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        Mconst = Real.exp (Real.log Mconst) := (Real.exp_log hMpos).symm
        _ ≤ Real.exp (Real.log 2 * ((δ / 2) * (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
    calc
      ∑ V ∈ U, probAV n p V
        ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ m * (2 : ℝ) ^ n := hsum_U
      _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * (Mconst * ε₁ ^ (ε₀ * (n : ℝ) / 100)) * (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₁_pow (by positivity))
            (by positivity)
      _ ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ (ε₀ * (n : ℝ) / 100)) *
            (2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_le (Real.rpow_pos_of_pos hε₁0 _).le)
              (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by
          have h2add : (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) =
              (2 : ℝ) ^ (δ * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          calc
            (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) *
                ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * ε₁ ^ (ε₀ * (n : ℝ) / 100)) * (2 : ℝ) ^ n
              = ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (n : ℝ))) *
                (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by ring
            _ = (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ n * ε₁ ^ (ε₀ * (n : ℝ) / 100) := by rw [h2add]
  · push Not at hε₀8
    refine ⟨1, fun n hn p _ _ k _ hkn2 hlow _ => ?_⟩
    exfalso
    have hge1 : (1 : ℝ) ≤ (3 / 4 + 2 * ε₀) ^ n := one_le_pow₀ (by linarith)
    have hle1 : (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hkn2r : (k : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hkn2
      have hdiv : (k : ℝ) / (n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hn_pos).mpr hkn2r
      calc
        (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    linarith

/-! ### Part 7: Proof of claim_8 (Lemma 7.2) and claim_9 (Lemma 7.4) -/

private noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)))

private lemma ep_int_eq {p : ℕ} [Fact p.Prime] (m : ℤ) :
    ep p (m : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ))) := by
  unfold ep
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (p : ℤ) ∣ (((m : ZMod p).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [ZMod.natCast_zmod_val]
  rcases hdvd with ⟨q, hq⟩
  have hdiff : ((((m : ZMod p).val : ℂ) / (p : ℂ)) - ((m : ℂ) / (p : ℂ))) = (q : ℂ) := by
    rw [← sub_div]
    have hqc : (((m : ZMod p).val : ℂ) - (m : ℂ)) = (p : ℂ) * (q : ℂ) := by exact_mod_cast hq
    rw [hqc, mul_div_cancel_left₀ _ hp0]
  have harg : 2 * Real.pi * Complex.I * (((m : ZMod p).val : ℂ) / (p : ℂ)) =
      2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      2 * Real.pi * Complex.I * (((m : ZMod p).val : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ) + (q : ℂ)) := by rw [← hdiff]; ring
      _ = 2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ep_zero {p : ℕ} [Fact p.Prime] : ep p 0 = 1 := by
  unfold ep
  simp

private lemma ep_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    ep p (x + y) = ep p x * ep p y := by
  have hxy : x + y = (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, ep_int_eq]
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ep_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ZMod p) :
    ep p (∑ i ∈ s, f i) = ∏ i ∈ s, ep p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ep_add, ih]

private lemma ep_neg {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ep p (-x) = (ep p x)⁻¹ := by
  have h := ep_add x (-x)
  rw [add_neg_cancel, ep_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma star_ep {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    starRingEnd ℂ (ep p x) = ep p (-x) := by
  have hx : -x = Int.cast (R := ZMod p) (-(x.val : ℤ)) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hx, ep_int_eq]
  unfold ep
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
    Int.cast_neg, Int.cast_natCast]
  ring

private lemma norm_ep {p : ℕ} [Fact p.Prime] (x : ZMod p) : ‖ep p x‖ = 1 := by
  unfold ep
  have h : 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ep_re {p : ℕ} (x : ZMod p) :
    (ep p x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
  unfold ep
  have h : 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma ep_add_neg {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ep p x + ep p (-x) = ((2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
  rw [← star_ep, Complex.add_conj, ep_re]

private lemma ep_one_ne_one {p : ℕ} [Fact p.Prime] : ep p 1 ≠ 1 := by
  intro h
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hre : (ep p 1).re = 1 := by rw [h]; simp
  rw [ep_re, h1val, Nat.cast_one, mul_one] at hre
  have hlt1 : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
    have h0 : 0 < 2 * Real.pi / (p : ℝ) := by positivity
    have h2pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
      nlinarith [Real.pi_pos]
    have hlt : Real.cos (2 * Real.pi / (p : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h0.le, h2pi⟩) h0
    simpa using hlt
  linarith

private lemma sum_ep_mul {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ∑ ξ : ZMod p, ep p (z * ξ) = if z = 0 then (p : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [ep_zero]
  · simp only [hz, ↓reduceIte]
    have hshift : ∑ ξ : ZMod p, ep p (z * ξ) = ep p 1 * ∑ ξ : ZMod p, ep p (z * ξ) := by
      rw [Finset.mul_sum]
      let e : ZMod p ≃ ZMod p := Equiv.addRight z⁻¹
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [e, Equiv.coe_addRight, mul_add, mul_inv_cancel₀ hz, ep_add, mul_comm]
    have hsub : (ep p 1 - 1) * ∑ ξ : ZMod p, ep p (z * ξ) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) ep_one_ne_one
    · exact h2

private lemma probXIn_le_avg_specF {n p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p)
    (hV : ∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) :
    probXIn n p V ≤ (1 / (p : ℝ)) * ∑ ξ : ZMod p, specF a ξ := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hind : ∀ b : Fin n → Bool,
      ((if signVec (p := p) b ∈ V then (1 : ℂ) else 0)) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p, ∏ j : Fin n, ep p (signVec b j * a j * ξ) := by
    intro b
    have hprod : ∀ ξ : ZMod p, ∏ j : Fin n, ep p (signVec b j * a j * ξ) =
        ep p ((∑ j : Fin n, signVec b j * a j) * ξ) := by
      intro ξ
      rw [Finset.sum_mul]
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp [ep_zero]
      | cons j s hj ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ep_add, ih]
    simp_rw [hprod, sum_ep_mul, hV]
    split_ifs <;> simp [inv_mul_cancel₀ hp0]
  have hsum_c : (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) : ℂ) =
      (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
        ∏ j : Fin n, ((2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
    have h1 : (((Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ V)).card : ℝ) : ℂ) =
        ∑ b : Fin n → Bool, if signVec (p := p) b ∈ V then (1 : ℂ) else 0 := by
      simp [Finset.sum_boole]
    rw [h1]
    simp_rw [hind]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hps := (Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
      ep p ((if b then (1 : ZMod p) else -1) * a j * ξ))).symm
    change (∑ x : Fin n → Bool, ∏ j : Fin n,
      ep p ((if x j then (1 : ZMod p) else -1) * a j * ξ)) = _
    rw [hps]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, neg_mul]
    exact ep_add_neg (a j * ξ)
  have hprob_eq : probXIn n p V =
      (1 / (p : ℝ)) * ∑ ξ : ZMod p,
        ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) := by
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.ofReal_re] at hre
    have hre_rhs : ((p : ℂ)⁻¹ * ∑ ξ : ZMod p,
        ∏ j : Fin n, ((2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ)).re =
        (p : ℝ)⁻¹ * ∑ ξ : ZMod p,
          (2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) := by
      have hcast : ∀ ξ : ZMod p,
          (∏ j : Fin n, ((2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ)) =
          (((2 : ℝ) ^ n * ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
        intro ξ
        rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      simp_rw [hcast, ← Complex.ofReal_sum]
      have hpinv : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hpinv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_rhs] at hre
    unfold probXIn
    rw [hre, ← Finset.mul_sum]
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  rw [hprob_eq]
  have habs : (1 / (p : ℝ)) * ∑ ξ : ZMod p,
      ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
      (1 / (p : ℝ)) * ∑ ξ : ZMod p,
        ∏ j : Fin n, |Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))| := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
    calc
      ∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
        ≤ |∏ j : Fin n, Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))| := le_abs_self _
      _ = ∏ j : Fin n, |Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))| := Finset.abs_prod _ _
  refine habs.trans_eq ?_
  congr 1
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let e2 : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (2 : ZMod p)⁻¹ (inv_ne_zero h2ne0)
  rw [← Equiv.sum_comp e2]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold specF
  refine Finset.prod_congr rfl fun j _ => ?_
  set u : ZMod p := a j * e2 ξ
  have h2u : 2 * u = a j * ξ := by
    simp only [u, e2, Equiv.mulLeft₀_apply]
    have : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne0
    linear_combination (a j * ξ) * this
  have hdvd : (p : ℤ) ∣ ((2 * (u.val : ℤ)) - ((a j * ξ).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [ZMod.natCast_zmod_val, h2u]
  rcases hdvd with ⟨q, hq⟩
  have hang : 2 * Real.pi * (u.val : ℝ) / (p : ℝ) =
      (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) / 2 + (q : ℝ) * Real.pi := by
    have hqr : 2 * (u.val : ℝ) - ((a j * ξ).val : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
    nlinarith
  have hcos_abs : |Real.cos (2 * Real.pi * (u.val : ℝ) / (p : ℝ))| =
      |Real.cos ((2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) / 2)| := by
    rw [hang, Real.cos_add_int_mul_pi]
    simp [abs_mul, abs_neg_one_pow]
  rw [hcos_abs, ← Real.sqrt_sq_eq_abs, Real.cos_sq]
  congr 1
  have h2x : 2 * ((2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) / 2) =
      2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) := by ring
  rw [h2x]
  ring

private lemma probYIn_eq_avg_specG {n p : ℕ} [Fact p.Prime] (μ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p)
    (hV : ∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) :
    probYIn n p μ V = (1 / (p : ℝ)) * ∑ ξ : ZMod p, specG a μ ξ := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hind : ∀ y : Fin n → Fin 3,
      (if tritVec (p := p) y ∈ V then (tritVecWeight μ y : ℂ) else 0) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
          ∏ j : Fin n, ((tritWeight μ (y j) : ℂ) * ep p (tritVal p (y j) * a j * ξ)) := by
    intro y
    have hprod : ∀ ξ : ZMod p,
        ∏ j : Fin n, ((tritWeight μ (y j) : ℂ) * ep p (tritVal p (y j) * a j * ξ)) =
        (tritVecWeight μ y : ℂ) * ep p ((∑ j : Fin n, tritVec y j * a j) * ξ) := by
      intro ξ
      rw [Finset.prod_mul_distrib]
      congr 1
      · unfold tritVecWeight
        exact (Complex.ofReal_prod _ _).symm
      · rw [Finset.sum_mul]
        induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
        | empty => simp [ep_zero]
        | cons j s hj ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ep_add, ih]
          rfl
    simp_rw [hprod, ← Finset.mul_sum, sum_ep_mul, hV]
    split_ifs with h
    · rw [← mul_assoc, mul_comm (p : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
    · simp
  have hsum_c : (probYIn n p μ V : ℂ) =
      (p : ℂ)⁻¹ * ∑ ξ : ZMod p, (specG a μ ξ : ℂ) := by
    have h1 : (probYIn n p μ V : ℂ) =
        ∑ y : Fin n → Fin 3, if tritVec (p := p) y ∈ V then (tritVecWeight μ y : ℂ) else 0 := by
      unfold probYIn
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [h1]
    simp_rw [hind]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hps := (Fintype.prod_sum (fun (j : Fin n) (t : Fin 3) =>
      (tritWeight μ t : ℂ) * ep p (tritVal p t * a j * ξ))).symm
    rw [hps]
    unfold specG
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_three]
    simp only [tritWeight, tritVal, zero_mul, ep_zero, mul_one, one_mul, neg_mul]
    have hsum2 : ((μ / 2 : ℝ) : ℂ) * ep p (a j * ξ) + ((μ / 2 : ℝ) : ℂ) * ep p (-(a j * ξ)) =
        ((μ / 2 : ℝ) : ℂ) * (ep p (a j * ξ) + ep p (-(a j * ξ))) := by ring
    rw [add_assoc, hsum2, ep_add_neg]
    push_cast
    ring
  have hre := congrArg Complex.re hsum_c
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hpinv : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [← Complex.ofReal_sum, hpinv, ← Complex.ofReal_mul, Complex.ofReal_re, one_div]

private lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

private lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

private lemma distInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  unfold distInt
  have h1 := abs_sub_round x
  by_cases h : round x = m
  · rw [h]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (m : ℝ)| := by
      have hne : round x - m ≠ 0 := sub_ne_zero.mpr h
      have h1z : 1 ≤ |round x - m| := Int.one_le_abs hne
      exact_mod_cast h1z
    have htri : |(round x : ℝ) - (m : ℝ)| ≤ |x - (round x : ℝ)| + |x - (m : ℝ)| := by
      have : (round x : ℝ) - (m : ℝ) = -(x - (round x : ℝ)) + (x - (m : ℝ)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith

private lemma distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + (m : ℝ)) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (x + (m : ℝ)) (round x + m)
    push_cast at h
    have heq : x + (m : ℝ) - ((round x : ℝ) + (m : ℝ)) = x - (round x : ℝ) := by ring
    rw [heq] at h
    exact h
  · have h := distInt_le_abs_sub_int x (round (x + (m : ℝ)) - m)
    push_cast at h
    have heq : x - ((round (x + (m : ℝ)) : ℝ) - (m : ℝ)) =
        (x + (m : ℝ)) - (round (x + (m : ℝ)) : ℝ) := by ring
    rw [heq] at h
    exact h

private lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-round x)
    push_cast at h
    have heq : -x - -((round x : ℝ)) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h
  · have h := distInt_le_abs_sub_int x (-round (-x))
    push_cast at h
    have heq : x - -((round (-x) : ℝ)) = -((-x) - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h
    exact h

private lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  have h := distInt_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  have hsplit : x + y - ((round x : ℝ) + (round y : ℝ)) = (x - (round x : ℝ)) + (y - (round y : ℝ)) := by
    ring
  rw [hsplit] at h
  exact h.trans (abs_add_le _ _)

private lemma distInt_zmod_add_le {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    distInt (((u + v).val : ℝ) / (p : ℝ)) ≤
      distInt ((u.val : ℝ) / (p : ℝ)) + distInt ((v.val : ℝ) / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdvd : (p : ℤ) ∣ (((u + v).val : ℤ) - ((u.val : ℤ) + (v.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  rcases hdvd with ⟨q, hq⟩
  have heq : ((u + v).val : ℝ) / (p : ℝ) =
      ((u.val : ℝ) / (p : ℝ) + (v.val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hqr : ((u + v).val : ℝ) - ((u.val : ℝ) + (v.val : ℝ)) = (p : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    field_simp
    linarith
  rw [heq, distInt_add_int]
  exact distInt_add_le _ _

private lemma cos_two_pi_eq_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * distInt x)) ^ 2 := by
  have hshift : 2 * Real.pi * x = 2 * Real.pi * (x - (round x : ℝ)) + (round x : ℝ) * (2 * Real.pi) := by
    ring
  rw [hshift, Real.cos_add_int_mul_two_pi]
  have h1 : 2 * Real.pi * (x - (round x : ℝ)) = 2 * (Real.pi * (x - (round x : ℝ))) := by ring
  rw [h1, Real.cos_two_mul']
  have hsq : (Real.sin (Real.pi * (x - (round x : ℝ)))) ^ 2 =
      (Real.sin (Real.pi * distInt x)) ^ 2 := by
    unfold distInt
    rcases le_or_gt 0 (x - (round x : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
  rw [hsq]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * (x - (round x : ℝ)))
  rw [hsq] at hcs
  linarith

private lemma cos_le_one_sub_eight_sq (x : ℝ) :
    Real.cos (2 * Real.pi * x) ≤ 1 - 8 * (distInt x) ^ 2 := by
  rw [cos_two_pi_eq_sub_two_sin_sq]
  have ht0 : 0 ≤ distInt x := distInt_nonneg x
  have ht1 : distInt x ≤ 1 / 2 := distInt_le_half x
  have hsin : 2 * distInt x ≤ Real.sin (Real.pi * distInt x) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * distInt x by positivity)
      (show Real.pi * distInt x ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have hmul : (2 / Real.pi) * (Real.pi * distInt x) = 2 * distInt x := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    linarith
  have hsq : (2 * distInt x) ^ 2 ≤ (Real.sin (Real.pi * distInt x)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsin 2
  nlinarith

private lemma one_sub_100_sq_le_cos (x : ℝ) :
    1 - 100 * (distInt x) ^ 2 ≤ Real.cos (2 * Real.pi * x) := by
  rw [cos_two_pi_eq_sub_two_sin_sq]
  have hsin : |Real.sin (Real.pi * distInt x)| ≤ |Real.pi * distInt x| :=
    Real.abs_sin_le_abs
  have hsq : (Real.sin (Real.pi * distInt x)) ^ 2 ≤ (Real.pi * distInt x) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * distInt x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
  nlinarith [sq_nonneg (distInt x)]

private lemma specF_le_exp_neg_two_sum {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) :
    specF a ξ ≤ Real.exp (-2 * ∑ j : Fin n, (distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2) := by
  unfold specF
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) fun j _ => ?_
  set t : ℝ := distInt (((a j * ξ).val : ℝ) / (p : ℝ))
  have hcos : Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤ 1 - 8 * t ^ 2 := by
    have harg : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
        2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
    rw [harg]
    exact cos_le_one_sub_eight_sq _
  have h1 : 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
      Real.exp (-4 * t ^ 2) := by
    have hlin : 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)) ≤
        1 - 4 * t ^ 2 := by linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (-4 * t ^ 2)])
  calc
    Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))
      ≤ Real.sqrt (Real.exp (-4 * t ^ 2)) := Real.sqrt_le_sqrt h1
    _ = Real.exp (-2 * t ^ 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1; ring

private lemma exp_neg_16_sum_le_specG {n p : ℕ} (a : Fin n → ZMod p)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4) (ξ : ZMod p) :
    Real.exp (-16 * ∑ j : Fin n, (distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2) ≤
      specG a μ ξ := by
  unfold specG
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
  set t : ℝ := distInt (((a j * ξ).val : ℝ) / (p : ℝ))
  have harg : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
      2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
  rw [harg, cos_two_pi_eq_sub_two_sin_sq]
  set u : ℝ := 2 * μ * (Real.sin (Real.pi * t)) ^ 2
  have hrew : (1 - μ) + μ * (1 - 2 * (Real.sin (Real.pi * t)) ^ 2) = 1 - u := by
    simp only [u]; ring
  rw [hrew]
  have hu0 : 0 ≤ u := by simp only [u]; positivity
  have hu_half : u ≤ 1 / 2 := by
    have hsin1 : (Real.sin (Real.pi * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    simp only [u]; nlinarith
  have hu_le : u ≤ 8 * t ^ 2 := by
    have hsin : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
    have hsq : (Real.sin (Real.pi * t)) ^ 2 ≤ (Real.pi * t) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    simp only [u]
    nlinarith [sq_nonneg t]
  have h1mu_pos : 0 < 1 - u := by linarith
  have hexp_u : Real.exp (-2 * u) ≤ 1 - u := by
    have hratio : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ h1mu_pos]
      nlinarith
    have h1 : (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
      have hinv : (1 - u)⁻¹ = 1 + u / (1 - u) := by field_simp; ring
      rw [hinv]
      have hle1 : 1 + u / (1 - u) ≤ Real.exp (u / (1 - u)) := by
        linarith [Real.add_one_le_exp (u / (1 - u))]
      exact hle1.trans (Real.exp_le_exp.mpr hratio)
    have h2 := inv_anti₀ (inv_pos.mpr h1mu_pos) h1
    rw [inv_inv, ← Real.exp_neg] at h2
    simpa [neg_mul] using h2
  exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_u

private lemma specF_neg {n p : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) (ξ : ZMod p) :
    specF a (-ξ) = specF a ξ := by
  unfold specF
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg1 : 2 * Real.pi * ((a j * -ξ).val : ℝ) / (p : ℝ) =
      2 * Real.pi * (((a j * -ξ).val : ℝ) / (p : ℝ)) := by ring
  have harg2 : 2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ) =
      2 * Real.pi * (((a j * ξ).val : ℝ) / (p : ℝ)) := by ring
  rw [harg1, harg2, cos_two_pi_eq_sub_two_sin_sq, cos_two_pi_eq_sub_two_sin_sq]
  have hdist : distInt (((a j * -ξ).val : ℝ) / (p : ℝ)) =
      distInt (((a j * ξ).val : ℝ) / (p : ℝ)) := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hdvd : (p : ℤ) ∣ (((a j * -ξ).val : ℤ) + ((a j * ξ).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [mul_neg]
    rcases hdvd with ⟨q, hq⟩
    have heq : ((a j * -ξ).val : ℝ) / (p : ℝ) = -(((a j * ξ).val : ℝ) / (p : ℝ)) + (q : ℝ) := by
      have hqr : ((a j * -ξ).val : ℝ) + ((a j * ξ).val : ℝ) = (p : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      have heq1 : ((a j * -ξ).val : ℝ) = -((a j * ξ).val : ℝ) + (p : ℝ) * (q : ℝ) := by linarith
      rw [heq1, add_div, mul_div_cancel_left₀ _ hp0, neg_div]
    rw [heq, distInt_add_int, distInt_neg]
  rw [hdist]

private lemma spectrum_symm {n p : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) (ε₂ : ℝ) :
    -(spectrum a ε₂) = spectrum a ε₂ := by
  ext ξ
  simp only [Finset.mem_neg, spectrum, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [specF_neg]
  · intro h
    exact ⟨-ξ, by rwa [specF_neg], neg_neg ξ⟩

private lemma specF_nonneg {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) : 0 ≤ specF a ξ :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma specF_le_one {n p : ℕ} (a : Fin n → ZMod p) (ξ : ZMod p) : specF a ξ ≤ 1 := by
  unfold specF
  refine Finset.prod_le_one₀ (fun j _ => Real.sqrt_nonneg _) fun j _ => ?_
  have hcos := Real.cos_le_one (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
  calc
    Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

private lemma specG_nonneg {n p : ℕ} (a : Fin n → ZMod p) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (ξ : ZMod p) : 0 ≤ specG a μ ξ :=
  Finset.prod_nonneg fun j _ => by
    have := Real.neg_one_le_cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith

private lemma specG_le_one {n p : ℕ} (a : Fin n → ZMod p) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 4)
    (ξ : ZMod p) : specG a μ ξ ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => by
    have := Real.neg_one_le_cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith) fun j _ => by
    have := Real.cos_le_one (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ))
    nlinarith

theorem prove_claim_8 : claim_8 := by
  classical
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0
  set μ : ℝ := 1 / 4 - ε₀ / 100
  have hμ0 : 0 < μ := by simp only [μ]; linarith
  have hμ1 : μ < 1 / 4 := by simp only [μ]; linarith
  have h1m4μ : 1 - 4 * μ = ε₀ / 25 := by simp only [μ]; ring
  set ε₂_max : ℝ := min (1 / 2) ((ε₁ / 2) ^ (25 / ε₀))
  have hε₂max_pos : 0 < ε₂_max := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨ε₂_max, hε₂max_pos, fun ε₂ hε₂0 hε₂lt => ?_⟩
  have hε₂_half : ε₂ < 1 / 2 := lt_of_lt_of_le hε₂lt (min_le_left _ _)
  have hε₂_lt1 : ε₂ < 1 := by linarith
  have hε₂_pow : ε₂ ^ (1 - 4 * μ) < ε₁ / 2 := by
    rw [h1m4μ]
    have hlt := lt_of_lt_of_le hε₂lt (min_le_right _ _)
    have hpow := Real.rpow_lt_rpow hε₂0.le hlt (show 0 < ε₀ / 25 by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : 25 / ε₀ * (ε₀ / 25) = 1 := by field_simp
    simpa [hexp] using hpow
  set c128 : ℝ := Real.exp (-128 * Real.log (ε₂⁻¹))
  have hc128_pos : 0 < c128 := Real.exp_pos _
  set C₁ : ℝ := 4 * c128⁻¹ * ε₁⁻¹
  set C₂ : ℝ := (ε₁ * ε₂)⁻¹
  set C₀ : ℝ := max (max (max C₁ C₂) (C₁ * C₂)) 4
  set C : ℕ := Nat.ceil C₀
  have hC_ge_C₀ : C₀ ≤ (C : ℝ) := Nat.le_ceil C₀
  have hC1_le : C₁ ≤ (C : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hC_ge_C₀
  have hC2_le : C₂ ≤ (C : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hC_ge_C₀
  have hC12_le : C₁ * C₂ ≤ (C : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC_ge_C₀
  have hC4_le : (4 : ℝ) ≤ (C : ℝ) := le_trans (le_max_right _ _) hC_ge_C₀
  have hCge1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ (C : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨C, hCge1, fun n hn p _ hp dnum hd1 hd2 V a hV hexcep hVa => ?_⟩
  have h2 := two_lt_p_of_combGrassmannian hn hp hV
  have hV' := mem_combGrassmannian.mp hV
  set dpm : ℝ := (dnum : ℝ) / (n : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hprobX_ub : probXIn n p V ≤ (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
    rw [probXIn_eq_card_cube_div h2.2]
    have hdiv : (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ dpm / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hV'.2.2 (by positivity)
    have heq : (2 : ℝ) ^ dpm / (2 : ℝ) ^ n = (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rwa [heq] at hdiv
  have hprobX_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) < probXIn n p V := by
    rw [probXIn_eq_card_cube_div h2.2]
    have hdiv : (2 : ℝ) ^ (dpm - 1 / (n : ℝ)) / (2 : ℝ) ^ n <
        (((pmCube n p).filter (· ∈ V)).card : ℝ) / (2 : ℝ) ^ n :=
      div_lt_div_of_pos_right hV'.2.1 (by positivity)
    have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1r (by linarith)
      calc
        (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / (n : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have heq : (2 : ℝ) ^ (dpm - 1 / (n : ℝ)) / (2 : ℝ) ^ n =
        (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq] at hdiv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2inv (by positivity)) hdiv
  have hprobY_ub : probYIn n p μ V ≤ ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) := by
    have hex : ε₁ * probYIn n p μ V ≤ probXIn n p V := hexcep
    have hle := hex.trans hprobX_ub
    calc
      probYIn n p μ V = ε₁⁻¹ * (ε₁ * probYIn n p μ V) := by field_simp
      _ ≤ ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε₁0.le)
  have hf_le_g : ∀ ξ : ZMod p, specF a ξ ≤ specG a μ ξ := fun ξ => by
    have h1 := prove_claim_7 n p a μ hμ0 hμ1 ξ
    have h2' : (specG a μ ξ) ^ (1 / (4 * μ)) ≤ (specG a μ ξ) ^ (1 : ℝ) := by
      by_cases hg0 : specG a μ ξ = 0
      · rw [hg0, Real.zero_rpow (by positivity), Real.zero_rpow one_ne_zero]
      · have hg_pos : 0 < specG a μ ξ := lt_of_le_of_ne (specG_nonneg a hμ0 hμ1 ξ) (Ne.symm hg0)
        exact Real.rpow_le_rpow_of_exponent_ge hg_pos (specG_le_one a hμ0 hμ1 ξ)
          (by rw [le_div_iff₀ (by positivity)]; linarith)
    simpa using h1.trans h2'
  have hf4μ_le_g : ∀ ξ : ZMod p, (specF a ξ) ^ (4 * μ) ≤ specG a μ ξ := fun ξ => by
    have h1 := prove_claim_7 n p a μ hμ0 hμ1 ξ
    have hpow := Real.rpow_le_rpow (specF_nonneg a ξ) h1 (by positivity : 0 ≤ 4 * μ)
    rw [← Real.rpow_mul (specG_nonneg a hμ0 hμ1 ξ)] at hpow
    have hexp : 1 / (4 * μ) * (4 * μ) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  set Λ := spectrum a ε₂
  have hsum_out : (1 / (p : ℝ)) * ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ ≤
      ε₂ ^ (1 - 4 * μ) * probYIn n p μ V := by
    rw [probYIn_eq_avg_specG μ V a hVa]
    rw [← mul_assoc, mul_comm (ε₂ ^ (1 - 4 * μ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    calc
      ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ
        ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), ε₂ ^ (1 - 4 * μ) * specG a μ ξ := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          have hlt : specF a ξ < ε₂ := by
            have hnot : ξ ∉ Λ := (Finset.mem_filter.mp hξ).2
            simp only [Λ, spectrum, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hsplit : specF a ξ = (specF a ξ) ^ (1 - 4 * μ) * (specF a ξ) ^ (4 * μ) := by
            by_cases hf0 : specF a ξ = 0
            · rw [hf0, Real.zero_rpow (by linarith), zero_mul]
            · rw [← Real.rpow_add (lt_of_le_of_ne (specF_nonneg a ξ) (Ne.symm hf0))]
              ring_nf; exact (Real.rpow_one _).symm
          rw [hsplit]
          exact mul_le_mul (Real.rpow_le_rpow (specF_nonneg a ξ) hlt.le (by linarith))
            (hf4μ_le_g ξ) (Real.rpow_nonneg (specF_nonneg a ξ) _) (by positivity)
      _ ≤ ∑ ξ : ZMod p, ε₂ ^ (1 - 4 * μ) * specG a μ ξ :=
          Finset.sum_le_univ_sum_of_nonneg fun ξ =>
            mul_nonneg (by positivity) (specG_nonneg a hμ0 hμ1 ξ)
  have hsum_split : (∑ ξ : ZMod p, specF a ξ) =
      (∑ ξ ∈ Λ, specF a ξ) + (∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p))
      (fun ξ => ξ ∈ Λ) (fun ξ => specF a ξ)
    have hfilt : Finset.univ.filter (fun ξ => ξ ∈ Λ) = Λ := by ext x; simp
    rw [hfilt] at hpart
    exact hpart.symm
  have hsum_in_lb : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ ∑ ξ ∈ Λ, specF a ξ := by
    have havgF := probXIn_le_avg_specF h2.2 V a hVa
    have hout_le : (1 / (p : ℝ)) * ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ Λ), specF a ξ ≤
        (1 / 2 : ℝ) * probXIn n p V := by
      have h1 : ε₂ ^ (1 - 4 * μ) * probYIn n p μ V ≤ (ε₁ / 2) * probYIn n p μ V :=
        mul_le_mul_of_nonneg_right hε₂_pow.le
          (Finset.sum_nonneg fun y _ => by split_ifs; exact tritVecWeight_nonneg hμ0 hμ1 y; exact le_refl 0)
      have h2' : (ε₁ / 2) * probYIn n p μ V ≤ (1 / 2 : ℝ) * probXIn n p V := by
        have hex : ε₁ * probYIn n p μ V ≤ probXIn n p V := hexcep
        linarith
      exact hsum_out.trans (h1.trans h2')
    have hin : (1 / 2 : ℝ) * probXIn n p V ≤ (1 / (p : ℝ)) * ∑ ξ ∈ Λ, specF a ξ := by
      rw [hsum_split, mul_add] at havgF
      linarith
    have hlb2 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) ≤ (1 / (p : ℝ)) * ∑ ξ ∈ Λ, specF a ξ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlb2 hp_pos.le
    have hsimp : (1 / (p : ℝ)) * (∑ ξ ∈ Λ, specF a ξ) * (p : ℝ) = ∑ ξ ∈ Λ, specF a ξ := by
      field_simp
    linarith
  have hΛ_lb : (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ (Λ.card : ℝ) := by
    calc
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) ≤ ∑ ξ ∈ Λ, specF a ξ := hsum_in_lb
      _ ≤ ∑ _ξ ∈ Λ, (1 : ℝ) := Finset.sum_le_sum fun ξ _ => specF_le_one a ξ
      _ = (Λ.card : ℝ) := by simp
  have hΛ_ub_C2 : (Λ.card : ℝ) ≤ C₂ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
    have h1 : ε₂ * (Λ.card : ℝ) ≤ ∑ ξ ∈ Λ, specF a ξ := by
      calc
        ε₂ * (Λ.card : ℝ) = ∑ _ξ ∈ Λ, ε₂ := by simp [mul_comm]
        _ ≤ ∑ ξ ∈ Λ, specF a ξ := Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.mp hξ).2
    have h2' : ∑ ξ ∈ Λ, specF a ξ ≤ ∑ ξ : ZMod p, specG a μ ξ := by
      calc
        ∑ ξ ∈ Λ, specF a ξ ≤ ∑ ξ ∈ Λ, specG a μ ξ := Finset.sum_le_sum fun ξ _ => hf_le_g ξ
        _ ≤ ∑ ξ : ZMod p, specG a μ ξ := Finset.sum_le_univ_sum_of_nonneg fun ξ => specG_nonneg a hμ0 hμ1 ξ
    have h3 : ∑ ξ : ZMod p, specG a μ ξ = (p : ℝ) * probYIn n p μ V := by
      rw [probYIn_eq_avg_specG μ V a hVa]
      field_simp
    have h4 : ε₂ * (Λ.card : ℝ) ≤ (p : ℝ) * (ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm))) :=
      h1.trans (h2'.trans (h3.le.trans (mul_le_mul_of_nonneg_left hprobY_ub hp_pos.le)))
    have h5 := (le_div_iff₀' hε₂0).mpr h4
    refine h5.trans_eq ?_
    simp only [C₂]
    field_simp
  have hΛ_dist : ∀ ξ ∈ Λ,
      ∑ j : Fin n, (distInt (((a j * ξ).val : ℝ) / (p : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) * Real.log (ε₂⁻¹) := by
    intro ξ hξ
    have hfe : ε₂ ≤ specF a ξ := (Finset.mem_filter.mp hξ).2
    have hle := hfe.trans (specF_le_exp_neg_two_sum a ξ)
    have hlog := Real.log_le_log hε₂0 hle
    rw [Real.log_exp] at hlog
    rw [Real.log_inv]
    linarith
  have h4Λ_g : ∀ ξ ∈ iterSum Λ 4, c128 ≤ specG a μ ξ := by
    intro ξ hξ
    have h4eq : iterSum Λ 4 = ((Λ + Λ) + Λ) + Λ := by
      change ((iterSum Λ 1 + Λ) + Λ) + Λ = _
      rw [iterSum_one]
    rw [h4eq] at hξ
    rcases Finset.mem_add.mp hξ with ⟨u123, hu123, ξ₄, hξ₄, rfl⟩
    rcases Finset.mem_add.mp hu123 with ⟨u12, hu12, ξ₃, hξ₃, rfl⟩
    rcases Finset.mem_add.mp hu12 with ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    have hsum_le : ∑ j : Fin n, (distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ))) ^ 2 ≤
        8 * Real.log (ε₂⁻¹) := by
      have hterm : ∀ j : Fin n,
          (distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ))) ^ 2 ≤
          4 * ((distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))) ^ 2) := by
        intro j
        have htri : distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ)) ≤
            distInt (((a j * ξ₁).val : ℝ) / (p : ℝ)) +
            distInt (((a j * ξ₂).val : ℝ) / (p : ℝ)) +
            distInt (((a j * ξ₃).val : ℝ) / (p : ℝ)) +
            distInt (((a j * ξ₄).val : ℝ) / (p : ℝ)) := by
          have hmul : a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄) =
              ((a j * ξ₁ + a j * ξ₂) + a j * ξ₃) + a j * ξ₄ := by ring
          rw [hmul]
          have t1 := distInt_zmod_add_le ((a j * ξ₁ + a j * ξ₂) + a j * ξ₃) (a j * ξ₄)
          have t2 := distInt_zmod_add_le (a j * ξ₁ + a j * ξ₂) (a j * ξ₃)
          have t3 := distInt_zmod_add_le (a j * ξ₁) (a j * ξ₂)
          linarith
        have hsq := pow_le_pow_left₀ (distInt_nonneg _) htri 2
        set d1 := distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))
        set d2 := distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))
        set d3 := distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))
        set d4 := distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))
        have hcs : (d1 + d2 + d3 + d4) ^ 2 ≤ 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) := by
          have hdiff : 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - (d1 + d2 + d3 + d4) ^ 2 =
              (d1 - d2) ^ 2 + (d1 - d3) ^ 2 + (d1 - d4) ^ 2 +
              (d2 - d3) ^ 2 + (d2 - d4) ^ 2 + (d3 - d4) ^ 2 := by ring
          linarith [sq_nonneg (d1 - d2), sq_nonneg (d1 - d3), sq_nonneg (d1 - d4),
            sq_nonneg (d2 - d3), sq_nonneg (d2 - d4), sq_nonneg (d3 - d4)]
        exact hsq.trans hcs
      calc
        ∑ j : Fin n, (distInt (((a j * (ξ₁ + ξ₂ + ξ₃ + ξ₄)).val : ℝ) / (p : ℝ))) ^ 2
          ≤ ∑ j : Fin n, 4 * ((distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))) ^ 2 +
               (distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))) ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 4 * ((∑ j, (distInt (((a j * ξ₁).val : ℝ) / (p : ℝ))) ^ 2) +
                 (∑ j, (distInt (((a j * ξ₂).val : ℝ) / (p : ℝ))) ^ 2) +
                 (∑ j, (distInt (((a j * ξ₃).val : ℝ) / (p : ℝ))) ^ 2) +
                 (∑ j, (distInt (((a j * ξ₄).val : ℝ) / (p : ℝ))) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 4 * ((1 / 2) * Real.log (ε₂⁻¹) + (1 / 2) * Real.log (ε₂⁻¹) +
                 (1 / 2) * Real.log (ε₂⁻¹) + (1 / 2) * Real.log (ε₂⁻¹)) := by
            linarith [hΛ_dist ξ₁ hξ₁, hΛ_dist ξ₂ hξ₂, hΛ_dist ξ₃ hξ₃, hΛ_dist ξ₄ hξ₄]
        _ = 8 * Real.log (ε₂⁻¹) := by ring
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_16_sum_le_specG a hμ0 hμ1 _)
  have h4Λ_ub : ((iterSum Λ 4).card : ℝ) ≤ C₁ * (Λ.card : ℝ) := by
    have h1 : c128 * ((iterSum Λ 4).card : ℝ) ≤ ∑ ξ ∈ iterSum Λ 4, specG a μ ξ := by
      calc
        c128 * ((iterSum Λ 4).card : ℝ) = ∑ _ξ ∈ iterSum Λ 4, c128 := by simp [mul_comm]
        _ ≤ ∑ ξ ∈ iterSum Λ 4, specG a μ ξ := Finset.sum_le_sum h4Λ_g
    have h2' : ∑ ξ ∈ iterSum Λ 4, specG a μ ξ ≤ ∑ ξ : ZMod p, specG a μ ξ :=
      Finset.sum_le_univ_sum_of_nonneg fun ξ => specG_nonneg a hμ0 hμ1 ξ
    have h3 : ∑ ξ : ZMod p, specG a μ ξ = (p : ℝ) * probYIn n p μ V := by
      rw [probYIn_eq_avg_specG μ V a hVa]
      field_simp
    have h4 : ((iterSum Λ 4).card : ℝ) ≤
        c128⁻¹ * ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
      have hle := h1.trans (h2'.trans (h3.le.trans (mul_le_mul_of_nonneg_left hprobY_ub hp_pos.le)))
      have hdiv := (le_div_iff₀' hc128_pos).mpr hle
      refine hdiv.trans_eq ?_
      rw [div_eq_inv_mul]
      ring
    calc
      ((iterSum Λ 4).card : ℝ) ≤ c128⁻¹ * ε₁⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := h4
      _ = C₁ * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := by simp only [C₁]; ring
      _ ≤ C₁ * (Λ.card : ℝ) := mul_le_mul_of_nonneg_left hΛ_lb (by simp only [C₁]; positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hCinv : (C : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCinv (by positivity)) hp_pos.le).trans hΛ_lb
  · exact hΛ_ub_C2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity)) hp_pos.le)
  · intro k hk
    have h4Λ_max : ((iterSum Λ 4).card : ℝ) ≤ (max C₁ 1) * (Λ.card : ℝ) :=
      h4Λ_ub.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (Nat.cast_nonneg _))
    have hruzsa := prove_claim_6 (ZMod p) Λ (max C₁ 1) (le_max_right C₁ 1)
      (spectrum_symm a ε₂) h4Λ_max k hk
    have hmax_le_C : max C₁ 1 ≤ (C : ℝ) := max_le hC1_le (by linarith)
    have hchoose_le : realChoose (max C₁ 1 + (k : ℝ) - 3) (k - 2) ≤
        (Nat.choose (C + k - 3) (k - 2) : ℝ) := by
      rw [← realChoose_nat_eq]
      refine realChoose_mono ?_ ?_
      · have hcast : ((C + k - 3 : ℕ) : ℝ) = (C : ℝ) + (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
        rw [hcast]
        linarith
      · have hcast : ((k - 2 : ℕ) : ℝ) - 1 = (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        have : (1 : ℝ) ≤ max C₁ 1 := le_max_right _ _
        linarith
    have hmax_mul_C2 : max C₁ 1 * C₂ ≤ (C : ℝ) := by
      rw [max_mul_of_nonneg _ _ (by simp only [C₂]; positivity)]
      exact max_le hC12_le (by simpa using hC2_le)
    calc
      ((iterSum Λ k).card : ℝ)
        ≤ realChoose (max C₁ 1 + (k : ℝ) - 3) (k - 2) * max C₁ 1 * (Λ.card : ℝ) := hruzsa
      _ ≤ (Nat.choose (C + k - 3) (k - 2) : ℝ) * max C₁ 1 *
            (C₂ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hchoose_le (by positivity)) hΛ_ub_C2
            (Nat.cast_nonneg _) (by positivity)
      _ = (Nat.choose (C + k - 3) (k - 2) : ℝ) * (max C₁ 1 * C₂) *
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by ring
      _ ≤ (Nat.choose (C + k - 3) (k - 2) : ℝ) * (C : ℝ) *
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_mul_C2 (Nat.cast_nonneg _))
              (by positivity))
            hp_pos.le

/-! #### Proof of claim_9 (Lemma 7.4 - Bohr set doubling bound) -/

private noncomputable def hFun {p : ℕ} (Λ : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  ((Λ.card : ℂ))⁻¹ * ∑ ξ ∈ Λ, ep p (x * ξ)

private lemma norm_hFun_le_one {p : ℕ} [Fact p.Prime] {Λ : Finset (ZMod p)} (hΛ : Λ.Nonempty)
    (x : ZMod p) : ‖hFun Λ x‖ ≤ 1 := by
  unfold hFun
  have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (Λ.card : ℝ)⁻¹ * ‖∑ ξ ∈ Λ, ep p (x * ξ)‖
      ≤ (Λ.card : ℝ)⁻¹ * ∑ ξ ∈ Λ, ‖ep p (x * ξ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
    _ = (Λ.card : ℝ)⁻¹ * (Λ.card : ℝ) := by simp [norm_ep]
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

private lemma norm_hFun_sq_eq {p : ℕ} [Fact p.Prime] {Λ : Finset (ZMod p)} (hΛ : Λ.Nonempty)
    (x : ZMod p) :
    ‖hFun Λ x‖ ^ 2 = (1 / ((Λ.card : ℝ) ^ 2)) *
      ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, Real.cos (2 * Real.pi * ((x * (ξ - ξ')).val : ℝ) / (p : ℝ)) := by
  have h1 : (‖hFun Λ x‖ ^ 2 : ℝ) = (hFun Λ x * starRingEnd ℂ (hFun Λ x)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1]
  unfold hFun
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  have hprod : ((Λ.card : ℂ)⁻¹ * ∑ ξ ∈ Λ, ep p (x * ξ)) *
      ((Λ.card : ℂ)⁻¹ * ∑ ξ' ∈ Λ, starRingEnd ℂ (ep p (x * ξ'))) =
      (((Λ.card : ℝ) ^ 2)⁻¹ : ℝ) *
        ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ep p (x * (ξ - ξ')) := by
    rw [mul_mul_mul_comm, ← mul_inv, ← sq, Finset.sum_mul]
    have hinv : ((Λ.card : ℂ) ^ 2)⁻¹ = ((((Λ.card : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [star_ep, ← ep_add]
    congr 1
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.re_sum]
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ξ' _ => ep_re _

private lemma parseval_hFun {p : ℕ} [Fact p.Prime] {Λ : Finset (ZMod p)} (hΛ : Λ.Nonempty) :
    ∑ x : ZMod p, ‖hFun Λ x‖ ^ 2 = (p : ℝ) / (Λ.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  have hsum_c : (∑ x : ZMod p, ((‖hFun Λ x‖ ^ 2 : ℝ) : ℂ)) = (((p : ℝ) / (Λ.card : ℝ) : ℝ) : ℂ) := by
    have hterm : ∀ x : ZMod p, ((‖hFun Λ x‖ ^ 2 : ℝ) : ℂ) =
        ((Λ.card : ℂ) ^ 2)⁻¹ * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ep p ((ξ - ξ') * x) := by
      intro x
      have h1 : ((‖hFun Λ x‖ ^ 2 : ℝ) : ℂ) = hFun Λ x * starRingEnd ℂ (hFun Λ x) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      unfold hFun
      rw [map_mul, map_inv₀, map_natCast, map_sum, mul_mul_mul_comm, ← mul_inv, ← sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ' _ => ?_
      rw [star_ep, ← ep_add]
      congr 1; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∑ ξ ∈ Λ, ∑ x : ZMod p, ∑ ξ' ∈ Λ, ep p ((ξ - ξ') * x) = (Λ.card : ℂ) * (p : ℂ) := by
      calc
        ∑ ξ ∈ Λ, ∑ x : ZMod p, ∑ ξ' ∈ Λ, ep p ((ξ - ξ') * x)
          = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ∑ x : ZMod p, ep p ((ξ - ξ') * x) :=
            Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
        _ = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, if ξ - ξ' = 0 then (p : ℂ) else 0 := by
            simp_rw [sum_ep_mul]
        _ = ∑ ξ ∈ Λ, (p : ℂ) := by
            refine Finset.sum_congr rfl fun ξ hξ => ?_
            have hiff : ∀ ξ' : ZMod p, ξ - ξ' = 0 ↔ ξ' = ξ := fun ξ' => by
              rw [sub_eq_zero, eq_comm]
            simp_rw [hiff]
            simp [hξ]
        _ = (Λ.card : ℂ) * (p : ℂ) := by simp
    rw [hinner]
    have hcard_ne : (Λ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.card_pos.ne'
    push_cast
    field_simp
  have hre := congrArg Complex.re hsum_c
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

private lemma bohrNorm_add_le {p : ℕ} [Fact p.Prime] (Λ : Finset (ZMod p)) (x y : ZMod p) :
    bohrNorm Λ (x + y) ≤ bohrNorm Λ x + bohrNorm Λ y := by
  unfold bohrNorm
  by_cases hΛ : Λ = ∅
  · subst hΛ; simp only [Finset.card_empty, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, Finset.sum_empty, mul_zero, Real.sqrt_zero, add_zero,
      le_refl]
  · have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hΛ).card_pos
    let u : ZMod p × ZMod p → ℝ := fun q => distInt (((x * (q.1 - q.2)).val : ℝ) / (p : ℝ))
    let v : ZMod p × ZMod p → ℝ := fun q => distInt (((y * (q.1 - q.2)).val : ℝ) / (p : ℝ))
    let w : ZMod p × ZMod p → ℝ := fun q => distInt ((((x + y) * (q.1 - q.2)).val : ℝ) / (p : ℝ))
    have hprod_sum : ∀ f : ZMod p × ZMod p → ℝ,
        ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, f (ξ, ξ') = ∑ q ∈ Λ ×ˢ Λ, f q := fun f =>
      (Finset.sum_product Λ Λ f).symm
    change Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (w (ξ, ξ')) ^ 2) ≤
      Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (u (ξ, ξ')) ^ 2) +
      Real.sqrt ((1 / ((Λ.card : ℝ) ^ 2)) * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (v (ξ, ξ')) ^ 2)
    rw [hprod_sum (fun q => (w q) ^ 2), hprod_sum (fun q => (u q) ^ 2),
      hprod_sum (fun q => (v q) ^ 2)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hw_le : ∀ q ∈ Λ ×ˢ Λ, w q ≤ u q + v q := fun q _ => by
      have : (x + y) * (q.1 - q.2) = x * (q.1 - q.2) + y * (q.1 - q.2) := by ring
      simpa only [w, u, v, this] using distInt_zmod_add_le (x * (q.1 - q.2)) (y * (q.1 - q.2))
    have hsum_w : ∑ q ∈ Λ ×ˢ Λ, (w q) ^ 2 ≤ ∑ q ∈ Λ ×ˢ Λ, (u q + v q) ^ 2 :=
      Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (distInt_nonneg _) (hw_le q hq) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Λ ×ˢ Λ) u v
    have hcs_sqrt : ∑ q ∈ Λ ×ˢ Λ, u q * v q ≤
        Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) * Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2) := by
      have h1 : (∑ q ∈ Λ ×ˢ Λ, u q * v q) ≤ |∑ q ∈ Λ ×ˢ Λ, u q * v q| := le_abs_self _
      rw [← Real.sqrt_sq_eq_abs] at h1
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact h1.trans (Real.sqrt_le_sqrt hcs)
    have hsq : ∑ q ∈ Λ ×ˢ Λ, (u q + v q) ^ 2 ≤
        (Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) + Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2)) ^ 2 := by
      have hexp : ∑ q ∈ Λ ×ˢ Λ, (u q + v q) ^ 2 =
          (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) + 2 * (∑ q ∈ Λ ×ˢ Λ, u q * v q) + (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2) := by
        simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      linarith
    calc
      Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (w q) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) +
            Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt (hsum_w.trans hsq)
      _ = Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (u q) ^ 2) + Real.sqrt (∑ q ∈ Λ ×ˢ Λ, (v q) ^ 2) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sum_norm_hFun_pow_ge {p : ℕ} [Fact p.Prime] {Λ : Finset (ZMod p)} (hΛ : Λ.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) :
    (p : ℝ) / ((iterSum Λ k).card : ℝ) ≤ ∑ x : ZMod p, ‖hFun Λ x‖ ^ (2 * k) := by
  classical
  have hcard_pos : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  have hkΛ_ne : (iterSum Λ k).Nonempty := by
    rcases hΛ with ⟨ξ0, hξ0⟩
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact ⟨ξ0, by rw [iterSum_one]; exact hξ0⟩
      | succ k' =>
        rcases ih (by omega) with ⟨u, hu⟩
        exact ⟨u + ξ0, by rw [iterSum]; exact Finset.mem_add.mpr ⟨u, hu, ξ0, hξ0, rfl⟩⟩
  have hkΛ_pos : (0 : ℝ) < ((iterSum Λ k).card : ℝ) := Nat.cast_pos.mpr hkΛ_ne.card_pos
  let rk : ZMod p → ℕ := fun ξ =>
    (Fintype.piFinset (fun _ : Fin k => Λ)).filter (fun t => ∑ i : Fin k, t i = ξ) |>.card
  have hrk_supp : ∀ t ∈ Fintype.piFinset (fun _ : Fin k => Λ), ∑ i : Fin k, t i ∈ iterSum Λ k := by
    intro t ht
    have ht' : ∀ i : Fin k, t i ∈ Λ := Fintype.mem_piFinset.mp ht
    clear hΛ hkΛ_ne hkΛ_pos hcard_pos hk rk ht
    induction k with
    | zero => simp [iterSum]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, iterSum]
      exact Finset.mem_add.mpr ⟨∑ i : Fin k, t i.castSucc, ih (fun i => t i.castSucc) (fun i => ht' i.castSucc),
        t (Fin.last k), ht' (Fin.last k), rfl⟩
  have hrk_sum : ∑ ξ ∈ iterSum Λ k, (rk ξ : ℝ) = (Λ.card : ℝ) ^ k := by
    have hnat : ∑ ξ ∈ iterSum Λ k, rk ξ = (Fintype.piFinset (fun _ : Fin k => Λ)).card := by
      simp only [rk]
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, ht, _⟩; exact ht
        · intro ht; exact ⟨∑ i, t i, hrk_supp t ht, ht, rfl⟩
      · intro ξ₁ _ ξ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpi : (Fintype.piFinset (fun _ : Fin k => Λ)).card = Λ.card ^ k := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpi] at hnat
    exact_mod_cast hnat
  have hcs : ((Λ.card : ℝ) ^ k) ^ 2 ≤ ((iterSum Λ k).card : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 := by
    rw [← hrk_sum]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (iterSum Λ k) (fun _ => (1 : ℝ)) (fun ξ => (rk ξ : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.sum_le_univ_sum_of_nonneg fun ξ => sq_nonneg _
  have hplanch : ∑ x : ZMod p, ((Λ.card : ℝ) ^ (2 * k) * ‖hFun Λ x‖ ^ (2 * k)) =
      (p : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 := by
    have hpow_c : ∀ x : ZMod p, ((((Λ.card : ℝ) ^ k : ℝ) : ℂ) * (hFun Λ x) ^ k) =
        ∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ) := by
      intro x
      unfold hFun
      rw [mul_pow, inv_pow, ← mul_assoc]
      have hcard_ne : (Λ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.card_pos.ne'
      have hcancel : (((Λ.card : ℝ) ^ k : ℝ) : ℂ) * ((Λ.card : ℂ) ^ k)⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ (pow_ne_zero k hcard_ne)
      rw [hcancel, one_mul]
      have hexp : (∑ ξ ∈ Λ, ep p (x * ξ)) ^ k =
          ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Λ), ep p (x * ∑ i : Fin k, t i) := by
        have h1 : (∑ ξ ∈ Λ, ep p (x * ξ)) ^ k =
            ∏ _i : Fin k, ∑ ξ ∈ Λ, ep p (x * ξ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h1, Finset.prod_sum]
        -- Finset.prod_sum gives ∑ t ∈ Finset.univ.pi (fun _ => Λ), ...
        -- Match with Fintype.piFinset via Finset.sum_bij
        refine Finset.sum_bij (fun t ht => fun i => t i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
        · intro t ht
          exact Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp ht i (Finset.mem_univ i)
        · intro t₁ _ t₂ _ heq
          funext i hi
          exact congrFun heq i
        · intro t ht
          refine ⟨fun i _ => t i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp ht i, rfl⟩
        · intro t _
          rw [Finset.mul_sum, ep_sum]
          rw [Finset.prod_attach (s := (Finset.univ : Finset (Fin k)))
            (f := fun i => ep p (x * t i (Finset.mem_univ i)))]
      rw [hexp]
      have hgroup : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Λ), ep p (x * ∑ i : Fin k, t i) =
          ∑ ξ : ZMod p, ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => Λ)).filter (fun t => ∑ i : Fin k, t i = ξ),
            ep p (x * ξ) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun (t : Fin k → ZMod p) => ∑ i : Fin k, t i)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2]
      rw [hgroup]
      refine Finset.sum_congr rfl fun ξ _ => by simp [rk]
    have hsum_c : (∑ x : ZMod p, (((Λ.card : ℝ) ^ (2 * k) * ‖hFun Λ x‖ ^ (2 * k) : ℝ) : ℂ)) =
        (((p : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ x : ZMod p, (((Λ.card : ℝ) ^ (2 * k) * ‖hFun Λ x‖ ^ (2 * k) : ℝ) : ℂ) =
          (∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ)) *
          starRingEnd ℂ (∑ ξ' : ZMod p, (rk ξ' : ℂ) * ep p (x * ξ')) := by
        intro x
        rw [← hpow_c x, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hcard_pos.le k), mul_pow,
          ← pow_mul, ← pow_mul, mul_comm k 2]
      simp_rw [hterm]
      have hexpand : ∀ x : ZMod p,
          (∑ ξ : ZMod p, (rk ξ : ℂ) * ep p (x * ξ)) *
          starRingEnd ℂ (∑ ξ' : ZMod p, (rk ξ' : ℂ) * ep p (x * ξ')) =
          ∑ ξ : ZMod p, ∑ ξ' : ZMod p, (rk ξ : ℂ) * (rk ξ' : ℂ) * ep p ((ξ - ξ') * x) := by
        intro x
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ' _ => ?_
        rw [map_mul, map_natCast, star_ep]
        calc
          (rk ξ : ℂ) * ep p (x * ξ) * ((rk ξ' : ℂ) * ep p (-(x * ξ')))
            = (rk ξ : ℂ) * (rk ξ' : ℂ) * (ep p (x * ξ) * ep p (-(x * ξ'))) := by ring
          _ = (rk ξ : ℂ) * (rk ξ' : ℂ) * ep p ((ξ - ξ') * x) := by
            rw [← ep_add]; congr 2; ring
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      have hcalc : ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ ξ' : ZMod p,
          (rk ξ : ℂ) * (rk ξ' : ℂ) * ep p ((ξ - ξ') * x) =
          (p : ℂ) * ∑ ξ : ZMod p, (rk ξ : ℂ) ^ 2 := by
        calc
          ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ ξ' : ZMod p,
              (rk ξ : ℂ) * (rk ξ' : ℂ) * ep p ((ξ - ξ') * x)
            = ∑ ξ : ZMod p, ∑ ξ' : ZMod p, ∑ x : ZMod p,
                (rk ξ : ℂ) * (rk ξ' : ℂ) * ep p ((ξ - ξ') * x) :=
              Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
          _ = ∑ ξ : ZMod p, ∑ ξ' : ZMod p,
                (rk ξ : ℂ) * (rk ξ' : ℂ) * (if ξ - ξ' = 0 then (p : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
              rw [← Finset.mul_sum, sum_ep_mul]
          _ = ∑ ξ : ZMod p, (rk ξ : ℂ) * (rk ξ : ℂ) * (p : ℂ) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              have hiff : ∀ ξ' : ZMod p, ξ - ξ' = 0 ↔ ξ' = ξ := fun ξ' => by
                rw [sub_eq_zero, eq_comm]
              simp_rw [hiff]
              simp
          _ = (p : ℂ) * ∑ ξ : ZMod p, (rk ξ : ℂ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ξ _ => by ring
      rw [hcalc]
      push_cast
      rfl
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  rw [← Finset.mul_sum] at hplanch
  have h1 : (p : ℝ) * ((Λ.card : ℝ) ^ k) ^ 2 ≤
      ((iterSum Λ k).card : ℝ) * ((Λ.card : ℝ) ^ (2 * k) * ∑ x : ZMod p, ‖hFun Λ x‖ ^ (2 * k)) := by
    rw [hplanch]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    calc
      (p : ℝ) * ((Λ.card : ℝ) ^ k) ^ 2
        ≤ (p : ℝ) * (((iterSum Λ k).card : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hp_pos.le
      _ = ((iterSum Λ k).card : ℝ) * ((p : ℝ) * ∑ ξ : ZMod p, (rk ξ : ℝ) ^ 2) := by ring
  have hpow2 : ((Λ.card : ℝ) ^ k) ^ 2 = (Λ.card : ℝ) ^ (2 * k) := by
    rw [← pow_mul, mul_comm]
  rw [hpow2] at h1
  have h2 : (p : ℝ) ≤ ((iterSum Λ k).card : ℝ) * ∑ x : ZMod p, ‖hFun Λ x‖ ^ (2 * k) :=
    le_of_mul_le_mul_right (by linarith) (pow_pos hcard_pos (2 * k))
  exact (div_le_iff₀' hkΛ_pos).mpr h2

theorem prove_claim_9 : claim_9 := by
  intro ε₀ hε₀0 hε₀25 ε₁ hε₁0
  obtain ⟨ε₂_max, hε₂max_pos, h8⟩ := prove_claim_8 ε₀ hε₀0 hε₀25 ε₁ hε₁0
  refine ⟨ε₂_max, hε₂max_pos, fun ε₂ hε₂0 hε₂lt => ?_⟩
  obtain ⟨C₀, hC₀ge1, hC₀⟩ := h8 ε₂ hε₂0 hε₂lt
  -- Choose k ≥ 4 depending only on C₀ such that 2 * C₀^2 * (C₀ + k)^C₀ * (1 - 10^(-7))^(2*k - 2) ≤ 1
  set τ : ℝ := 1 - (1 : ℝ) / 10000000
  have hτ0 : 0 < τ := by norm_num [τ]
  have hτ1 : τ < 1 := by norm_num [τ]
  have hτ2_lt1 : τ ^ 2 < 1 := by nlinarith
  have htend : Filter.Tendsto (fun k : ℕ =>
      (2 * (C₀ : ℝ) ^ 2 * (τ ^ 2)⁻¹) * (((C₀ + k : ℕ) : ℝ) ^ C₀ * (τ ^ 2) ^ k))
      Filter.atTop (nhds 0) := by
    have hpoly : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ C₀) * (τ ^ 2) ^ k)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one C₀ (by positivity) hτ2_lt1
    have hshift : Filter.Tendsto (fun k : ℕ => (((k + C₀ : ℕ) : ℝ) ^ C₀) * (τ ^ 2) ^ (k + C₀))
        Filter.atTop (nhds 0) :=
      hpoly.comp (Filter.tendsto_add_atTop_nat C₀)
    have hdiv : Filter.Tendsto (fun k : ℕ =>
        (2 * (C₀ : ℝ) ^ 2 * (τ ^ 2)⁻¹ * ((τ ^ 2) ^ C₀)⁻¹) *
        ((((k + C₀ : ℕ) : ℝ) ^ C₀) * (τ ^ 2) ^ (k + C₀)))
        Filter.atTop (nhds 0) := by
      simpa using hshift.const_mul (2 * (C₀ : ℝ) ^ 2 * (τ ^ 2)⁻¹ * ((τ ^ 2) ^ C₀)⁻¹)
    refine hdiv.congr fun k => ?_
    rw [add_comm k C₀, pow_add]
    have hne : (τ ^ 2) ^ C₀ ≠ 0 := by positivity
    field_simp
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₀, hK₀⟩ := htend 1 zero_lt_one
  set k : ℕ := max K₀ 4
  have hk4 : 4 ≤ k := le_max_right _ _
  have hk_bound : 2 * (C₀ : ℝ) ^ 2 * ((C₀ + k : ℕ) : ℝ) ^ C₀ * τ ^ (2 * k - 2) ≤ 1 := by
    have hdist := hK₀ k (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hpow_eq : τ ^ (2 * k - 2) = (τ ^ 2)⁻¹ * (τ ^ 2) ^ k := by
      have h1 : (τ ^ 2) ^ k = τ ^ (2 * k - 2) * τ ^ 2 := by
        calc
          (τ ^ 2) ^ k = τ ^ (2 * k) := (pow_mul τ 2 k).symm
          _ = τ ^ ((2 * k - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
          _ = τ ^ (2 * k - 2) * τ ^ 2 := pow_add τ _ 2
      rw [h1]
      have hne : τ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [hpow_eq]
    linarith
  set C_lo : ℝ := 2 * (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ)
  set C_hi : ℝ := 4 * (C₀ : ℝ)
  set C : ℝ := max C_lo C_hi
  have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀ge1
  have hC_pos : 0 < C := lt_of_lt_of_le (by simp only [C_hi]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun n hn p _ hp dnum hd1 hd2 V a hV hexcep hVa => ?_⟩
  rcases hC₀ n hn p hp dnum hd1 hd2 V a hV hexcep hVa with ⟨hΛ_lb, hΛ_ub, hkΛ_ub⟩
  set dpm : ℝ := (dnum : ℝ) / (n : ℝ)
  set Λ := spectrum a ε₂
  set A := bohrSet Λ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hΛ_pos : (0 : ℝ) < (Λ.card : ℝ) := lt_of_lt_of_le (by positivity) hΛ_lb
  have hΛ_ne : Λ.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hΛ_pos)
  have h0A : (0 : ZMod p) ∈ A := by
    simp only [A, bohrSet, Finset.mem_filter, Finset.mem_univ, true_and, bohrNorm, zero_mul,
      ZMod.val_zero, Nat.cast_zero, zero_div, distInt, round_zero, Int.cast_zero, sub_zero,
      abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      mul_zero, Real.sqrt_zero]
    norm_num
  have hA_le_AA : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by
    have hsub : A ⊆ A + A := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0A, add_zero x⟩
    exact_mod_cast Finset.card_le_card hsub
  have hAA_ub : ((A + A).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - dpm) := by
    have hnorm_lb : ∀ x ∈ A + A, (1 / 4 : ℝ) ≤ ‖hFun Λ x‖ ^ 2 := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      have h1 : bohrNorm Λ x₁ ≤ 1 / 100 := (Finset.mem_filter.mp hx₁).2
      have h2 : bohrNorm Λ x₂ ≤ 1 / 100 := (Finset.mem_filter.mp hx₂).2
      have h12 : bohrNorm Λ (x₁ + x₂) ≤ 1 / 50 :=
        (bohrNorm_add_le Λ x₁ x₂).trans (by linarith)
      rw [norm_hFun_sq_eq hΛ_ne]
      have hcos_lb : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
          (1 - 100 * (distInt ((((x₁ + x₂) * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) ≤
          ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            Real.cos (2 * Real.pi * (((x₁ + x₂) * (ξ - ξ')).val : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ξ' _ => ?_
        have harg : 2 * Real.pi * (((x₁ + x₂) * (ξ - ξ')).val : ℝ) / (p : ℝ) =
            2 * Real.pi * ((((x₁ + x₂) * (ξ - ξ')).val : ℝ) / (p : ℝ)) := by ring
        rw [harg]
        exact one_sub_100_sq_le_cos _
      have hsq_eq : (bohrNorm Λ (x₁ + x₂)) ^ 2 =
          (1 / ((Λ.card : ℝ) ^ 2)) *
            ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (distInt ((((x₁ + x₂) * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
        unfold bohrNorm
        exact Real.sq_sqrt (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hsim : (1 / ((Λ.card : ℝ) ^ 2)) *
          ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            (1 - 100 * (distInt ((((x₁ + x₂) * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) =
          1 - 100 * (bohrNorm Λ (x₁ + x₂)) ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
        rw [hsq_eq]
        have hne : (Λ.card : ℝ) ≠ 0 := hΛ_pos.ne'
        field_simp
      have hbn2 : (bohrNorm Λ (x₁ + x₂)) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h12 2
      have hstep := mul_le_mul_of_nonneg_left hcos_lb (by positivity : 0 ≤ 1 / ((Λ.card : ℝ) ^ 2))
      rw [hsim] at hstep
      linarith
    have hsum_aa : (1 / 4 : ℝ) * ((A + A).card : ℝ) ≤ (p : ℝ) / (Λ.card : ℝ) := by
      calc
        (1 / 4 : ℝ) * ((A + A).card : ℝ) = ∑ _x ∈ A + A, (1 / 4 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ x ∈ A + A, ‖hFun Λ x‖ ^ 2 := Finset.sum_le_sum hnorm_lb
        _ ≤ ∑ x : ZMod p, ‖hFun Λ x‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = (p : ℝ) / (Λ.card : ℝ) := parseval_hFun hΛ_ne
    have hpdiv : (p : ℝ) / (Λ.card : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) := by
      rw [div_le_iff₀ hΛ_pos]
      have hmul := mul_le_mul_of_nonneg_left hΛ_lb
        (show 0 ≤ (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) by positivity)
      have hsimp : (C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm) *
          ((C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) = (p : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : (C₀ : ℝ) ≠ 0 := hC0_pos.ne'
        have h2 : (2 : ℝ) ^ ((n : ℝ) - dpm) ≠ 0 := by positivity
        field_simp
      linarith
    have h4C0 : 4 * (C₀ : ℝ) ≤ C := le_max_right C_lo C_hi
    calc
      ((A + A).card : ℝ) ≤ 4 * ((p : ℝ) / (Λ.card : ℝ)) := by linarith
      _ ≤ 4 * ((C₀ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - dpm)) := mul_le_mul_of_nonneg_left hpdiv (by norm_num)
      _ = (4 * (C₀ : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - dpm) := by ring
      _ ≤ C * (2 : ℝ) ^ ((n : ℝ) - dpm) := mul_le_mul_of_nonneg_right h4C0 (by positivity)
  have hA_lb : C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ (A.card : ℝ) := by
    have hkΛ_ub_k := hkΛ_ub k hk4
    have hkΛ_pos : (0 : ℝ) < ((iterSum Λ k).card : ℝ) := by
      have : (iterSum Λ k).Nonempty := by
        rcases hΛ_ne with ⟨ξ0, hξ0⟩
        have haux : ∀ m : ℕ, 1 ≤ m → (iterSum Λ m).Nonempty := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            cases m with
            | zero => exact ⟨ξ0, by rw [iterSum_one]; exact hξ0⟩
            | succ m' =>
              rcases ih (by omega) with ⟨u, hu⟩
              exact ⟨u + ξ0, by rw [iterSum]; exact Finset.mem_add.mpr ⟨u, hu, ξ0, hξ0, rfl⟩⟩
        exact haux k (by omega)
      exact Nat.cast_pos.mpr this.card_pos
    have hchoose_poly : (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) ≤ ((C₀ + k : ℕ) : ℝ) ^ C₀ := by
      have hsymm : Nat.choose (C₀ + k - 3) (k - 2) = Nat.choose (C₀ + k - 3) (C₀ - 1) := by
        have hsub : C₀ + k - 3 - (k - 2) = C₀ - 1 := by omega
        rw [← Nat.choose_symm (by omega : k - 2 ≤ C₀ + k - 3), hsub]
      rw [hsymm]
      have hle1 : Nat.choose (C₀ + k - 3) (C₀ - 1) ≤ (C₀ + k - 3) ^ (C₀ - 1) := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
      have hle2 : (C₀ + k - 3) ^ (C₀ - 1) ≤ (C₀ + k) ^ C₀ := by
        calc
          (C₀ + k - 3) ^ (C₀ - 1) ≤ (C₀ + k) ^ (C₀ - 1) := Nat.pow_le_pow_left (by omega) _
          _ ≤ (C₀ + k) ^ C₀ := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hle1.trans hle2
    have hτ_le : τ ^ (2 * k - 2) ≤ (Λ.card : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hratio : ((iterSum Λ k).card : ℝ) ≤
          (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 * (Λ.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hΛ_lb
          (show 0 ≤ (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 by positivity)
        have hsimp : (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 *
            ((C₀ : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) =
            (Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) *
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
          have hne : (C₀ : ℝ) ≠ 0 := hC0_pos.ne'
          field_simp
        linarith
      calc
        τ ^ (2 * k - 2) * (2 * ((iterSum Λ k).card : ℝ))
          ≤ τ ^ (2 * k - 2) * (2 * ((Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) ^ 2 * (Λ.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by norm_num)) (by positivity)
        _ ≤ τ ^ (2 * k - 2) * (2 * (((C₀ + k : ℕ) : ℝ) ^ C₀ * (C₀ : ℝ) ^ 2 * (Λ.card : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hchoose_poly (by positivity))
                  hΛ_pos.le)
                (by norm_num))
              (by positivity)
        _ = (2 * (C₀ : ℝ) ^ 2 * ((C₀ + k : ℕ) : ℝ) ^ C₀ * τ ^ (2 * k - 2)) * (Λ.card : ℝ) := by ring
        _ ≤ 1 * (Λ.card : ℝ) := mul_le_mul_of_nonneg_right hk_bound hΛ_pos.le
        _ = (Λ.card : ℝ) := one_mul _
    set S_hi : Finset (ZMod p) := Finset.univ.filter (fun x => τ ≤ ‖hFun Λ x‖)
    set S_lo : Finset (ZMod p) := Finset.univ.filter (fun x => ¬ τ ≤ ‖hFun Λ x‖)
    have hlo_sum : ∑ x ∈ S_lo, ‖hFun Λ x‖ ^ (2 * k) ≤ (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) := by
      calc
        ∑ x ∈ S_lo, ‖hFun Λ x‖ ^ (2 * k)
          = ∑ x ∈ S_lo, ‖hFun Λ x‖ ^ (2 * k - 2) * ‖hFun Λ x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => by
              rw [← pow_add]; congr 1; omega
        _ ≤ ∑ x ∈ S_lo, τ ^ (2 * k - 2) * ‖hFun Λ x‖ ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt : ‖hFun Λ x‖ < τ := not_le.mp (Finset.mem_filter.mp hx).2
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlt.le _) (sq_nonneg _)
        _ = τ ^ (2 * k - 2) * ∑ x ∈ S_lo, ‖hFun Λ x‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ τ ^ (2 * k - 2) * ∑ x : ZMod p, ‖hFun Λ x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = τ ^ (2 * k - 2) * ((p : ℝ) / (Λ.card : ℝ)) := by rw [parseval_hFun hΛ_ne]
        _ ≤ ((Λ.card : ℝ) / (2 * ((iterSum Λ k).card : ℝ))) * ((p : ℝ) / (Λ.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hτ_le (by positivity)
        _ = (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) := by
            have hne : (Λ.card : ℝ) ≠ 0 := hΛ_pos.ne'
            field_simp
    have hsplit : ∑ x : ZMod p, ‖hFun Λ x‖ ^ (2 * k) =
        (∑ x ∈ S_hi, ‖hFun Λ x‖ ^ (2 * k)) + (∑ x ∈ S_lo, ‖hFun Λ x‖ ^ (2 * k)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => τ ≤ ‖hFun Λ x‖) _).symm
    have hhi_sum : (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) ≤ ∑ x ∈ S_hi, ‖hFun Λ x‖ ^ (2 * k) := by
      have htot := sum_norm_hFun_pow_ge hΛ_ne k (by omega)
      rw [hsplit] at htot
      have hhalf : (p : ℝ) / ((iterSum Λ k).card : ℝ) - (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) =
          (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) := by field_simp; ring
      linarith
    have hShi_card : (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) ≤ (S_hi.card : ℝ) := by
      calc
        (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) ≤ ∑ x ∈ S_hi, ‖hFun Λ x‖ ^ (2 * k) := hhi_sum
        _ ≤ ∑ _x ∈ S_hi, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (norm_hFun_le_one hΛ_ne x)
        _ = (S_hi.card : ℝ) := by simp
    have hShi_sub_A : S_hi ⊆ A := by
      intro x hx
      have hτx : τ ≤ ‖hFun Λ x‖ := (Finset.mem_filter.mp hx).2
      have hsq_lb : τ ^ 2 ≤ ‖hFun Λ x‖ ^ 2 := pow_le_pow_left₀ hτ0.le hτx 2
      have hsq_ub : ‖hFun Λ x‖ ^ 2 ≤ 1 - 8 * (bohrNorm Λ x) ^ 2 := by
        rw [norm_hFun_sq_eq hΛ_ne]
        have hcos_ub : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
            Real.cos (2 * Real.pi * ((x * (ξ - ξ')).val : ℝ) / (p : ℝ)) ≤
            ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
              (1 - 8 * (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) := by
          refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ξ' _ => ?_
          have harg : 2 * Real.pi * ((x * (ξ - ξ')).val : ℝ) / (p : ℝ) =
              2 * Real.pi * (((x * (ξ - ξ')).val : ℝ) / (p : ℝ)) := by ring
          rw [harg]
          exact cos_le_one_sub_eight_sq _
        have hbn_sq : (bohrNorm Λ x) ^ 2 = (1 / ((Λ.card : ℝ) ^ 2)) *
            ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2 := by
          unfold bohrNorm
          exact Real.sq_sqrt (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hsim : (1 / ((Λ.card : ℝ) ^ 2)) *
            ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (1 - 8 * (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2) =
            1 - 8 * (bohrNorm Λ x) ^ 2 := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum]
          rw [hbn_sq]
          have hne : (Λ.card : ℝ) ≠ 0 := hΛ_pos.ne'
          field_simp
        have hstep := mul_le_mul_of_nonneg_left hcos_ub (by positivity : 0 ≤ 1 / ((Λ.card : ℝ) ^ 2))
        rwa [hsim] at hstep
      have hbn2 : (bohrNorm Λ x) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have hτ2 : 1 - 8 * (1 / 100 : ℝ) ^ 2 ≤ τ ^ 2 := by norm_num [τ]
        have hchain : 1 - 8 * (1 / 100 : ℝ) ^ 2 ≤ 1 - 8 * (bohrNorm Λ x) ^ 2 :=
          hτ2.trans (hsq_lb.trans hsq_ub)
        linarith
      have hbn : bohrNorm Λ x ≤ 1 / 100 := by
        have h1 := Real.sqrt_le_sqrt hbn2
        have hnn : 0 ≤ bohrNorm Λ x := by unfold bohrNorm; exact Real.sqrt_nonneg _
        rw [Real.sqrt_sq hnn, Real.sqrt_sq (by norm_num)] at h1
        exact h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hbn⟩
    have hA_ge_Shi : (S_hi.card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hShi_sub_A)
    have hClo_le_C : C_lo ≤ C := le_max_left C_lo C_hi
    have hden_ub : 2 * ((iterSum Λ k).card : ℝ) ≤ C * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by
      calc
        2 * ((iterSum Λ k).card : ℝ)
          ≤ 2 * ((Nat.choose (C₀ + k - 3) (k - 2) : ℝ) * (C₀ : ℝ) *
              (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hkΛ_ub_k (by norm_num)
        _ = C_lo * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) := by simp only [C_lo]; ring
        _ ≤ C * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClo_le_C (by positivity)) hp_pos.le
    have hfrac : C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) ≤ (p : ℝ) / (2 * ((iterSum Λ k).card : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hden_ub
        (show 0 ≤ C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) by positivity)
      have hsimp : C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - dpm) * (C * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (p : ℝ)) =
          (p : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : C ≠ 0 := hC_pos.ne'
        have h2 : (2 : ℝ) ^ ((n : ℝ) - dpm) ≠ 0 := by positivity
        field_simp
      linarith
    exact hfrac.trans (hShi_card.trans hA_ge_Shi)
  exact ⟨hA_lb, hA_le_AA, hAA_ub⟩

end Audit.A2790
