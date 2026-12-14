import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3508

open Matrix Finset

def dualCode {R : Type*} [CommRing R] {n : ℕ} (C : Submodule R (Fin n → R)) :
    Submodule R (Fin n → R) where
  carrier := {y | ∀ x ∈ C, dotProduct x y = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp only [dotProduct_add, ha x hx, hb x hx, add_zero]
  zero_mem' := by
    intro x _
    simp only [dotProduct_zero]
  smul_mem' := by
    intro c a ha x hx
    simp only [dotProduct_smul, ha x hx, smul_zero]

def IsLCD {R : Type*} [CommRing R] {n : ℕ} (C : Submodule R (Fin n → R)) : Prop :=
  C ⊓ dualCode C = ⊥

def IsSelfOrthogonal {R : Type*} [CommRing R] {n : ℕ} (C : Submodule R (Fin n → R)) : Prop :=
  C ≤ dualCode C

def hammingWeight {R : Type*} [Zero R] [DecidableEq R] {n : ℕ} (x : Fin n → R) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

def IsMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, x ≠ 0 → n - Module.finrank F C + 1 ≤ hammingWeight x

def hasMinDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ x ∈ C, x ≠ 0 → d ≤ hammingWeight x) ∧ (∃ x ∈ C, x ≠ 0 ∧ hammingWeight x = d)

def hasMinDistGe {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ hammingWeight x

def rowSpace {R : Type*} [CommRing R] {k n : ℕ} (G : Matrix (Fin k) (Fin n) R) :
    Submodule R (Fin n → R) :=
  Submodule.span R (Set.range fun i => G i)

def orthoSet (n : ℕ) (R : Type*) [CommRing R] : Set (Matrix (Fin n) (Fin n) R) :=
  {A | A * Aᵀ = 1}

def permMat {n : ℕ} {R : Type*} [Semiring R] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => if σ i = j then 1 else 0)

def permSet (n : ℕ) (R : Type*) [Semiring R] : Set (Matrix (Fin n) (Fin n) R) :=
  Set.range (@permMat n R _)

def transvectionPrintedMat {n : ℕ} {R : Type*} [CommRing R] (u : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => u i * u j

noncomputable def thetaVal (F : Type*) [Field F] : F :=
  if ringChar F = 2 then 1 else ((ringChar F - 1) / 2 : ℕ)

def canonVec4 {F : Type*} [Zero F] [One F] (n : ℕ) : Fin n → F :=
  fun i => if i.val < 4 then 1 else 0

noncomputable def tUThetaPrintedMat (n : ℕ) (F : Type*) [Field F] : Matrix (Fin n) (Fin n) F :=
  thetaVal F • transvectionPrintedMat (canonVec4 (F := F) n)

def tAlphaBetaMat {F : Type*} [CommRing F] (n : ℕ) (α β : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then α
    else if i.val = 0 ∧ j.val = 1 then β
    else if i.val = 1 ∧ j.val = 0 then -β
    else if i.val = 1 ∧ j.val = 1 then α
    else if i = j then 1 else 0

def blockDiagD {F : Type*} [CommRing F] (k : ℕ) (α β : Fin (k / 2) → F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j =>
    if h : i.val / 2 < k / 2 ∧ j.val / 2 = i.val / 2 then
      let idx : Fin (k / 2) := ⟨i.val / 2, h.1⟩
      if i.val % 2 = 0 ∧ j.val % 2 = 0 then α idx
      else if i.val % 2 = 0 ∧ j.val % 2 = 1 then β idx
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -β idx
      else α idx
    else if i = j then 1 else 0

def extendTwoCols {F : Type*} [CommRing F] {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (lam : Fin n → F) (hk : k ≤ n) (a b : F) :
    Matrix (Fin k) (Fin (n + 2)) F :=
  Matrix.of fun i j =>
    if h : j.val < n then G i ⟨j.val, h⟩
    else if j.val = n then
      if i.val % 2 = 0 then lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ * a
      else lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ * (-b)
    else
      if i.val % 2 = 0 then lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ * b
      else lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ * a

def matrixProductMap {F : Type*} [CommRing F] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) F) :
    (Fin l → Fin n → F) →ₗ[F] (Fin (m * n) → F) where
  toFun c idx :=
    let p := finProdFinEquiv.symm idx
    ∑ i : Fin l, c i p.2 * A i p.1
  map_add' c₁ c₂ := by
    ext idx
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext idx
    simp [Finset.mul_sum, mul_assoc]

def matrixProductCode {F : Type*} [CommRing F] {l m n : ℕ}
    (C : Fin l → Submodule F (Fin n → F)) (A : Matrix (Fin l) (Fin m) F) :
    Submodule F (Fin (m * n) → F) :=
  Submodule.map (matrixProductMap A) (Submodule.pi Set.univ fun i => C i)

def selfDualProj {F K : Type*} [Field F] [Field K] [Algebra F K] {ℓ n : ℕ}
    (B : Module.Basis (Fin ℓ) F K) :
    (Fin n → K) →ₗ[F] (Fin (n * ℓ) → F) where
  toFun x idx :=
    let p := finProdFinEquiv.symm idx
    B.repr (x p.1) p.2
  map_add' x y := by
    ext idx
    simp
  map_smul' r x := by
    ext idx
    simp

private lemma vecMul_eq_sum_smul {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) (c : Fin k → R) :
    c ᵥ* G = ∑ i : Fin k, c i • G i := by
  ext j
  simp [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma mem_rowSpace_iff {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) (y : Fin n → R) :
    y ∈ rowSpace G ↔ ∃ c : Fin k → R, c ᵥ* G = y := by
  rw [rowSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, vecMul_eq_sum_smul G c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (vecMul_eq_sum_smul G c).symm⟩

private lemma mem_dualCode_rowSpace_iff {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) (y : Fin n → R) :
    y ∈ dualCode (rowSpace G) ↔ G *ᵥ y = 0 := by
  constructor
  · intro hy
    ext i
    exact hy (G i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hy x hx
    rw [mem_rowSpace_iff] at hx
    rcases hx with ⟨c, rfl⟩
    rw [← Matrix.dotProduct_mulVec, hy, dotProduct_zero]

private lemma mulVec_vecMul_eq_mul_transpose {R : Type*} [CommRing R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) (c : Fin k → R) :
    G *ᵥ (c ᵥ* G) = (G * Gᵀ) *ᵥ c := by
  ext i
  simp only [mulVec, vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  trans ∑ j : Fin n, ∑ r : Fin k, G i j * (c r * G r j)
  · simp [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma linearIndependent_of_mul_transpose_det_ne_zero {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hdet : (G * Gᵀ).det ≠ 0) :
    LinearIndependent F (fun i => G i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvc : c ᵥ* G = 0 := by
    rw [vecMul_eq_sum_smul]
    exact hc
  have hmul : (G * Gᵀ) *ᵥ c = 0 := by
    rw [← mulVec_vecMul_eq_mul_transpose, hvc, mulVec_zero]
  have hunit : IsUnit (G * Gᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := (Matrix.mulVec_injective_iff_isUnit).mpr hunit
  have hc0 : c = 0 := hinj (by rw [hmul, mulVec_zero])
  intro i
  simp [hc0]

private lemma submatrix_mul_transpose_eq_one {F : Type*} [CommRing F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (rows : Fin k ↪ Fin n) (hA : A ∈ orthoSet n F) :
    (A.submatrix rows id) * (A.submatrix rows id)ᵀ = 1 := by
  ext i j
  have hij := congr_fun (congr_fun hA (rows i)) (rows j)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, Matrix.one_apply] at hij ⊢
  simp_rw [hij, rows.injective.eq_iff]

private lemma finrank_dualCode {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    Module.finrank F (dualCode C) + Module.finrank F C = n := by
  set k := Module.finrank F C
  let b := Module.finBasis F C
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun i j => (b i).val j
  have hspan : rowSpace G = C := by
    apply le_antisymm
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b i).property
    · intro x hx
      have hrepr := b.sum_repr ⟨x, hx⟩
      have hx_eq : x = ∑ i : Fin k, b.repr ⟨x, hx⟩ i • G i := by
        ext j
        have h1 := congr_fun (congrArg Subtype.val hrepr) j
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at h1
        simp only [G, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact h1.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hker : LinearMap.ker G.mulVecLin = dualCode C := by
    ext y
    rw [LinearMap.mem_ker, ← hspan, mem_dualCode_rowSpace_iff]
    rfl
  have hrange : Module.finrank F (LinearMap.range G.mulVecLin) = k := by
    have h1 : Module.finrank F (LinearMap.range G.mulVecLin) = G.rank := rfl
    rw [h1, Matrix.rank_eq_finrank_span_row]
    change Module.finrank F (rowSpace G) = k
    rw [hspan]
  have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [hrange, hker, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

private lemma dualCode_dualCode {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    dualCode (dualCode C) = C := by
  have hle : C ≤ dualCode (dualCode C) := by
    intro x hx y hy
    rw [dotProduct_comm]
    exact hy x hx
  have h1 := finrank_dualCode C
  have h2 := finrank_dualCode (dualCode C)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma isMDS_dualCode_of_isMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsMDS C) :
    IsMDS (dualCode C) := by
  set k := Module.finrank F C
  have hdk : Module.finrank F (dualCode C) + k = n := finrank_dualCode C
  intro y hyD hy0
  by_contra hlt
  push Not at hlt
  set S : Finset (Fin n) := Finset.univ.filter (fun i => y i ≠ 0)
  have hScard : S.card ≤ k := by
    have : hammingWeight y = S.card := rfl
    omega
  have hSnonempty : S.Nonempty := by
    have : ∃ i, y i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy0 (funext hall)
    rcases this with ⟨i0, hi0⟩
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  rcases hSnonempty with ⟨i0, hi0S⟩
  have hk_le : k ≤ n := by omega
  have hcompl : k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hcompl with ⟨U, hUsub, hUcard⟩
  set T : Finset (Fin n) := S ∪ U
  have hdisj : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro a haS haU
    exact (Finset.mem_sdiff.mp (hUsub haU)).2 haS
  have hTcard : T.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  let res : C →ₗ[F] (T → F) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hval0 : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hwt : n - k + 1 ≤ hammingWeight x.val := hC x.val x.property hval0
    have hsub : Finset.univ.filter (fun i => x.val i ≠ 0) ⊆ Finset.univ \ T := by
      intro i hi
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hiT => ?_⟩
      have h0 : x.val i = 0 := congr_fun hx ⟨i, hiT⟩
      exact (Finset.mem_filter.mp hi).2 h0
    have hcard_le : hammingWeight x.val ≤ n - k := by
      calc hammingWeight x.val
          ≤ (Finset.univ \ T).card := Finset.card_le_card hsub
        _ = n - k := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
    omega
  have hfin : Module.finrank F C = Module.finrank F (T → F) := by
    rw [Module.finrank_pi, Fintype.card_coe, hTcard]
  have hsurj : Function.Surjective res :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  have hi0T : i0 ∈ T := Finset.mem_union_left U hi0S
  rcases hsurj (Pi.single ⟨i0, hi0T⟩ (1 : F)) with ⟨x, hx⟩
  have hdot0 : dotProduct x.val y = 0 := hyD x.val x.property
  have hdot1 : dotProduct x.val y = y i0 := by
    unfold dotProduct
    rw [Finset.sum_eq_single i0]
    · have hx0 : x.val i0 = 1 := by
        have := congr_fun hx ⟨i0, hi0T⟩
        simpa [res] using this
      rw [hx0, one_mul]
    · intro j _ hji0
      by_cases hjT : j ∈ T
      · have hxj : x.val j = 0 := by
          have := congr_fun hx ⟨j, hjT⟩
          have hne : (⟨j, hjT⟩ : T) ≠ ⟨i0, hi0T⟩ := fun h => hji0 (congrArg Subtype.val h)
          simpa [res, hne] using this
        rw [hxj, zero_mul]
      · have hyj : y j = 0 := by
          by_contra hne
          exact hjT (Finset.mem_union_left U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        rw [hyj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hdot1] at hdot0
  exact (Finset.mem_filter.mp hi0S).2 hdot0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (C : Submodule F (Fin n → F)),
    IsMDS C ↔ IsMDS (dualCode C)

theorem prove_claim_1 : claim_1 := by
  intro F _ _ _ n C
  constructor
  · exact isMDS_dualCode_of_isMDS C
  · intro h
    have h2 := isMDS_dualCode_of_isMDS (dualCode C) h
    rwa [dualCode_dualCode] at h2

def claim_2 : Prop :=
  ∀ (R : Type) [CommRing R] (n k : ℕ) (u : Fin k → Fin n → R),
    (∀ i, dotProduct (u i) (u i) = 1) →
    (∀ i j, i ≠ j → dotProduct (u i) (u j) = 0) →
    IsLCD (Submodule.span R (Set.range u))

theorem prove_claim_2 : claim_2 := by
  intro R _ n k u hdiag hoff
  rw [IsLCD, eq_bot_iff]
  intro x hx
  have hxC : x ∈ Submodule.span R (Set.range u) := hx.1
  have hxD : x ∈ dualCode (Submodule.span R (Set.range u)) := hx.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hxC
  rcases hxC with ⟨c, rfl⟩
  have hc : ∀ j : Fin k, c j = 0 := by
    intro j
    have h0 : dotProduct (∑ i : Fin k, c i • u i) (u j) = 0 := by
      have := hxD (u j) (Submodule.subset_span ⟨j, rfl⟩)
      rwa [dotProduct_comm] at this
    have h1 : dotProduct (∑ i : Fin k, c i • u i) (u j) = ∑ i : Fin k, c i * dotProduct (u i) (u j) := by
      simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have h2 : ∑ i : Fin k, c i * dotProduct (u i) (u j) = c j := by
      rw [Finset.sum_eq_single j]
      · rw [hdiag j, mul_one]
      · intro i _ hij
        rw [hoff i j hij, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [h1, h2] at h0
    exact h0
  simp [hc]

def claim_3 : Prop :=
  ∀ (F : Type) [Field F] (n k : ℕ) (G : Matrix (Fin k) (Fin n) F),
    LinearIndependent F (fun i => G i) →
    ((G * Gᵀ).det ≠ 0 ↔ IsLCD (rowSpace G))

theorem prove_claim_3 : claim_3 := by
  intro F _ n k G hli
  have hker : IsLCD (rowSpace G) ↔ ∀ c : Fin k → F, (G * Gᵀ) *ᵥ c = 0 → c = 0 := by
    constructor
    · intro hLCD c hc
      have hmemC : c ᵥ* G ∈ rowSpace G := (mem_rowSpace_iff G _).mpr ⟨c, rfl⟩
      have hmemD : c ᵥ* G ∈ dualCode (rowSpace G) := by
        rw [mem_dualCode_rowSpace_iff, mulVec_vecMul_eq_mul_transpose]
        exact hc
      have h0 : c ᵥ* G = 0 := by
        have hinf : c ᵥ* G ∈ rowSpace G ⊓ dualCode (rowSpace G) := ⟨hmemC, hmemD⟩
        rw [hLCD] at hinf
        exact hinf
      rw [vecMul_eq_sum_smul] at h0
      ext i
      exact Fintype.linearIndependent_iff.mp hli c h0 i
    · intro hinj
      rw [IsLCD, eq_bot_iff]
      intro y hy
      rcases (mem_rowSpace_iff G y).mp hy.1 with ⟨c, rfl⟩
      have hD : G *ᵥ (c ᵥ* G) = 0 := (mem_dualCode_rowSpace_iff G _).mp hy.2
      rw [mulVec_vecMul_eq_mul_transpose] at hD
      have hc0 : c = 0 := hinj c hD
      simp [hc0]
  have hdet_iff : (G * Gᵀ).det ≠ 0 ↔ ∀ c : Fin k → F, (G * Gᵀ) *ᵥ c = 0 → c = 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    constructor
    · intro hinj c hc
      exact hinj (by rw [hc, mulVec_zero])
    · intro hker x y hxy
      have hsub : (G * Gᵀ) *ᵥ (x - y) = 0 := by
        rw [mulVec_sub, hxy, sub_self]
      exact sub_eq_zero.mp (hker (x - y) hsub)
  exact hdet_iff.trans hker.symm

def claim_4 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k k' : ℕ),
    (∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsSelfOrthogonal C) →
    1 ≤ k' → k' ≤ k →
    ∃ C' : Submodule F (Fin (n - k) → F), Module.finrank F C' = k' ∧ IsMDS C' ∧ IsLCD C'

theorem prove_claim_4 : claim_4 := by
  intro F _ _ _ n k k' ⟨C, hkC, hMDS, hSO⟩ hk'1 hk'k
  have h2k : 2 * k ≤ n := by
    have hle := Submodule.finrank_mono hSO
    have hdk := finrank_dualCode C
    omega
  have hk_le_n : k ≤ n := by omega
  let res : C →ₗ[F] (Fin k → F) :=
    { toFun := fun x i => x.val ⟨i.val, lt_of_lt_of_le i.isLt hk_le_n⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hval0 : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hwt : n - k + 1 ≤ hammingWeight x.val := by
      have := hMDS x.val x.property hval0
      rwa [hkC] at this
    have hcard_le : hammingWeight x.val ≤ n - k := by
      unfold hammingWeight
      have hsub : Finset.univ.filter (fun i : Fin n => x.val i ≠ 0) ⊆
          Finset.univ.filter (fun i : Fin n => k ≤ i.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hlt
        push Not at hlt
        have h0 : x.val i = 0 := congr_fun hx ⟨i.val, hlt⟩
        exact hi h0
      have hcard_ge : (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).card ≤ n - k := by
        have hle := Finset.card_le_card_of_injOn
          (s := Finset.univ.filter (fun i : Fin n => k ≤ i.val))
          (t := Finset.range (n - k))
          (fun i => i.val - k)
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
            omega)
          (fun i1 hi1 i2 hi2 heq => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            dsimp only at heq
            ext
            omega)
        simpa using hle
      exact le_trans (Finset.card_le_card hsub) hcard_ge
    omega
  have hsurj : Function.Surjective res := by
    have hfin : Module.finrank F C = Module.finrank F (Fin k → F) := by
      rw [hkC, Module.finrank_pi, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  let e : C ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective res ⟨hinj, hsurj⟩
  let g : Fin k → (Fin n → F) := fun i => (e.symm (Pi.single i 1)).val
  have hgC : ∀ i : Fin k, g i ∈ C := fun i => (e.symm (Pi.single i 1)).property
  have hg_left : ∀ i j : Fin k, g i ⟨j.val, lt_of_lt_of_le j.isLt hk_le_n⟩ = if j = i then 1 else 0 := by
    intro i j
    have h := congr_fun (e.apply_symm_apply (Pi.single i 1)) j
    change g i ⟨j.val, lt_of_lt_of_le j.isLt hk_le_n⟩ = (Pi.single i (1 : F) : Fin k → F) j at h
    rw [h, Pi.single_apply]
  let A : Matrix (Fin k') (Fin (n - k)) F :=
    Matrix.of fun i j => g ⟨i.val, lt_of_lt_of_le i.isLt hk'k⟩ ⟨k + j.val, by omega⟩
  have hAAT : A * Aᵀ = -(1 : Matrix (Fin k') (Fin k') F) := by
    ext i i'
    let i1 : Fin k := ⟨i.val, lt_of_lt_of_le i.isLt hk'k⟩
    let i2 : Fin k := ⟨i'.val, lt_of_lt_of_le i'.isLt hk'k⟩
    have hdot0 : dotProduct (g i1) (g i2) = 0 := hSO (hgC i2) (g i1) (hgC i1)
    have hsplit : dotProduct (g i1) (g i2) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), g i1 r * g i2 r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < k), g i1 r * g i2 r) := by
      unfold dotProduct
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.val < k) _).symm
    have hpart1 : (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), g i1 r * g i2 r) =
        if i = i' then 1 else 0 := by
      have hbij : ∑ j : Fin k, g i1 ⟨j.val, lt_of_lt_of_le j.isLt hk_le_n⟩ *
            g i2 ⟨j.val, lt_of_lt_of_le j.isLt hk_le_n⟩ =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), g i1 r * g i2 r := by
        refine Finset.sum_nbij (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt hk_le_n⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _
          simp [j.isLt]
        · intro j1 _ j2 _ h
          dsimp only at h
          exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.val, hr⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; rfl⟩
        · intro j _; rfl
      rw [← hbij]
      rw [Finset.sum_eq_single i1]
      · rw [hg_left i1 i1, hg_left i2 i1]
        by_cases h : i = i'
        · subst h; simp [i1, i2]
        · have hne : i1 ≠ i2 := fun heq => h (Fin.ext (by simpa [i1, i2] using congrArg Fin.val heq))
          simp [h, hne]
      · intro j _ hji1
        rw [hg_left i1 j, ite_eq_right_iff.mpr (fun h => absurd h hji1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hpart2 : (∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < k), g i1 r * g i2 r) =
        (A * Aᵀ) i i' := by
      rw [Matrix.mul_apply]
      symm
      refine Finset.sum_nbij (fun j : Fin (n - k) => (⟨k + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j1 _ j2 _ h
        ext
        have : k + j1.val = k + j2.val := congrArg Fin.val h
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r.val - k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; dsimp; omega⟩
      · intro j _
        simp [A, i1, i2]
    rw [hsplit, hpart1, hpart2] at hdot0
    simp only [Matrix.neg_apply, Matrix.one_apply]
    linear_combination hdot0
  have hdet : (A * Aᵀ).det ≠ 0 := by
    rw [hAAT, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) one_ne_zero
  have hli : LinearIndependent F (fun i => A i) := linearIndependent_of_mul_transpose_det_ne_zero A hdet
  refine ⟨rowSpace A, ?_, ?_, (prove_claim_3 F (n - k) k' A hli).mp hdet⟩
  · rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
  · intro y hy hy0
    rcases (mem_rowSpace_iff A y).mp hy with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by intro h; apply hy0; simp [h]
    let x : Fin n → F := ∑ i : Fin k', c i • g ⟨i.val, lt_of_lt_of_le i.isLt hk'k⟩
    have hxC : x ∈ C := Submodule.sum_mem C fun i _ => Submodule.smul_mem C _ (hgC _)
    have hx_left : ∀ j : Fin k, x ⟨j.val, lt_of_lt_of_le j.isLt hk_le_n⟩ =
        if h : j.val < k' then c ⟨j.val, h⟩ else 0 := by
      intro j
      simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg_left]
      by_cases hj : j.val < k'
      · rw [dite_eq_left_of_eq_true (eq_true hj), Finset.sum_eq_single (⟨j.val, hj⟩ : Fin k')]
        · simp
        · intro i _ hne
          have hne' : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hk'k⟩ := fun h =>
            hne (Fin.ext (congrArg Fin.val h).symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        apply Finset.sum_eq_zero
        intro i _
        have hne' : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hk'k⟩ := fun h =>
          hj (by rw [congrArg Fin.val h]; exact i.isLt)
        simp [hne']
    have hx_right : ∀ j : Fin (n - k), x ⟨k + j.val, by omega⟩ = (c ᵥ* A) j := by
      intro j
      simp [x, A, vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hx0 : x ≠ 0 := by
      intro hx0
      apply hc0
      ext j
      have := congr_fun hx0 ⟨j.val, by omega⟩
      have hl := hx_left ⟨j.val, lt_of_lt_of_le j.isLt hk'k⟩
      simp only [j.isLt, dite_true] at hl
      rw [← hl]
      exact this
    have hwt_x : n - k + 1 ≤ hammingWeight x := by
      have := hMDS x hxC hx0
      rwa [hkC] at this
    have hwt_bound : hammingWeight x ≤ k' + hammingWeight (c ᵥ* A) := by
      unfold hammingWeight
      have hsplit_card :
          (Finset.univ.filter (fun r : Fin n => x r ≠ 0)).card =
          ((Finset.univ.filter (fun r : Fin n => x r ≠ 0)).filter (fun r : Fin n => r.val < k)).card +
          ((Finset.univ.filter (fun r : Fin n => x r ≠ 0)).filter (fun r : Fin n => ¬ r.val < k)).card :=
        (Finset.card_filter_add_card_filter_not (fun r : Fin n => r.val < k)).symm
      rw [hsplit_card]
      have h1 : ((Finset.univ.filter (fun r : Fin n => x r ≠ 0)).filter (fun r : Fin n => r.val < k)).card ≤ k' := by
        have hle := Finset.card_le_card_of_injOn
          (s := (Finset.univ.filter (fun r : Fin n => x r ≠ 0)).filter (fun r : Fin n => r.val < k))
          (t := Finset.range k')
          (fun r => r.val)
          (fun r hr => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
            by_contra hge
            have hl := hx_left ⟨r.val, hr.2⟩
            simp only [hge, dite_false] at hl
            exact hr.1 hl)
          (fun r1 _ r2 _ heq => Fin.ext heq)
        simpa using hle
      have h2 : ((Finset.univ.filter (fun r : Fin n => x r ≠ 0)).filter (fun r : Fin n => ¬ r.val < k)).card ≤
          (Finset.univ.filter (fun j : Fin (n - k) => (c ᵥ* A) j ≠ 0)).card := by
        have himg : ((Finset.univ.filter (fun j : Fin (n - k) => (c ᵥ* A) j ≠ 0)).image Fin.val).card =
            (Finset.univ.filter (fun j : Fin (n - k) => (c ᵥ* A) j ≠ 0)).card :=
          Finset.card_image_of_injective _ Fin.val_injective
        rw [← himg]
        refine Finset.card_le_card_of_injOn (fun r : Fin n => r.val - k) ?_ ?_
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hr ⊢
          refine ⟨⟨r.val - k, by omega⟩, ?_, rfl⟩
          have hr_eq : (⟨k + (r.val - k), by omega⟩ : Fin n) = r := by ext; dsimp; omega
          rw [← hx_right ⟨r.val - k, by omega⟩, hr_eq]
          exact hr.1
        · intro r1 hr1 r2 hr2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
          dsimp only at heq
          ext
          omega
      omega
    have hfrA : Module.finrank F (rowSpace A) = k' := by
      rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hfrA]
    omega

private lemma exists_rank1_det_ne_zero {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) (hM : M.det ≠ 0) (c : Fin k → F)
    (w : F) (hw2 : w ^ 2 ≠ 1) :
    (M + Matrix.vecMulVec c c).det ≠ 0 ∨ (M + (w ^ 2) • Matrix.vecMulVec c c).det ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := M + Matrix.vecMulVec c c)).mpr h1 with ⟨u, hu0, hu⟩
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := M + (w ^ 2) • Matrix.vecMulVec c c)).mpr h2 with ⟨v, hv0, hv⟩
  have hMinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have hMu : M *ᵥ u = -(dotProduct c u) • c := by
    rw [add_mulVec] at hu
    ext i
    have hi := congr_fun hu i
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Matrix.vecMulVec_apply] at hi
    have hsum : ∑ j : Fin k, c i * c j * u j = c i * ∑ j : Fin k, c j * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum] at hi
    simp only [mulVec, Pi.smul_apply, smul_eq_mul, dotProduct]
    linear_combination hi
  have hMv : M *ᵥ v = -(w ^ 2 * dotProduct c v) • c := by
    rw [add_mulVec, smul_mulVec] at hv
    ext i
    have hi := congr_fun hv i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mulVec, dotProduct, Matrix.vecMulVec_apply] at hi
    have hsum : ∑ j : Fin k, c i * c j * v j = c i * ∑ j : Fin k, c j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum] at hi
    simp only [mulVec, Pi.smul_apply, smul_eq_mul, dotProduct]
    linear_combination hi
  have hcu : dotProduct c u ≠ 0 := by
    intro h0
    rw [h0, neg_zero, zero_smul] at hMu
    exact hu0 (hMinj (by rw [hMu, mulVec_zero]))
  have hcv : dotProduct c v ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero, zero_smul] at hMv
    exact hv0 (hMinj (by rw [hMv, mulVec_zero]))
  have hcomb : M *ᵥ ((w ^ 2 * dotProduct c v) • u - (dotProduct c u) • v) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hMu, hMv]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have heq : (w ^ 2 * dotProduct c v) • u = (dotProduct c u) • v :=
    sub_eq_zero.mp (hMinj (by rw [hcomb, mulVec_zero]))
  have hdot : w ^ 2 * dotProduct c v * dotProduct c u = dotProduct c u * dotProduct c v := by
    have := congrArg (dotProduct c) heq
    simpa [dotProduct_smul, smul_eq_mul, mul_assoc] using this
  have hw1 : w ^ 2 = 1 := by
    have hfac : (w ^ 2 - 1) * (dotProduct c v * dotProduct c u) = 0 := by linear_combination hdot
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hcv hcu))
  exact hw2 hw1

private lemma exists_mds_lcd_of_four_le_card {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (hF : 4 ≤ Fintype.card F) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnF : n ≤ Fintype.card F) :
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C := by
  rcases Nat.exists_eq_add_of_le hkn with ⟨d, rfl⟩
  have hw : ∃ w : F, w ≠ 0 ∧ w ^ 2 ≠ 1 := by
    have hlt : ({(0 : F), 1, -1} : Finset F).card < (Finset.univ : Finset F).card := by
      have hle : ({(0 : F), 1, -1} : Finset F).card ≤ 3 := by
        calc ({(0 : F), 1, -1} : Finset F).card
            ≤ ({(1 : F), -1} : Finset F).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({(-1 : F)} : Finset F).card + 1 + 1 := by linarith [Finset.card_insert_le (1 : F) {-1}]
          _ = 3 := by simp
      rw [Finset.card_univ]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, _, hw_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    refine ⟨w, hw_not.1, fun hsq => ?_⟩
    have h0 : (w - 1) * (w + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hw_not.2.1 (sub_eq_zero.mp h1)
    · exact hw_not.2.2 (eq_neg_of_add_eq_zero_left h2)
  rcases hw with ⟨w, hw0, hw2⟩
  let a : Fin (k + d) ↪ F := (Fin.castLEEmb hnF).trans (Fintype.equivFin F).symm.toEmbedding
  have hv_ex : ∀ m : ℕ, (hm : k + m ≤ k + d) →
      ∃ v : Fin (k + m) → F, (∀ j, v j ≠ 0) ∧
        let G : Matrix (Fin k) (Fin (k + m)) F :=
          Matrix.of fun i j => v j * a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ ^ i.val
        (G * Gᵀ).det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
      dsimp only
      set G : Matrix (Fin k) (Fin (k + 0)) F :=
        Matrix.of fun i j => (1 : F) * a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ ^ i.val
      have hGeq : G = (Matrix.vandermonde fun j : Fin k => a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)ᵀ := by
        ext i j
        simp [G, Matrix.vandermonde]
      have hGdet : G.det ≠ 0 := by
        rw [hGeq, Matrix.det_transpose, Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun i _ =>
          Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hij : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (k + d)) ≠ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := by
          intro h
          have hval : j.val = i.val := by simpa using congrArg Fin.val h
          have : i < j := Finset.mem_Ioi.mp hj
          omega
        exact sub_ne_zero.mpr (fun h => hij (a.injective h))
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hGdet hGdet
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨v, hv0, hM⟩
      set Gprev : Matrix (Fin k) (Fin (k + m)) F :=
        Matrix.of fun i j => v j * a ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ ^ i.val
      let c : Fin k → F := fun i => a ⟨k + m, by omega⟩ ^ i.val
      have hor := exists_rank1_det_ne_zero (Gprev * Gprevᵀ) hM c w hw2
      have hstep : ∀ (s : F), s ≠ 0 →
          ((Gprev * Gprevᵀ) + (s ^ 2) • Matrix.vecMulVec c c).det ≠ 0 →
          ∃ v' : Fin (k + (m + 1)) → F, (∀ j, v' j ≠ 0) ∧
            let G' : Matrix (Fin k) (Fin (k + (m + 1))) F :=
              Matrix.of fun i j => v' j * a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ ^ i.val
            (G' * G'ᵀ).det ≠ 0 := by
        intro s hs hdet_s
        refine ⟨Fin.snoc (α := fun _ => F) v s, fun j => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j0 => ?_) j
          · simpa using hs
          · simpa using hv0 j0
        · dsimp only
          set G' : Matrix (Fin k) (Fin (k + (m + 1))) F :=
            Matrix.of fun i j => Fin.snoc (α := fun _ => F) v s j * a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ ^ i.val
          have hmul_eq : G' * G'ᵀ = Gprev * Gprevᵀ + (s ^ 2) • Matrix.vecMulVec c c := by
            ext i1 i2
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, smul_eq_mul]
            change (∑ j : Fin ((k + m) + 1), G' i1 j * G' i2 j) = _
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp [G', Gprev]
            · simp only [G', c, Matrix.of_apply, Fin.snoc_last, Fin.val_last]
              ring
          rw [hmul_eq]
          exact hdet_s
      rcases hor with h1 | h2
      · exact hstep 1 one_ne_zero (by simpa using h1)
      · exact hstep w hw0 h2
  rcases hv_ex d (le_refl _) with ⟨v, hv0, hdet⟩
  set G : Matrix (Fin k) (Fin (k + d)) F :=
    Matrix.of fun i j => v j * a ⟨j.val, j.isLt⟩ ^ i.val
  have hli : LinearIndependent F (fun i => G i) :=
    linearIndependent_of_mul_transpose_det_ne_zero G hdet
  refine ⟨rowSpace G, ?_, ?_, (prove_claim_3 F (k + d) k G hli).mp hdet⟩
  · rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
  · intro y hy hy0
    rcases (mem_rowSpace_iff G y).mp hy with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by intro h; apply hy0; simp [h]
    let P : Polynomial F := ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ i.val
    have hP0 : P ≠ 0 := by
      intro hP
      apply hc0
      ext i
      have hcoeff := congrArg (fun q : Polynomial F => q.coeff i.val) hP
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro r _ hri
        have : i.val ≠ r.val := fun h => hri (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hPdeg : P.natDegree ≤ k - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      calc (Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree
          ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i.val).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + i.val := by simp [Polynomial.natDegree_C]
        _ ≤ k - 1 := by omega
    have heval : ∀ j : Fin (k + d), (c ᵥ* G) j = v j * P.eval (a j) := by
      intro j
      simp only [vecMul, dotProduct, G, Matrix.of_apply, P, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hzeros : (Finset.univ.filter (fun j : Fin (k + d) => (c ᵥ* G) j = 0)).card ≤ k - 1 := by
      have hinj : (Finset.univ.filter (fun j : Fin (k + d) => (c ᵥ* G) j = 0)).card ≤
          P.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (k + d) => a j) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [heval j] at hj
          have hroot : P.IsRoot (a j) := (mul_eq_zero.mp hj).resolve_left (hv0 j)
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hroot))
        · intro j1 _ j2 _ h
          exact a.injective h
      calc (Finset.univ.filter (fun j : Fin (k + d) => (c ᵥ* G) j = 0)).card
          ≤ P.roots.toFinset.card := hinj
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ k - 1 := hPdeg
    have hsum_card :
        hammingWeight (c ᵥ* G) + (Finset.univ.filter (fun j : Fin (k + d) => (c ᵥ* G) j = 0)).card = k + d := by
      unfold hammingWeight
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (k + d) => (c ᵥ* G) j ≠ 0)
      simpa [not_not] using h
    have hfrG : Module.finrank F (rowSpace G) = k := by
      rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hfrG]
    omega

private lemma mds_two_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (C : Submodule F (Fin n → F)) (hdim : Module.finrank F C = 2) (hMDS : IsMDS C) :
    n ≤ Fintype.card F + 1 := by
  by_cases hn2 : n ≤ 1
  · omega
  · push Not at hn2
    let b := Module.finBasis F C
    let i0 : Fin (Module.finrank F C) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank F C) := ⟨1, by omega⟩
    let v0 : Fin n → F := (b i0).val
    let v1 : Fin n → F := (b i1).val
    have hv0C : v0 ∈ C := (b i0).property
    have hv1C : v1 ∈ C := (b i1).property
    have hli : ∀ a0 a1 : F, a0 • v0 + a1 • v1 = 0 → a0 = 0 ∧ a1 = 0 := by
      intro a0 a1 hcomb
      let c : Fin (Module.finrank F C) → F := fun i =>
        if i = i0 then a0 else if i = i1 then a1 else 0
      have hsum : ∑ i : Fin (Module.finrank F C), c i • b i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        simp_rw [Submodule.coe_smul_of_tower]
        have hne : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
        have hsub : (∑ i : Fin (Module.finrank F C), c i • (b i).val) =
            c i0 • (b i0).val + c i1 • (b i1).val := by
          rw [← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp [c, hr.1, hr.2]
        rw [hsub]
        simpa [c, hne.symm, v0, v1] using hcomb
      have hc0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsum
      have hne : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
      exact ⟨by simpa [c] using hc0 i0, by simpa [c, hne.symm] using hc0 i1⟩
    have hwt_two_zeros : ∀ x ∈ C, x ≠ 0 → ∀ i j : Fin n, i ≠ j → x i = 0 → x j = 0 → False := by
      intro x hx hx0 i j hij hxi hxj
      have hwt := hMDS x hx hx0
      rw [hdim] at hwt
      have hsub : Finset.univ.filter (fun r : Fin n => x r ≠ 0) ⊆ Finset.univ \ {i, j} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨fun h => hr (by rw [h, hxi]), fun h => hr (by rw [h, hxj])⟩
      have hle : hammingWeight x ≤ n - 2 := by
        calc hammingWeight x
            ≤ (Finset.univ \ ({i, j} : Finset (Fin n))).card := Finset.card_le_card hsub
          _ = n - 2 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_pair hij]
      omega
    have hne0 : ∀ i : Fin n, v0 i ≠ 0 ∨ v1 i ≠ 0 := by
      intro i
      by_contra h
      push Not at h
      rcases h with ⟨h0, h1⟩
      have hj_ex : ∃ j : Fin n, i ≠ j := by
        by_cases hi0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      rcases hj_ex with ⟨j, hij⟩
      by_cases hv1j : v1 j = 0
      · have hv1_ne : v1 ≠ 0 := fun h => one_ne_zero (hli 0 1 (by simp [h])).2
        exact hwt_two_zeros v1 hv1C hv1_ne i j hij h1 hv1j
      · let x := v1 j • v0 + (-v0 j) • v1
        have hxC : x ∈ C := Submodule.add_mem C (Submodule.smul_mem C _ hv0C) (Submodule.smul_mem C _ hv1C)
        have hx0 : x ≠ 0 := fun h => hv1j (hli (v1 j) (-v0 j) h).1
        exact hwt_two_zeros x hxC hx0 i j hij (by simp [x, h0, h1]) (by simp [x]; ring)
    have hnotprop : ∀ i j : Fin n, i ≠ j → ∀ s : F, s ≠ 0 →
        ¬ (s * v0 i = v0 j ∧ s * v1 i = v1 j) := by
      intro i j hij s _ ⟨hp0, hp1⟩
      let x := v1 i • v0 + (-v0 i) • v1
      have hxC : x ∈ C := Submodule.add_mem C (Submodule.smul_mem C _ hv0C) (Submodule.smul_mem C _ hv1C)
      have hx0 : x ≠ 0 := by
        intro h
        have ⟨h1, h2⟩ := hli (v1 i) (-v0 i) h
        rcases hne0 i with hv | hv
        · exact hv (neg_eq_zero.mp h2)
        · exact hv h1
      have hxi : x i = 0 := by simp [x]; ring
      have hxj : x j = 0 := by
        simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hp0, ← hp1]
        ring
      exact hwt_two_zeros x hxC hx0 i j hij hxi hxj
    let f : Fin n × {x : F // x ≠ 0} → {p : F × F // p ≠ (0, 0)} :=
      fun ⟨i, ⟨s, hs⟩⟩ => ⟨(s * v0 i, s * v1 i), by
        intro h
        have h0 : s * v0 i = 0 := congrArg Prod.fst h
        have h1 : s * v1 i = 0 := congrArg Prod.snd h
        rcases hne0 i with hvi | hvi
        · exact mul_ne_zero hs hvi h0
        · exact mul_ne_zero hs hvi h1⟩
    have hfinj : Function.Injective f := by
      rintro ⟨i, ⟨s, hs⟩⟩ ⟨j, ⟨t, ht⟩⟩ heq
      have h0 : s * v0 i = t * v0 j := congrArg (fun p => p.val.1) heq
      have h1 : s * v1 i = t * v1 j := congrArg (fun p => p.val.2) heq
      by_cases hij : i = j
      · subst hij
        have hst : s = t := by
          rcases hne0 i with hvi | hvi
          · exact mul_right_cancel₀ hvi h0
          · exact mul_right_cancel₀ hvi h1
        subst hst
        rfl
      · exfalso
        refine hnotprop i j hij (t⁻¹ * s) (mul_ne_zero (inv_ne_zero ht) hs) ⟨?_, ?_⟩
        · rw [mul_assoc, h0, inv_mul_cancel_left₀ ht]
        · rw [mul_assoc, h1, inv_mul_cancel_left₀ ht]
    have hcard := Fintype.card_le_of_injective f hfinj
    have hc1 : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hc2 : Fintype.card {p : F × F // p ≠ (0, 0)} = Fintype.card F * Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_subtype_eq]
    rw [Fintype.card_prod, Fintype.card_fin, hc1, hc2] at hcard
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hmul : n * (Fintype.card F - 1) ≤ (Fintype.card F + 1) * (Fintype.card F - 1) := by
      have : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F * Fintype.card F - 1 := by
        zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F * Fintype.card F by nlinarith]
        ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma isMDS_top {F : Type*} [Field F] [DecidableEq F] (n : ℕ) :
    IsMDS (⊤ : Submodule F (Fin n → F)) := by
  intro x _ hx0
  have hne : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx0 (funext hall)
  rcases hne with ⟨i, hi⟩
  have h1 : 1 ≤ hammingWeight x :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hfr : Module.finrank F (⊤ : Submodule F (Fin n → F)) = n := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  omega

private lemma isLCD_top {F : Type*} [Field F] (n : ℕ) :
    IsLCD (⊤ : Submodule F (Fin n → F)) := by
  rw [IsLCD, top_inf_eq, eq_bot_iff]
  intro x hx
  ext i
  have h0 := hx (Pi.single i (1 : F)) trivial
  simpa [dotProduct, Pi.single_apply] using h0

def claim_5 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m n k : ℕ),
    Fintype.card F = 2 ^ m → 1 ≤ n → n ≤ 2 ^ (m - 1) → 1 ≤ k → k ≤ n →
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C

theorem prove_claim_5 : claim_5 := by
  intro F _ _ _ m n k hcard hn1 hnm hk1 hkn
  have hm1 : 1 ≤ m := by
    have h2 := Fintype.one_lt_card (α := F)
    by_contra h
    have : m = 0 := by omega
    subst this
    simp at hcard
    omega
  by_cases hm : m = 1
  · subst hm
    have hn : n = 1 := by omega
    have hk : k = 1 := by omega
    subst hn; subst hk
    exact ⟨⊤, by simp, isMDS_top 1, isLCD_top 1⟩
  · have h4 : 4 ≤ Fintype.card F := by
      rw [hcard]
      have : 2 ≤ m := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) this
    have hnF : n ≤ Fintype.card F := by
      rw [hcard]
      exact le_trans hnm (Nat.pow_le_pow_right (by omega) (by omega))
    exact exists_mds_lcd_of_four_le_card n k h4 hk1 hkn hnF

def claim_6 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ),
    Odd (Fintype.card F) → 2 * n = Fintype.card F + 1 → 1 ≤ k → k ≤ n →
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C

theorem prove_claim_6 : claim_6 := by
  intro F _ _ _ n k hodd hn hk1 hkn
  by_cases h4 : 4 ≤ Fintype.card F
  · exact exists_mds_lcd_of_four_le_card n k h4 hk1 hkn (by omega)
  · have hq3 : Fintype.card F = 3 := by
      have h1 := Fintype.one_lt_card (α := F)
      rcases hodd with ⟨t, ht⟩
      omega
    have hn2 : n = 2 := by omega
    subst hn2
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · let u : Fin 2 → F := fun _ => 1
      have hu0 : u ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
      have htwo : (1 : F) + 1 ≠ 0 := by
        intro h2
        have hlt : ({(0 : F), 1} : Finset F).card < (Finset.univ : Finset F).card := by
          rw [Finset.card_univ, hq3, Finset.card_pair zero_ne_one]
          omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨a, _, ha⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have h3 : ({(0 : F), 1, a} : Finset F) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hq3]
          · simp [Ne.symm ha.2]
          · simp [zero_ne_one, Ne.symm ha.1]
        have hmem : a + 1 ∈ ({(0 : F), 1, a} : Finset F) := by rw [h3]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · have : a = 1 := by linear_combination h - h2
          exact ha.2 this
        · have : a = 0 := by linear_combination h
          exact ha.1 this
        · have : (1 : F) = 0 := by linear_combination h
          exact one_ne_zero this
      refine ⟨Submodule.span F {u}, finrank_span_singleton hu0, ?_, ?_⟩
      · intro x hx hx0
        rw [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        have hc0 : c ≠ 0 := fun h => hx0 (by simp [h])
        rw [finrank_span_singleton hu0]
        have hwt : hammingWeight (c • u) = 2 := by
          unfold hammingWeight
          have : Finset.univ.filter (fun i : Fin 2 => (c • u) i ≠ 0) = Finset.univ := by
            ext i
            simp [u, hc0]
          rw [this, Finset.card_univ, Fintype.card_fin]
        omega
      · rw [IsLCD, eq_bot_iff]
        intro x hx
        rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
        have hdot : dotProduct u (c • u) = 0 := hx.2 u (Submodule.subset_span rfl)
        have hcalc : dotProduct u (c • u) = c * ((1 : F) + 1) := by
          simp [u, dotProduct]
          ring
        rw [hcalc] at hdot
        have hc0 : c = 0 := (mul_eq_zero.mp hdot).resolve_right htwo
        simp [hc0]
    · exact ⟨⊤, by simp, isMDS_top 2, isLCD_top 2⟩

def claim_7 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ),
    Fintype.card F % 4 = 1 → Fintype.card F ≥ 2 ^ (2 * n) * (2 * n) ^ 2 →
    1 ≤ k → k ≤ n →
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C

theorem prove_claim_7 : claim_7 := by
  intro F _ _ _ n k hmod hge hk1 hkn
  have hn1 : 1 ≤ n := by omega
  have h4 : 4 ≤ Fintype.card F := by
    have h1 := Fintype.one_lt_card (α := F)
    omega
  have hnF : n ≤ Fintype.card F := by
    have hpow : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
    have hsq : n ≤ (2 * n) ^ 2 := by nlinarith
    have : (2 * n) ^ 2 ≤ 2 ^ (2 * n) * (2 * n) ^ 2 := Nat.le_mul_of_pos_left _ hpow
    omega
  exact exists_mds_lcd_of_four_le_card n k h4 hk1 hkn hnF

def claim_8 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (r n k : ℕ),
    Odd (Fintype.card F) → Fintype.card F = r ^ 2 → 2 * n ≤ r →
    1 ≤ k → k ≤ n →
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C

theorem prove_claim_8 : claim_8 := by
  intro F _ _ _ r n k hodd hr h2n hk1 hkn
  have h4 : 4 ≤ Fintype.card F := by
    have h1 := Fintype.one_lt_card (α := F)
    rcases hodd with ⟨t, ht⟩
    have : 2 ≤ r := by nlinarith
    nlinarith
  have hnF : n ≤ Fintype.card F := by nlinarith
  exact exists_mds_lcd_of_four_le_card n k h4 hk1 hkn hnF

def claim_9 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (r n k : ℕ),
    Odd (Fintype.card F) → Fintype.card F = r ^ 2 →
    Odd (2 * n - 1) → (2 * n - 1) ∣ (Fintype.card F - 1) →
    1 ≤ k → k ≤ n →
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C

theorem prove_claim_9 : claim_9 := by
  intro F _ _ _ r n k hodd hr _ hdvd hk1 hkn
  have h4 : 4 ≤ Fintype.card F := by
    have h1 := Fintype.one_lt_card (α := F)
    have : 2 ≤ r := by nlinarith
    nlinarith
  have hle : 2 * n - 1 ≤ Fintype.card F - 1 := Nat.le_of_dvd (by omega) hdvd
  exact exists_mds_lcd_of_four_le_card n k h4 hk1 hkn (by omega)

def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (r t n k : ℕ),
    Odd (Fintype.card F) → Fintype.card F = r ^ 2 →
    r % 4 = 3 → n = t * r → 2 * t ≤ Fintype.card F - 1 →
    1 ≤ k → k ≤ n →
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ IsMDS C ∧ IsLCD C

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  classical
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  rcases h (GaloisField 3 2) 3 4 12 2 (by rw [hcard]; exact ⟨4, rfl⟩)
      (by rw [hcard]; norm_num) (by decide) rfl (by omega) (by omega) (by omega)
    with ⟨C, hdim, hMDS, _⟩
  have hle := mds_two_card_le 12 C hdim hMDS
  omega

def claim_11 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p m n k k' : ℕ),
    Nat.Prime p → 1 < m → Fintype.card F = p ^ m →
    n ∣ (Fintype.card F - 1) → k ≤ (n - 1) / 2 →
    1 ≤ k' → k' ≤ k →
    ∃ C : Submodule F (Fin (n - k) → F), Module.finrank F C = k' ∧ IsMDS C ∧ IsLCD C

theorem prove_claim_11 : claim_11 := by
  intro F _ _ _ p m n k k' hp hm hcard hdvd hk hk'1 hk'k
  have hp2 : 2 ≤ p := hp.two_le
  have h4 : 4 ≤ Fintype.card F := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hnle : n ≤ Fintype.card F - 1 := Nat.le_of_dvd (by omega) hdvd
  exact exists_mds_lcd_of_four_le_card (n - k) k' h4 hk'1 (by omega) (by omega)

private lemma permMat_mem_orthoSet {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    permMat (R := R) σ ∈ orthoSet n R := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp [σ.injective.eq_iff, eq_comm]
  · intro r _ hri
    have : σ i ≠ r := fun h => hri h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ (σ i)) h

def claim_12 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → orthoSet n (ZMod 2) = permSet n (ZMod 2)

theorem prove_claim_12 : claim_12 := by
  intro n hn1 hn3
  apply Set.Subset.antisymm
  · intro A hA
    have hz2_sq : ∀ x : ZMod 2, x * x = x := by decide
    have hz2_ne : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hsum_row : ∀ i : Fin n, ∑ j : Fin n, A i j = 1 := by
      intro i
      have hii := congr_fun (congr_fun hA i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at hii
      simpa [hz2_sq] using hii
    have hwt_mod : ∀ i : Fin n, (hammingWeight (A i) : ZMod 2) = 1 := by
      intro i
      rw [← hsum_row i]
      unfold hammingWeight
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : A i j = 0
      · simp [h0]
      · simp [hz2_ne _ h0]
    have hwt_odd : ∀ i : Fin n, hammingWeight (A i) % 2 = 1 := by
      intro i
      have h := hwt_mod i
      have hne0 : (hammingWeight (A i) : ZMod 2) ≠ 0 := by rw [h]; decide
      have hndvd : ¬ (2 ∣ hammingWeight (A i)) := fun hd =>
        hne0 ((ZMod.natCast_eq_zero_iff _ 2).mpr hd)
      omega
    have hwt_le : ∀ i : Fin n, hammingWeight (A i) ≤ n := by
      intro i
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hwt_one : ∀ i : Fin n, hammingWeight (A i) = 1 := by
      intro i
      have ho := hwt_odd i
      have hle := hwt_le i
      by_cases h3 : hammingWeight (A i) = 3
      · exfalso
        have hn_eq : n = 3 := by omega
        have hall1 : ∀ j : Fin n, A i j = 1 := by
          have hfilt : Finset.univ.filter (fun j : Fin n => A i j ≠ 0) = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Fintype.card_fin]
            exact h3.trans hn_eq.symm
          intro j
          have hj : j ∈ Finset.univ.filter (fun j : Fin n => A i j ≠ 0) := by
            rw [hfilt]; exact Finset.mem_univ j
          exact hz2_ne _ (Finset.mem_filter.mp hj).2
        have hex : ∃ i' : Fin n, i ≠ i' := by
          by_cases hi0 : i.val = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        rcases hex with ⟨i', hii'⟩
        have hdot0 := congr_fun (congr_fun hA i) i'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hii', ite_false,
          hall1, one_mul] at hdot0
        rw [hsum_row i'] at hdot0
        exact (by decide : (1 : ZMod 2) ≠ 0) hdot0
      · omega
    have hex_col : ∀ i : Fin n, ∃ j : Fin n, A i j = 1 ∧ ∀ j' : Fin n, j' ≠ j → A i j' = 0 := by
      intro i
      rcases Finset.card_eq_one.mp (hwt_one i) with ⟨j, hj⟩
      refine ⟨j, ?_, ?_⟩
      · have : j ∈ Finset.univ.filter (fun r : Fin n => A i r ≠ 0) := by rw [hj]; simp
        exact hz2_ne _ (Finset.mem_filter.mp this).2
      · intro j' hj'
        by_contra hne
        have : j' ∈ Finset.univ.filter (fun r : Fin n => A i r ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hj, Finset.mem_singleton] at this
        exact hj' this
    choose f hf1 hf0 using hex_col
    have hfinj : Function.Injective f := by
      intro i1 i2 hfeq
      by_contra hne
      have hdot0 := congr_fun (congr_fun hA i1) i2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne, ite_false] at hdot0
      rw [Finset.sum_eq_single (f i1)] at hdot0
      · rw [hf1 i1, hfeq, hf1 i2, one_mul] at hdot0
        exact (by decide : (1 : ZMod 2) ≠ 0) hdot0
      · intro j _ hj
        rw [hf0 i1 j hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, ?_⟩
    ext i j
    simp only [permMat, Matrix.of_apply, σ, Equiv.ofBijective_apply]
    by_cases hj : f i = j
    · subst hj; simp [hf1 i]
    · simp [hj, hf0 i j (Ne.symm hj)]
  · rintro _ ⟨σ, rfl⟩
    exact permMat_mem_orthoSet σ

def claim_13 : Prop :=
  ∀ (n : ℕ) (u : Fin n → ZMod 2),
    4 ≤ n → hammingWeight u = 4 →
    orthoSet n (ZMod 2) =
      (Submonoid.closure (permSet n (ZMod 2) ∪ {transvectionPrintedMat u}) :
        Set (Matrix (Fin n) (Fin n) (ZMod 2)))

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  let u : Fin 4 → ZMod 2 := fun _ => 1
  have hu : hammingWeight u = 4 := by decide
  have heq := h 4 u (by omega) hu
  have hmem : transvectionPrintedMat u ∈ orthoSet 4 (ZMod 2) := by
    rw [heq]
    exact Submonoid.subset_closure (Or.inr rfl)
  have h00 := congr_fun (congr_fun hmem 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, transvectionPrintedMat, Matrix.of_apply,
    u, Matrix.one_apply, ite_true] at h00
  have hzero : (∑ _x : Fin 4, (1 : ZMod 2) * 1 * (1 * 1)) = 0 := by decide
  rw [hzero] at h00
  exact (by decide : (0 : ZMod 2) ≠ 1) h00

def claim_14 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ),
    5 ≤ n →
    ∀ (α β : F), α ≠ 0 → β ≠ 0 → α ^ 2 + β ^ 2 = 1 →
    orthoSet n F =
      (Submonoid.closure (permSet n F ∪ {tAlphaBetaMat n α β, tUThetaPrintedMat n F}) :
        Set (Matrix (Fin n) (Fin n) F))

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h20 : (2 : ZMod 7) ≠ 0 := by decide +revert
  have h22 : (2 : ZMod 7) ^ 2 + (2 : ZMod 7) ^ 2 = 1 := by decide +revert
  have heq := h (ZMod 7) 5 (by omega) 2 2 h20 h20 h22
  have hmem : tUThetaPrintedMat 5 (ZMod 7) ∈ orthoSet 5 (ZMod 7) := by
    rw [heq]
    exact Submonoid.subset_closure (Or.inr (Or.inr rfl))
  have h44 := congr_fun (congr_fun hmem 4) 4
  simp only [Matrix.mul_apply, Matrix.transpose_apply, tUThetaPrintedMat, transvectionPrintedMat,
    canonVec4, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply, ite_true] at h44
  have hzero : (∑ x : Fin 5,
      thetaVal (ZMod 7) * ((if (4 : Fin 5).val < 4 then (1 : ZMod 7) else 0) *
        (if x.val < 4 then (1 : ZMod 7) else 0)) *
      (thetaVal (ZMod 7) * ((if (4 : Fin 5).val < 4 then (1 : ZMod 7) else 0) *
        (if x.val < 4 then (1 : ZMod 7) else 0)))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp
  rw [hzero] at h44
  exact zero_ne_one h44

private lemma blockDiagD_mul_transpose {F : Type*} [CommRing F] (k : ℕ) (α β : Fin (k / 2) → F) :
    blockDiagD k α β * (blockDiagD k α β)ᵀ =
      Matrix.diagonal (fun i : Fin k =>
        if h : i.val / 2 < k / 2 then
          α ⟨i.val / 2, h⟩ ^ 2 + β ⟨i.val / 2, h⟩ ^ 2
        else 1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hi : i.val / 2 < k / 2
  · have h2i : 2 * (i.val / 2) + 1 < k := by omega
    let b0 : Fin k := ⟨2 * (i.val / 2), by omega⟩
    let b1 : Fin k := ⟨2 * (i.val / 2) + 1, h2i⟩
    have hbne : b0 ≠ b1 := by intro h; simp [b0, b1, Fin.ext_iff] at h
    have hsum : ∑ r : Fin k, blockDiagD k α β i r * blockDiagD k α β j r =
        blockDiagD k α β i b0 * blockDiagD k α β j b0 +
        blockDiagD k α β i b1 * blockDiagD k α β j b1 := by
      rw [← Finset.sum_subset (s₁ := {b0, b1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hbne]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hrne : r.val / 2 ≠ i.val / 2 := by
          intro heq
          rcases Nat.mod_two_eq_zero_or_one r.val with hrm | hrm
          · apply hr.1; ext; dsimp [b0]; omega
          · apply hr.2; ext; dsimp [b1]; omega
        have hzero : blockDiagD k α β i r = 0 := by
          simp [blockDiagD, hi, hrne]
          intro hir
          exact absurd (congrArg (fun t : Fin k => t.val / 2) hir).symm hrne
        rw [hzero, zero_mul]
    rw [hsum]
    by_cases hblock : j.val / 2 = i.val / 2
    · by_cases hij : i = j
      · subst hij
        simp only [dite_eq_left_of_eq_true (eq_true hi), ite_true, blockDiagD, b0, b1]
        rcases Nat.mod_two_eq_zero_or_one i.val with him | him <;>
          simp [hi, him, Nat.mul_div_right _ (by omega : 0 < 2),
                show (2 * (i.val / 2) + 1) / 2 = i.val / 2 by omega,
                show (2 * (i.val / 2)) % 2 = 0 by omega,
                show (2 * (i.val / 2) + 1) % 2 = 1 by omega] <;> ring
      · have hmod : (i.val % 2 = 0 ∧ j.val % 2 = 1) ∨ (i.val % 2 = 1 ∧ j.val % 2 = 0) := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        simp only [hij, ite_false, blockDiagD, b0, b1]
        rcases hmod with ⟨him, hjm⟩ | ⟨him, hjm⟩ <;>
          simp [hi, hblock, him, hjm,
                show (2 * (i.val / 2)) / 2 = i.val / 2 by omega,
                show (2 * (i.val / 2) + 1) / 2 = i.val / 2 by omega,
                show (2 * (i.val / 2)) % 2 = 0 by omega,
                show (2 * (i.val / 2) + 1) % 2 = 1 by omega] <;> ring
    · have hij : i ≠ j := fun h => hblock (by rw [h])
      have hjb0 : blockDiagD k α β j b0 = 0 := by
        have hne : j ≠ b0 := by intro h; apply hblock; rw [h]; dsimp [b0]; omega
        have hdiv : b0.val / 2 ≠ j.val / 2 := by dsimp [b0]; omega
        simp [blockDiagD, hdiv, hne]
      have hjb1 : blockDiagD k α β j b1 = 0 := by
        have hne : j ≠ b1 := by intro h; apply hblock; rw [h]; dsimp [b1]; omega
        have hdiv : b1.val / 2 ≠ j.val / 2 := by dsimp [b1]; omega
        simp [blockDiagD, hdiv, hne]
      simp [hij, hjb0, hjb1]
  · have hsum : ∑ r : Fin k, blockDiagD k α β i r * blockDiagD k α β j r =
        blockDiagD k α β i i * blockDiagD k α β j i := by
      rw [Finset.sum_eq_single i]
      · intro r _ hri
        have : blockDiagD k α β i r = 0 := by simp [blockDiagD, hi, hri.symm]
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp [blockDiagD, hi]
    · have hj0 : blockDiagD k α β j i = 0 := by
        have hdiv : i.val / 2 ≠ j.val / 2 := by omega
        have hne : j ≠ i := fun h => hij h.symm
        simp [blockDiagD, hne, hdiv]
      simp [hij, hj0]

def claim_15 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (rows : Fin k ↪ Fin n),
    A ∈ orthoSet n F →
    IsLCD (rowSpace (A.submatrix rows id))

theorem prove_claim_15 : claim_15 := by
  intro F _ _ n k A rows hA
  have hsub := submatrix_mul_transpose_eq_one A rows hA
  have hdiag : ∀ i : Fin k, dotProduct (A.submatrix rows id i) (A.submatrix rows id i) = 1 := by
    intro i
    have := congr_fun (congr_fun hsub i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using this
  have hoff : ∀ i j : Fin k, i ≠ j → dotProduct (A.submatrix rows id i) (A.submatrix rows id j) = 0 := by
    intro i j hij
    have := congr_fun (congr_fun hsub i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, hij] using this
  exact prove_claim_2 F n k (A.submatrix rows id) hdiag hoff

def claim_16 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (rows : Fin k ↪ Fin n) (lam : Fin k → F),
    A ∈ orthoSet n F →
    (∀ i, lam i ≠ 0) →
    IsLCD (rowSpace (Matrix.diagonal lam * A.submatrix rows id))

theorem prove_claim_16 : claim_16 := by
  intro F _ _ n k A rows lam hA hlam
  set Ak : Matrix (Fin k) (Fin n) F := A.submatrix rows id
  set G : Matrix (Fin k) (Fin n) F := Matrix.diagonal lam * Ak
  have hAk : Ak * Akᵀ = 1 := submatrix_mul_transpose_eq_one A rows hA
  have hGGT : G * Gᵀ = Matrix.diagonal (fun i => lam i * lam i) := by
    calc G * Gᵀ = Matrix.diagonal lam * (Ak * Akᵀ) * Matrix.diagonal lam := by
          simp [G, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal lam * Matrix.diagonal lam := by rw [hAk, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => lam i * lam i) := Matrix.diagonal_mul_diagonal _ _
  have hdet : (G * Gᵀ).det ≠ 0 := by
    rw [hGGT, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hlam i) (hlam i)
  exact (prove_claim_3 F n k G (linearIndependent_of_mul_transpose_det_ne_zero G hdet)).mp hdet

def claim_17 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (rows : Fin k ↪ Fin n) (lam : Fin k → F) (α β : Fin (k / 2) → F),
    A ∈ orthoSet n F →
    (∀ i, lam i ≠ 0) →
    (∀ i, α i ≠ 0) →
    (∀ i, β i ≠ 0) →
    (∀ i, α i ^ 2 + β i ^ 2 ≠ 0) →
    IsLCD (rowSpace (Matrix.diagonal lam * blockDiagD k α β * A.submatrix rows id))

theorem prove_claim_17 : claim_17 := by
  intro F _ _ n k A rows lam α β hA hlam _ _ hab
  set Ak : Matrix (Fin k) (Fin n) F := A.submatrix rows id
  set D : Matrix (Fin k) (Fin k) F := blockDiagD k α β
  set G : Matrix (Fin k) (Fin n) F := Matrix.diagonal lam * D * Ak
  set d : Fin k → F := fun i =>
    if h : i.val / 2 < k / 2 then α ⟨i.val / 2, h⟩ ^ 2 + β ⟨i.val / 2, h⟩ ^ 2 else 1
  have hAk : Ak * Akᵀ = 1 := submatrix_mul_transpose_eq_one A rows hA
  have hDD : D * Dᵀ = Matrix.diagonal d := blockDiagD_mul_transpose k α β
  have hGGT : G * Gᵀ = Matrix.diagonal (fun i => lam i * d i * lam i) := by
    calc G * Gᵀ = Matrix.diagonal lam * (D * (Ak * Akᵀ) * Dᵀ) * Matrix.diagonal lam := by
          simp [G, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal lam * (D * Dᵀ) * Matrix.diagonal lam := by rw [hAk, Matrix.mul_one]
      _ = Matrix.diagonal lam * Matrix.diagonal d * Matrix.diagonal lam := by rw [hDD]
      _ = Matrix.diagonal (fun i => lam i * d i * lam i) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    dsimp [d]
    split_ifs with h
    · exact hab ⟨i.val / 2, h⟩
    · exact one_ne_zero
  have hdet : (G * Gᵀ).det ≠ 0 := by
    rw [hGGT, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (mul_ne_zero (hlam i) (hd i)) (hlam i)
  exact (prove_claim_3 F n k G (linearIndependent_of_mul_transpose_det_ne_zero G hdet)).mp hdet

def claim_18 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k d : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (rows : Fin k ↪ Fin n)
    (a b : F) (lam : Fin n → F),
    A ∈ orthoSet n F →
    hasMinDist (rowSpace (A.submatrix rows id)) d →
    a ≠ 0 → b ≠ 0 → a ^ 2 + b ^ 2 = 0 →
    let hk : k ≤ n := by simpa using Fintype.card_le_of_injective rows rows.injective
    let Cbar := rowSpace (extendTwoCols (A.submatrix rows id) lam hk a b)
    IsLCD Cbar ∧ Module.finrank F Cbar = k ∧ hasMinDistGe Cbar d

theorem prove_claim_18 : claim_18 := by
  intro F _ _ _ n k d A rows a b lam hA hd ha hb hab
  dsimp only
  set hk : k ≤ n := by simpa using Fintype.card_le_of_injective rows rows.injective
  set Gn : Matrix (Fin k) (Fin n) F := A.submatrix rows id
  set Gbar : Matrix (Fin k) (Fin (n + 2)) F := extendTwoCols Gn lam hk a b
  have hGn : Gn * Gnᵀ = 1 := submatrix_mul_transpose_eq_one A rows hA
  have hGbar : Gbar * Gbarᵀ = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hGn i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpre : ∑ r : Fin n, Gbar i r.castSucc.castSucc * Gbar j r.castSucc.castSucc =
        ∑ r : Fin n, Gn i r * Gn j r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Gbar, extendTwoCols, r.isLt]
    rw [hpre, hij]
    have hextra : Gbar i (Fin.last n).castSucc * Gbar j (Fin.last n).castSucc +
        Gbar i (Fin.last (n + 1)) * Gbar j (Fin.last (n + 1)) = 0 := by
      dsimp only [Gbar, extendTwoCols, Matrix.of_apply]
      simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, dite_false,
        ite_true, show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, ite_false]
      rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;>
        simp [hi, hj]
      · linear_combination (lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ * lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) * hab
      · ring
      · ring
      · linear_combination (lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ * lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) * hab
    rw [add_assoc, hextra, add_zero]
  have hdet : (Gbar * Gbarᵀ).det ≠ 0 := by rw [hGbar, Matrix.det_one]; exact one_ne_zero
  have hli : LinearIndependent F (fun i => Gbar i) := linearIndependent_of_mul_transpose_det_ne_zero Gbar hdet
  refine ⟨(prove_claim_3 F (n + 2) k Gbar hli).mp hdet, ?_, ?_⟩
  · rw [rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
  · intro x hx hx0
    rcases (mem_rowSpace_iff Gbar x).mp hx with ⟨c, rfl⟩
    set y : Fin n → F := c ᵥ* Gn
    have hyC : y ∈ rowSpace Gn := (mem_rowSpace_iff Gn y).mpr ⟨c, rfl⟩
    have hliGn : LinearIndependent F (fun i => Gn i) :=
      linearIndependent_of_mul_transpose_det_ne_zero Gn (by rw [hGn, Matrix.det_one]; exact one_ne_zero)
    have hc0 : c ≠ 0 := by
      intro h; apply hx0; simp [h]
    have hy0 : y ≠ 0 := by
      intro h
      dsimp only [y] at h
      rw [vecMul_eq_sum_smul] at h
      exact hc0 (funext fun i => Fintype.linearIndependent_iff.mp hliGn c h i)
    have hdy : d ≤ hammingWeight y := hd.1 y hyC hy0
    have hwt_le : hammingWeight y ≤ hammingWeight (c ᵥ* Gbar) := by
      unfold hammingWeight
      refine Finset.card_le_card_of_injOn (fun r : Fin n => r.castSucc.castSucc) ?_ ?_
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : (c ᵥ* Gbar) r.castSucc.castSucc = y r := by
          simp [y, vecMul, dotProduct, Gbar, extendTwoCols, r.isLt]
        rw [heq]
        exact hr.2
      · intro r1 _ r2 _ h
        simpa [Fin.ext_iff] using h
    exact le_trans hdy hwt_le


private lemma matrixProductMap_injective {F : Type*} [Field F] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) F) (hli : LinearIndependent F (fun i => A i)) :
    Function.Injective (matrixProductMap (n := n) A) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext i r
  have hrow : ∑ t : Fin l, c t r • A t = 0 := by
    ext j
    have h0 := congr_fun hc (finProdFinEquiv (j, r))
    simp only [matrixProductMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
      Pi.zero_apply] at h0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  exact Fintype.linearIndependent_iff.mp hli (fun t => c t r) hrow i

def claim_19 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (l m n : ℕ)
    (C : Fin l → Submodule F (Fin n → F)) (A : Matrix (Fin l) (Fin m) F),
    LinearIndependent F (fun i => A i) →
    Module.finrank F (matrixProductCode C A) = ∑ i : Fin l, Module.finrank F (C i)

theorem prove_claim_19 : claim_19 := by
  intro F _ _ l m n C A hli
  set P : Submodule F (Fin l → Fin n → F) := Submodule.pi Set.univ fun i => C i
  let f : P →ₗ[F] (Fin (m * n) → F) := (matrixProductMap A).domRestrict P
  have hfinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (matrixProductMap_injective A hli hxy)
  have hrange : LinearMap.range f = matrixProductCode C A := by
    ext z
    simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply, matrixProductCode,
      Submodule.mem_map, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hfinj]
  let e : P ≃ₗ[F] (∀ i : Fin l, C i) :=
    { toFun := fun x i => ⟨x.val i, x.property i trivial⟩
      invFun := fun y => ⟨fun i => (y i).val, fun i _ => (y i).property⟩
      left_inv := fun x => by ext i r; rfl
      right_inv := fun y => by ext i r; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private lemma linearIndependent_rows_of_isUnit {F : Type*} [Field F] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A) :
    LinearIndependent F (fun i => A i) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvc : c ᵥ* A = 0 := by
    rw [vecMul_eq_sum_smul]
    exact hc
  have hc0 : c = 0 := by
    have hmul : (c ᵥ* A) ᵥ* A⁻¹ = 0 := by rw [hvc, zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hdet, Matrix.vecMul_one] at hmul
    exact hmul
  intro i
  simp [hc0]

private lemma isUnit_inv_transpose_of_isUnit {F : Type*} [Field F] {l : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A) :
    IsUnit (A⁻¹ᵀ) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : A⁻¹ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hdet, Matrix.transpose_one]
  have hdet_mul : (A⁻¹ᵀ).det * Aᵀ.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨Aᵀ.det, hdet_mul⟩)

private lemma dotProduct_matrixProductMap_inv_transpose {F : Type*} [Field F] {l n : ℕ}
    (A : Matrix (Fin l) (Fin l) F) (hA : IsUnit A)
    (c y : Fin l → Fin n → F) :
    dotProduct (matrixProductMap A c) (matrixProductMap A⁻¹ᵀ y) =
      ∑ i : Fin l, dotProduct (c i) (y i) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  unfold dotProduct
  rw [← finProdFinEquiv.sum_comp]
  simp only [matrixProductMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  calc ∑ j : Fin l, ∑ r : Fin n, (∑ i : Fin l, c i r * A i j) * (∑ t : Fin l, y t r * A⁻¹ j t)
      = ∑ r : Fin n, ∑ j : Fin l, ∑ i : Fin l, ∑ t : Fin l, c i r * y t r * (A i j * A⁻¹ j t) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
    _ = ∑ r : Fin n, ∑ i : Fin l, ∑ t : Fin l, c i r * y t r * (A * A⁻¹) i t := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ r : Fin n, ∑ i : Fin l, c i r * y i r := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hAAinv, Finset.sum_eq_single i]
          · simp
          · intro t _ hti
            simp [hti.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
    _ = ∑ i : Fin l, ∑ r : Fin n, c i r * y i r := Finset.sum_comm

def claim_20 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (l n : ℕ)
    (C : Fin l → Submodule F (Fin n → F)) (A : Matrix (Fin l) (Fin l) F),
    IsUnit A →
    dualCode (matrixProductCode C A) = matrixProductCode (fun i => dualCode (C i)) A⁻¹ᵀ

theorem prove_claim_20 : claim_20 := by
  intro F _ _ l n C A hA
  have hle : matrixProductCode (fun i => dualCode (C i)) A⁻¹ᵀ ≤ dualCode (matrixProductCode C A) := by
    rintro w ⟨y, hy, rfl⟩ v ⟨c, hc, rfl⟩
    rw [dotProduct_matrixProductMap_inv_transpose A hA c y]
    apply Finset.sum_eq_zero
    intro i _
    exact hy i trivial (c i) (hc i trivial)
  have hliA : LinearIndependent F (fun i => A i) := linearIndependent_rows_of_isUnit A hA
  have hliAinv : LinearIndependent F (fun i => A⁻¹ᵀ i) :=
    linearIndependent_rows_of_isUnit A⁻¹ᵀ (isUnit_inv_transpose_of_isUnit A hA)
  have hfr1 := prove_claim_19 F l l n C A hliA
  have hfr2 := prove_claim_19 F l l n (fun i => dualCode (C i)) A⁻¹ᵀ hliAinv
  have hdk := finrank_dualCode (matrixProductCode C A)
  have hsum_dk : (∑ i : Fin l, Module.finrank F (dualCode (C i))) +
      (∑ i : Fin l, Module.finrank F (C i)) = l * n := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i : Fin l, Module.finrank F (dualCode (C i)) + Module.finrank F (C i) = n :=
      fun i => finrank_dualCode (C i)
    simp [this]
  have hfr_eq : Module.finrank F (matrixProductCode (fun i => dualCode (C i)) A⁻¹ᵀ) =
      Module.finrank F (dualCode (matrixProductCode C A)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr_eq).symm

private lemma isLCD_matrixProductCode_of_mul_transpose_diagonal {F : Type} [Field F] [Fintype F]
    {l n : ℕ} (C : Fin l → Submodule F (Fin n → F))
    (A : Matrix (Fin l) (Fin l) F) (d : Fin l → F)
    (hAAT : A * Aᵀ = Matrix.diagonal d) (hd : ∀ i, d i ≠ 0) :
    IsLCD (matrixProductCode C A) ↔ ∀ i : Fin l, IsLCD (C i) := by
  have hdet_prod : (A * Aᵀ).det ≠ 0 := by
    rw [hAAT, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet_prod
    exact left_ne_zero_of_mul hdet_prod
  have hunitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdetA)
  have hliA : LinearIndependent F (fun i => A i) := linearIndependent_rows_of_isUnit A hunitA
  have hinjA := matrixProductMap_injective (n := n) A hliA
  have hinvT : A⁻¹ᵀ = Matrix.diagonal (fun i => (d i)⁻¹) * A := by
    have hdetT : IsUnit Aᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdetA
    have h1 : A⁻¹ᵀ * Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA),
        Matrix.transpose_one]
    have h2 : (Matrix.diagonal (fun i => (d i)⁻¹) * A) * Aᵀ = 1 := by
      rw [Matrix.mul_assoc, hAAT, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hd i)]
      · simp [hij]
    have h3 : A⁻¹ᵀ * Aᵀ = (Matrix.diagonal (fun i => (d i)⁻¹) * A) * Aᵀ := h1.trans h2.symm
    have h4 := congrArg (fun M => M * Aᵀ⁻¹) h3
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ hdetT] using h4
  have hdiag_map : ∀ (u : Fin l → F) (y : Fin l → Fin n → F),
      matrixProductMap (Matrix.diagonal u * A) y = matrixProductMap A (fun i => u i • y i) := by
    intro u y
    ext idx
    simp only [matrixProductMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_mul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdual_eq : dualCode (matrixProductCode C A) = matrixProductCode (fun i => dualCode (C i)) A := by
    rw [prove_claim_20 F l n C A hunitA, hinvT]
    ext z
    simp only [matrixProductCode, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i => (d i)⁻¹ • y i, fun i => Submodule.smul_mem _ _ (hy i), ?_⟩
      exact (hdiag_map _ y).symm
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i => d i • y i, fun i => Submodule.smul_mem _ _ (hy i), ?_⟩
      rw [hdiag_map]
      congr 1
      ext i r
      simp [inv_mul_cancel_left₀ (hd i)]
  constructor
  · intro hLCD i
    rw [IsLCD, eq_bot_iff]
    intro x hx
    let c : Fin l → Fin n → F := fun j => if j = i then x else 0
    have hcC : matrixProductMap A c ∈ matrixProductCode C A := by
      refine ⟨c, fun j _ => ?_, rfl⟩
      dsimp only [c]
      split_ifs with hj
      · subst hj; exact hx.1
      · exact Submodule.zero_mem _
    have hcD : matrixProductMap A c ∈ dualCode (matrixProductCode C A) := by
      rw [hdual_eq]
      refine ⟨c, fun j _ => ?_, rfl⟩
      dsimp only [c]
      split_ifs with hj
      · subst hj; exact hx.2
      · exact Submodule.zero_mem _
    have h0 : matrixProductMap A c = 0 := by
      have hinf : matrixProductMap A c ∈ matrixProductCode C A ⊓ dualCode (matrixProductCode C A) :=
        ⟨hcC, hcD⟩
      rw [hLCD] at hinf
      exact hinf
    have hc0 : c = 0 := hinjA (by rw [h0, map_zero])
    have := congr_fun hc0 i
    simpa [c] using this
  · intro hall
    rw [IsLCD, eq_bot_iff]
    intro z hz
    rcases hz.1 with ⟨c, hc, rfl⟩
    have hzD := hz.2
    rw [hdual_eq] at hzD
    rcases hzD with ⟨y, hy, hcy⟩
    have hceq : c = y := hinjA hcy.symm
    have hc0 : c = 0 := by
      ext i r
      have hmem : c i ∈ C i ⊓ dualCode (C i) := ⟨hc i trivial, hceq ▸ hy i trivial⟩
      rw [hall i] at hmem
      have hci : c i = 0 := hmem
      simp [hci]
    rw [hc0, map_zero]
    rfl

def claim_21 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (l n : ℕ)
    (C : Fin l → Submodule F (Fin n → F)) (A : Matrix (Fin l) (Fin l) F),
    A ∈ orthoSet l F →
    (IsLCD (matrixProductCode C A) ↔ ∀ i : Fin l, IsLCD (C i))

theorem prove_claim_21 : claim_21 := by
  intro F _ _ l n C A hA
  have hAAT : A * Aᵀ = Matrix.diagonal (fun _ : Fin l => (1 : F)) := by
    rw [hA, Matrix.diagonal_one]
  exact isLCD_matrixProductCode_of_mul_transpose_diagonal C A _ hAAT (fun _ => one_ne_zero)

def claim_22 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (l n : ℕ)
    (C : Fin l → Submodule F (Fin n → F)) (A : Matrix (Fin l) (Fin l) F)
    (a : Fin l → F),
    A ∈ orthoSet l F →
    (∀ i, a i ≠ 0) →
    (IsLCD (matrixProductCode C (Matrix.diagonal a * A)) ↔ ∀ i : Fin l, IsLCD (C i))

theorem prove_claim_22 : claim_22 := by
  intro F _ _ l n C A a hA ha
  have hAAT : (Matrix.diagonal a * A) * (Matrix.diagonal a * A)ᵀ =
      Matrix.diagonal (fun i => a i * a i) := by
    calc (Matrix.diagonal a * A) * (Matrix.diagonal a * A)ᵀ
        = Matrix.diagonal a * (A * Aᵀ) * Matrix.diagonal a := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal a * Matrix.diagonal a := by rw [hA, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => a i * a i) := Matrix.diagonal_mul_diagonal _ _
  exact isLCD_matrixProductCode_of_mul_transpose_diagonal C _ _ hAAT
    (fun i => mul_ne_zero (ha i) (ha i))

def claim_23 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (l n : ℕ)
    (C : Fin l → Submodule F (Fin n → F)) (A : Matrix (Fin l) (Fin l) F)
    (lam : Fin l → F) (α β : Fin (l / 2) → F),
    A ∈ orthoSet l F →
    (∀ i, lam i ≠ 0) →
    (∀ i, α i ≠ 0) →
    (∀ i, β i ≠ 0) →
    (∀ i, α i ^ 2 + β i ^ 2 ≠ 0) →
    (IsLCD (matrixProductCode C (Matrix.diagonal lam * blockDiagD l α β * A)) ↔
      ∀ i : Fin l, IsLCD (C i))

theorem prove_claim_23 : claim_23 := by
  intro F _ _ l n C A lam α β hA hlam _ _ hab
  set D : Matrix (Fin l) (Fin l) F := blockDiagD l α β
  set d : Fin l → F := fun i =>
    if h : i.val / 2 < l / 2 then α ⟨i.val / 2, h⟩ ^ 2 + β ⟨i.val / 2, h⟩ ^ 2 else 1
  have hDD : D * Dᵀ = Matrix.diagonal d := blockDiagD_mul_transpose l α β
  have hAAT : (Matrix.diagonal lam * D * A) * (Matrix.diagonal lam * D * A)ᵀ =
      Matrix.diagonal (fun i => lam i * d i * lam i) := by
    calc (Matrix.diagonal lam * D * A) * (Matrix.diagonal lam * D * A)ᵀ
        = Matrix.diagonal lam * (D * (A * Aᵀ) * Dᵀ) * Matrix.diagonal lam := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal lam * (D * Dᵀ) * Matrix.diagonal lam := by rw [hA, Matrix.mul_one]
      _ = Matrix.diagonal lam * Matrix.diagonal d * Matrix.diagonal lam := by rw [hDD]
      _ = Matrix.diagonal (fun i => lam i * d i * lam i) := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hd : ∀ i, d i ≠ 0 := by
    intro i; dsimp [d]; split_ifs with h
    · exact hab ⟨i.val / 2, h⟩
    · exact one_ne_zero
  exact isLCD_matrixProductCode_of_mul_transpose_diagonal C _ _ hAAT
    (fun i => mul_ne_zero (mul_ne_zero (hlam i) (hd i)) (hlam i))

def claim_24 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (ℓ n : ℕ) (B : Module.Basis (Fin ℓ) F K) (C : Submodule K (Fin n → K)),
    (∀ i j : Fin ℓ, Algebra.trace F K (B i * B j) = if i = j then 1 else 0) →
    (IsLCD C ↔ IsLCD (Submodule.map (selfDualProj B) (C.restrictScalars F)))

theorem prove_claim_24 : claim_24 := by
  intro F K _ _ _ _ _ ℓ n B C hB
  have hℓ : 0 < ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    have h1 := B.sum_repr (1 : K)
    simp at h1
  let i0 : Fin ℓ := ⟨0, hℓ⟩
  have hproj_dot : ∀ x y : Fin n → K,
      dotProduct (selfDualProj B x) (selfDualProj B y) = Algebra.trace F K (dotProduct x y) := by
    intro x y
    unfold dotProduct
    rw [← finProdFinEquiv.sum_comp]
    simp only [selfDualProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hxr : x r = ∑ j : Fin ℓ, B.repr (x r) j • B j := (B.sum_repr (x r)).symm
    have hyr : y r = ∑ k : Fin ℓ, B.repr (y r) k • B k := (B.sum_repr (y r)).symm
    conv_rhs => rw [hxr, hyr]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [hB j j, mul_comm]
    · intro k _ hkj
      rw [hB j k, ite_eq_right_iff.mpr (fun h => absurd h.symm hkj), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hproj_inj : Function.Injective (selfDualProj (n := n) B) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext r
    apply B.repr.injective
    ext j
    have h0 := congr_fun hx (finProdFinEquiv (r, j))
    simp only [selfDualProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
      Pi.zero_apply] at h0
    simpa using h0
  have hproj_surj : Function.Surjective (selfDualProj (n := n) B) := by
    intro v
    refine ⟨fun r => B.repr.symm (Finsupp.equivFunOnFinite.symm fun j => v (finProdFinEquiv (r, j))), ?_⟩
    ext idx
    rcases finProdFinEquiv.surjective idx with ⟨⟨r, j⟩, rfl⟩
    simp only [selfDualProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  have hdual_map : dualCode (Submodule.map (selfDualProj B) (C.restrictScalars F)) =
      Submodule.map (selfDualProj B) ((dualCode C).restrictScalars F) := by
    ext w
    rcases hproj_surj w with ⟨y, rfl⟩
    constructor
    · intro hw
      refine ⟨y, ?_, rfl⟩
      intro x hx
      by_contra hz
      set z : K := dotProduct x y
      let α : K := z⁻¹ * (B i0 * B i0)
      have hαx : α • x ∈ C := Submodule.smul_mem C α hx
      have h0 : dotProduct (selfDualProj B (α • x)) (selfDualProj B y) = 0 :=
        hw (selfDualProj B (α • x)) ⟨α • x, hαx, rfl⟩
      rw [hproj_dot] at h0
      have hdot_smul : dotProduct (α • x) y = B i0 * B i0 := by
        rw [smul_dotProduct, smul_eq_mul]
        change (z⁻¹ * (B i0 * B i0)) * z = B i0 * B i0
        rw [mul_comm (z⁻¹) _, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      rw [hdot_smul, hB i0 i0, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h0
      exact one_ne_zero h0
    · rintro ⟨y', hy', hy'eq⟩ u ⟨x, hx, rfl⟩
      have hyeq : y' = y := hproj_inj hy'eq
      subst hyeq
      rw [hproj_dot, hy' x hx, map_zero]
  constructor
  · intro hLCD
    rw [IsLCD, hdual_map, eq_bot_iff]
    intro w hw
    rcases hw.1 with ⟨x, hxC, rfl⟩
    rcases hw.2 with ⟨y, hyD, hxy⟩
    have hyeq : y = x := hproj_inj hxy
    have hxD : x ∈ dualCode C := hyeq ▸ hyD
    have hx0 : x = 0 := by
      have hinf : x ∈ C ⊓ dualCode C := ⟨hxC, hxD⟩
      rw [hLCD] at hinf
      exact hinf
    rw [hx0, map_zero]
    rfl
  · intro hLCD
    rw [IsLCD, eq_bot_iff]
    intro x hx
    have hmem : selfDualProj B x ∈
        Submodule.map (selfDualProj B) (C.restrictScalars F) ⊓
          dualCode (Submodule.map (selfDualProj B) (C.restrictScalars F)) := by
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rw [hdual_map]
      exact ⟨x, hx.2, rfl⟩
    rw [hLCD] at hmem
    have h0 : selfDualProj B x = 0 := hmem
    exact hproj_inj (by rw [h0, map_zero])

end Audit.A3508
