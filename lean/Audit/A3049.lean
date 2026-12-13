import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Audit.A3049

open CategoryTheory
open scoped TensorProduct CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

/-!
Formalization of selected claims from Balagovic and Kolb (1507.06276v2):
- claim_1: Lemma 2.2 (lem:detA) [REFUTED]
- claim_2: Proposition 4.5 (prop:cylinderRE) [PROVED]
- claim_3: Proposition 4.14 (prop:Kdkm) [PROVED]
-/

-- ============================================================
-- Claim 1: Lemma 2.2 (lem:detA)
-- ============================================================

def IsSymmetrizableGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (ε : Fin n → ℕ) : Prop :=
  (∀ i, A i i = 2) ∧
  (∀ i j, i ≠ j → A i j ≤ 0) ∧
  (∀ i j, A i j = 0 ↔ A j i = 0) ∧
  (∀ i, 0 < ε i) ∧
  (Finset.univ.gcd ε = 1) ∧
  (∀ i j, (ε i : ℤ) * A i j = (ε j : ℤ) * A j i)

noncomputable def cartanRank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (A.map (Int.cast : ℤ → ℂ)).rank

noncomputable def extendedCartanMatrix {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (ε : Fin n → ℕ) (B : Matrix (Fin r) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) ℂ :=
  Matrix.fromBlocks
    (A.map (Int.cast : ℤ → ℂ))
    (Matrix.of fun i s => B s i / (ε i : ℂ))
    B
    0

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (ε : Fin n → ℕ),
    IsSymmetrizableGCM A ε →
    ∀ (H : Type) [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
      (h : Fin n → H) (α : Fin n → Module.Dual ℂ H)
      (d : Fin (n - cartanRank A) → H)
      (Bform : H →ₗ[ℂ] Module.Dual ℂ H),
      Module.finrank ℂ H = 2 * n - cartanRank A →
      LinearIndependent ℂ h →
      LinearIndependent ℂ α →
      (∀ i j, α j (h i) = (A i j : ℂ)) →
      LinearIndependent ℂ (Sum.elim h d) →
      Submodule.span ℂ (Set.range (Sum.elim h d)) = ⊤ →
      (∀ i s, ∃ z : ℤ, α i (d s) = (z : ℂ)) →
      (∀ x y, Bform x y = Bform y x) →
      (hBij : Function.Bijective Bform) →
      (∀ i x, Bform (h i) x = α i x / (ε i : ℂ)) →
      (∀ s t, Bform (d s) (d t) = 0) →
      let Bmat : Matrix (Fin (n - cartanRank A)) (Fin n) ℂ :=
        Matrix.of fun s j => α j (d s)
      let Aext := extendedCartanMatrix A ε Bmat
      let QveeExt : Submodule ℤ H := Submodule.span ℤ (Set.range (Sum.elim h d))
      let P : Set (Module.Dual ℂ H) := {lam | ∀ v ∈ QveeExt, ∃ z : ℤ, lam v = (z : ℂ)}
      let β : Fin (n - cartanRank A) → Module.Dual ℂ H := fun s => Bform (d s)
      let Qext : Submodule ℤ (Module.Dual ℂ H) :=
        Submodule.span ℤ (Set.range (Sum.elim α β))
      let Pvee : Set H := {x | ∀ lam ∈ Qext, ∃ z : ℤ, lam x = (z : ℂ)}
      let invB := (Equiv.ofBijective Bform hBij).symm
      let dualForm : Module.Dual ℂ H → Module.Dual ℂ H → ℂ :=
        fun lam mu => Bform (invB lam) (invB mu)
      (∀ lam ∈ P, ∀ mu ∈ P, ∃ z : ℤ, dualForm lam mu = (z : ℂ) / Aext.det) ∧
      (∀ lam ∈ P, ∀ x ∈ Pvee, ∃ z : ℤ, lam x = (z : ℂ) / Aext.det)

-- Counterexample to Lemma 2.2: twisted affine D_4^(3) Cartan matrix
private def ceA : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 0; -1, 2, -3; 0, -1, 2]

private def ceEps : Fin 3 → ℕ := ![1, 1, 3]

private lemma ceA_gcm : IsSymmetrizableGCM ceA ceEps := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ceA]
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i; fin_cases i <;> decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma ceA_rank : cartanRank ceA = 2 := by
  unfold cartanRank
  let AC : Matrix (Fin 3) (Fin 3) ℂ := ceA.map (Int.cast : ℤ → ℂ)
  change AC.rank = 2
  have hle : AC.rank ≤ 2 := by
    have hker_ne : LinearMap.ker (Matrix.mulVecLin AC) ≠ ⊥ := by
      intro hbot
      have hmem : (![1, 2, 1] : Fin 3 → ℂ) ∈ LinearMap.ker (Matrix.mulVecLin AC) := by
        rw [LinearMap.mem_ker]
        ext i
        fin_cases i <;> simp [AC, ceA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congr_fun hmem 0
      norm_num at h0
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin AC)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        (let ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
         ⟨⟨v, hv⟩, by simpa using hv0⟩)
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin AC)
    have hdim : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    change Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin AC)) ≤ 2
    omega
  have hge : 2 ≤ AC.rank := by
    let v : Fin 2 → LinearMap.range (Matrix.mulVecLin AC) := fun i =>
      ⟨Matrix.mulVecLin AC (Pi.single i.castSucc 1), ⟨Pi.single i.castSucc 1, rfl⟩⟩
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval : ∑ i : Fin 2, g i • Matrix.mulVecLin AC (Pi.single i.castSucc 1) = 0 := by
        have h1 := congr_arg Subtype.val hg
        simpa [v, Submodule.coe_sum, Submodule.coe_smul] using h1
      have h0 := congr_fun hval 0
      have h1 := congr_fun hval 1
      simp [AC, ceA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] at h0 h1
      intro i
      fin_cases i
      · change g 0 = 0; linear_combination (2 / 3 : ℂ) * h0 + (1 / 3 : ℂ) * h1
      · change g 1 = 0; linear_combination (1 / 3 : ℂ) * h0 + (2 / 3 : ℂ) * h1
    have hcard := hli.fintype_card_le_finrank
    simpa [Matrix.rank] using hcard
  omega

private def ceH (i : Fin 3) : Fin 4 → ℂ := Pi.single i.castSucc 1

private def ceD (_s : Fin (3 - cartanRank ceA)) : Fin 4 → ℂ := Pi.single (3 : Fin 4) 1

-- Linear-map construction for ceAlpha
private def linComb4 (c0 c1 c2 c3 : ℂ) : Module.Dual ℂ (Fin 4 → ℂ) where
  toFun x := c0 * x 0 + c1 * x 1 + c2 * x 2 + c3 * x 3
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

private def ceAlpha' (j : Fin 3) : Module.Dual ℂ (Fin 4 → ℂ) :=
  match j with
  | ⟨0, _⟩ => linComb4 2 (-1) 0 0
  | ⟨1, _⟩ => linComb4 (-1) 2 (-1) 0
  | ⟨2, _⟩ => linComb4 0 (-3) 2 1

private noncomputable def ceG : Matrix (Fin 4) (Fin 4) ℂ :=
  !![2, -1, 0, 0;
     -1, 2, -1, 0;
     0, -1, (2 : ℂ) / 3, (1 : ℂ) / 3;
     0, 0, (1 : ℂ) / 3, 0]

private noncomputable def ceBform : (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 4 → ℂ) where
  toFun x :=
    { toFun := fun y => dotProduct x (ceG.mulVec y)
      map_add' := fun y z => by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r y => by simp [Matrix.mulVec_smul, dotProduct_smul] }
  map_add' x y := by ext z; simp [add_dotProduct]
  map_smul' r x := by ext z; simp [smul_dotProduct]

private lemma ceBform_apply (x y : Fin 4 → ℂ) :
    ceBform x y =
      2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1
      - x 1 * y 2 - x 2 * y 1 + (2 / 3 : ℂ) * x 2 * y 2
      + (1 / 3 : ℂ) * x 2 * y 3 + (1 / 3 : ℂ) * x 3 * y 2 := by
  simp [ceBform, ceG, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma ceBform_symm (x y : Fin 4 → ℂ) : ceBform x y = ceBform y x := by
  rw [ceBform_apply, ceBform_apply]; ring

private lemma ceBform_bij : Function.Bijective ceBform := by
  have hinj : Function.Injective ceBform := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ceBform x (Pi.single 0 1) = 0 := by rw [hx]; rfl
    have h1 : ceBform x (Pi.single 1 1) = 0 := by rw [hx]; rfl
    have h2 : ceBform x (Pi.single 2 1) = 0 := by rw [hx]; rfl
    have h3 : ceBform x (Pi.single 3 1) = 0 := by rw [hx]; rfl
    simp [ceBform_apply] at h0 h1 h2 h3
    ext i
    fin_cases i
    · change x 0 = 0; linear_combination (2 / 3 : ℂ) * h0 + (1 / 3 : ℂ) * h1 + (1 / 3 : ℂ) * h3
    · change x 1 = 0; linear_combination (1 / 3 : ℂ) * h0 + (2 / 3 : ℂ) * h1 + (2 / 3 : ℂ) * h3
    · change x 2 = 0; exact h3
    · change x 3 = 0; linear_combination h0 + 2 * h1 + 3 * h2
  have hsurj : Function.Surjective ceBform := by
    intro lam
    let c0 := lam (Pi.single 0 1)
    let c1 := lam (Pi.single 1 1)
    let c2 := lam (Pi.single 2 1)
    let c3 := lam (Pi.single 3 1)
    refine ⟨![(2 / 3 : ℂ) * c0 + (1 / 3 : ℂ) * c1 + c3,
              (1 / 3 : ℂ) * c0 + (2 / 3 : ℂ) * c1 + 2 * c3,
              3 * c3,
              c0 + 2 * c1 + 3 * c2], ?_⟩
    apply LinearMap.ext
    intro y
    have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 +
        y 2 • Pi.single 2 1 + y 3 • Pi.single 3 1 := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hy]
    simp [ceBform_apply, c0, c1, c2, c3]
    ring
  exact ⟨hinj, hsurj⟩

theorem refute_claim_1 : ¬ claim_1 := by
  intro hclaim
  have hrank : cartanRank ceA = 2 := ceA_rank
  have hfinrank : Module.finrank ℂ (Fin 4 → ℂ) = 2 * 3 - cartanRank ceA := by
    rw [hrank]; simp
  have hH_li : LinearIndependent ℂ ceH := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congr_fun hg i.castSucc
    simp [ceH, Fin.sum_univ_three] at hi
    fin_cases i <;> simpa using hi
  have hA_li : LinearIndependent ℂ ceAlpha' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h3 := congr_arg (fun f : Module.Dual ℂ (Fin 4 → ℂ) => f (Pi.single 3 1)) hg
    have h2 := congr_arg (fun f : Module.Dual ℂ (Fin 4 → ℂ) => f (Pi.single 2 1)) hg
    have h0 := congr_arg (fun f : Module.Dual ℂ (Fin 4 → ℂ) => f (Pi.single 0 1)) hg
    simp [ceAlpha', linComb4, Fin.sum_univ_three] at h0 h2 h3
    intro i
    fin_cases i
    · change g 0 = 0; linear_combination (1 / 2 : ℂ) * h0 - (1 / 2 : ℂ) * h2 + h3
    · change g 1 = 0; linear_combination -h2 + 2 * h3
    · change g 2 = 0; exact h3
  have hpair : ∀ i j, ceAlpha' j (ceH i) = (ceA i j : ℂ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ceAlpha', ceH, ceA, linComb4]
  have hElim_li : LinearIndependent ℂ (Sum.elim ceH ceD) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (∑ i : Fin 3, g (Sum.inl i) • ceH i) +
        (∑ s : Fin (3 - cartanRank ceA), g (Sum.inr s) • ceD s) = 0 := by
      simpa [Fintype.sum_sum_type] using hg
    intro x
    cases x with
    | inl i =>
      have hi := congr_fun hsum i.castSucc
      simp [ceH, ceD, Fin.sum_univ_three] at hi
      fin_cases i <;> simpa using hi
    | inr s =>
      have h3 := congr_fun hsum 3
      simp [ceH, ceD, Fin.sum_univ_three] at h3
      have hcard : Fintype.card (Fin (3 - cartanRank ceA)) = 1 := by simp [hrank]
      have hs : ∀ t : Fin (3 - cartanRank ceA), t = s := fun t => by
        have ht := t.isLt; have hs' := s.isLt; ext; omega
      rw [Finset.sum_eq_single s (fun t _ hne => False.elim (hne (hs t))) (fun h => False.elim (h (Finset.mem_univ s)))] at h3
      exact h3
  have hElim_span : Submodule.span ℂ (Set.range (Sum.elim ceH ceD)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hs0 : (0 : ℕ) < 3 - cartanRank ceA := by omega
    let s0 : Fin (3 - cartanRank ceA) := ⟨0, hs0⟩
    have hx : x = x 0 • ceH 0 + x 1 • ceH 1 + x 2 • ceH 2 + x 3 • ceD s0 := by
      ext i; fin_cases i <;> simp [ceH, ceD]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr s0, rfl⟩)
  have hAd_int : ∀ i s, ∃ z : ℤ, ceAlpha' i (ceD s) = (z : ℂ) := by
    intro i s
    fin_cases i
    · exact ⟨0, by simp [ceAlpha', ceD, linComb4]⟩
    · exact ⟨0, by simp [ceAlpha', ceD, linComb4]⟩
    · exact ⟨1, by simp [ceAlpha', ceD, linComb4]⟩
  have hBh : ∀ i x, ceBform (ceH i) x = ceAlpha' i x / (ceEps i : ℂ) := by
    intro i x
    fin_cases i <;> simp [ceBform_apply, ceH, ceAlpha', ceEps, linComb4] <;> ring
  have hBdd : ∀ s t, ceBform (ceD s) (ceD t) = 0 := by
    intro s t; simp [ceBform_apply, ceD]
  have hres := hclaim 3 ceA ceEps ceA_gcm (Fin 4 → ℂ) ceH ceAlpha' ceD ceBform
    hfinrank hH_li hA_li hpair hElim_li hElim_span hAd_int ceBform_symm ceBform_bij hBh hBdd
  -- Extract the P x P statement and evaluate at lam = e_0^*
  let lam0 : Module.Dual ℂ (Fin 4 → ℂ) := linComb4 1 0 0 0
  have hlam0_mem : ∀ v ∈ Submodule.span ℤ (Set.range (Sum.elim ceH ceD)),
      ∃ z : ℤ, lam0 v = (z : ℂ) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u, rfl⟩
      cases u with
      | inl i =>
        fin_cases i
        · exact ⟨1, by simp [lam0, ceH, linComb4]⟩
        · exact ⟨0, by simp [lam0, ceH, linComb4]⟩
        · exact ⟨0, by simp [lam0, ceH, linComb4]⟩
      | inr s =>
        exact ⟨0, by simp [lam0, ceD, linComb4]⟩
    · exact ⟨0, by simp [lam0, linComb4]⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
      exact ⟨zx + zy, by simp [map_add, hzx, hzy]⟩
    · rintro r x _ ⟨zx, hzx⟩
      refine ⟨r * zx, ?_⟩
      calc lam0 (r • x) = r • lam0 x := lam0.toAddMonoidHom.map_zsmul r x
        _ = (r : ℂ) * (zx : ℂ) := by rw [hzx, zsmul_eq_mul]
        _ = ((r * zx : ℤ) : ℂ) := by push_cast; rfl
  obtain ⟨z, hz⟩ := hres.1 lam0 hlam0_mem lam0 hlam0_mem
  -- Compute invB lam0 = ![2/3, 1/3, 0, 1]
  let v0 : Fin 4 → ℂ := ![(2 : ℂ) / 3, (1 : ℂ) / 3, 0, 1]
  have hBv0 : ceBform v0 = lam0 := by
    ext y
    simp [ceBform_apply, v0, lam0, linComb4]
    ring
  have hinv_v0 : (Equiv.ofBijective ceBform ceBform_bij).symm lam0 = v0 := by
    rw [Equiv.symm_apply_eq]
    exact hBv0.symm
  have hdual : ceBform ((Equiv.ofBijective ceBform ceBform_bij).symm lam0)
      ((Equiv.ofBijective ceBform ceBform_bij).symm lam0) = (2 : ℂ) / 3 := by
    rw [hinv_v0, hBv0]
    simp [lam0, v0, linComb4]
  -- Compute det Aext = -1
  let Bmat : Matrix (Fin (3 - cartanRank ceA)) (Fin 3) ℂ :=
    Matrix.of fun s j => ceAlpha' j (ceD s)
  let Aext := extendedCartanMatrix ceA ceEps Bmat
  have hdet : Aext.det = -1 := by
    have hs1 : 3 - cartanRank ceA = 1 := by omega
    let e : Fin 3 ⊕ Fin (3 - cartanRank ceA) ≃ Fin 4 :=
      { toFun := Sum.elim Fin.castSucc (fun _ => 3)
        invFun := fun i => match i.val with
          | 0 => Sum.inl 0
          | 1 => Sum.inl 1
          | 2 => Sum.inl 2
          | _ => Sum.inr ⟨0, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl i => fin_cases i <;> rfl
          | inr s =>
            have hs0 : s.val = 0 := by omega
            simp; ext; omega
        right_inv := fun i => by
          fin_cases i <;> rfl }
    have he_val : ∀ i : Fin 4, e.symm i =
        match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inl 2
        | _ => Sum.inr ⟨0, by omega⟩ := fun _ => rfl
    have hdet_eq : Aext.det = (Aext.submatrix e.symm e.symm).det := by
      rw [← Matrix.reindex_apply, Matrix.det_reindex_self]
    rw [hdet_eq]
    have hBmat : ∀ s j, Bmat s j = if j = 2 then (1 : ℂ) else 0 := by
      intro s j; fin_cases j <;> simp [Bmat, ceAlpha', ceD, linComb4]
    have hM : Aext.submatrix e.symm e.symm =
        !![(2 : ℂ), -1, 0, 0;
           -1, 2, -3, 0;
           0, -1, 2, (1 : ℂ) / 3;
           0, 0, 1, 0] := by
      ext i j
      rw [Matrix.submatrix_apply, he_val, he_val]
      fin_cases i <;> fin_cases j <;>
        (dsimp [Aext, extendedCartanMatrix, Matrix.fromBlocks];
         simp [Sum.elim, hBmat, ceEps]) <;>
        simp [ceA]
    rw [hM, Matrix.det_succ_row _ 3]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    norm_num
  change ceBform ((Equiv.ofBijective ceBform ceBform_bij).symm lam0)
      ((Equiv.ofBijective ceBform ceBform_bij).symm lam0) = (z : ℂ) / Aext.det at hz
  rw [hdual, hdet] at hz
  simp only [div_neg, div_one] at hz
  have h3z : ((-3 * z : ℤ) : ℂ) = (2 : ℂ) := by
    push_cast
    linear_combination 3 * hz.symm
  have h3z_int : (-3 : ℤ) * z = 2 := by exact_mod_cast h3z
  omega

-- ============================================================
-- Claim 2: Proposition 4.5 (prop:cylinderRE)
-- ============================================================

structure TensorPair (Obj : Type) [CategoryTheory.Category.{0} Obj]
    [CategoryTheory.MonoidalCategory.{0} Obj] [CategoryTheory.BraidedCategory.{0} Obj] where
  HomB : Obj → Obj → Type
  idB : ∀ X : Obj, HomB X X
  compB : ∀ {X Y Z : Obj}, HomB Y Z → HomB X Y → HomB X Z
  compB_id : ∀ {X Y : Obj} (f : HomB X Y), compB f (idB X) = f
  id_compB : ∀ {X Y : Obj} (f : HomB X Y), compB (idB Y) f = f
  compB_assoc : ∀ {W X Y Z : Obj} (h : HomB Y Z) (g : HomB X Y) (f : HomB W X),
    compB (compB h g) f = compB h (compB g f)
  incl : ∀ {X Y : Obj}, (X ⟶ Y) → HomB X Y
  incl_injective : ∀ {X Y : Obj}, Function.Injective (@incl X Y)
  incl_id : ∀ X : Obj, incl (𝟙 X) = idB X
  incl_comp : ∀ {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z),
    incl (f ≫ g) = compB (incl g) (incl f)
  actHom : ∀ {M M' N N' : Obj}, HomB M M' → (N ⟶ N') → HomB (M ⊗ N) (M' ⊗ N')
  actHom_id : ∀ M N : Obj, actHom (idB M) (𝟙 N) = idB (M ⊗ N)
  actHom_comp : ∀ {M M' M'' N N' N'' : Obj}
    (f2 : HomB M' M'') (f1 : HomB M M') (g2 : N' ⟶ N'') (g1 : N ⟶ N'),
    actHom (compB f2 f1) (g1 ≫ g2) = compB (actHom f2 g2) (actHom f1 g1)
  actHom_restrict : ∀ {M M' N N' : Obj} (f : M ⟶ M') (g : N ⟶ N'),
    actHom (incl f) g = incl (f ⊗ₘ g)
  assoc_natural : ∀ {M M' N N' P P' : Obj} (f : HomB M M') (g : N ⟶ N') (h : P ⟶ P'),
    compB (incl (α_ M' N' P').hom) (actHom (actHom f g) h) =
      compB (actHom f (g ⊗ₘ h)) (incl (α_ M N P).hom)
  rightUnitor_natural : ∀ {M M' : Obj} (f : HomB M M'),
    compB (incl (ρ_ M').hom) (actHom f (𝟙 (𝟙_ Obj))) = compB f (incl (ρ_ M).hom)

structure CylinderTwist {Obj : Type} [CategoryTheory.Category.{0} Obj]
    [CategoryTheory.MonoidalCategory.{0} Obj] [CategoryTheory.BraidedCategory.{0} Obj]
    (P : TensorPair Obj) where
  t : ∀ M : Obj, P.HomB M M
  t_inv : ∀ M : Obj, P.HomB M M
  t_comp_inv : ∀ M : Obj, P.compB (t M) (t_inv M) = P.idB M
  inv_comp_t : ∀ M : Obj, P.compB (t_inv M) (t M) = P.idB M
  natural : ∀ {M N : Obj} (f : M ⟶ N),
    P.compB (t N) (P.incl f) = P.compB (P.incl f) (t M)
  fusion : ∀ M N : Obj,
    t (M ⊗ N) =
      P.compB (P.actHom (t M) (𝟙 N))
        (P.compB (P.incl (β_ N M).hom)
          (P.compB (P.actHom (t N) (𝟙 M)) (P.incl (β_ M N).hom)))

def claim_2 : Prop :=
  ∀ (Obj : Type) [CategoryTheory.Category.{0} Obj]
    [CategoryTheory.MonoidalCategory.{0} Obj] [CategoryTheory.BraidedCategory.{0} Obj]
    (P : TensorPair Obj) (ct : CylinderTwist P) (M N : Obj),
    P.compB (P.actHom (ct.t M) (𝟙 N))
      (P.compB (P.incl (β_ N M).hom)
        (P.compB (P.actHom (ct.t N) (𝟙 M)) (P.incl (β_ M N).hom))) =
    P.compB (P.incl (β_ N M).hom)
      (P.compB (P.actHom (ct.t N) (𝟙 M))
        (P.compB (P.incl (β_ M N).hom) (P.actHom (ct.t M) (𝟙 N))))

theorem prove_claim_2 : claim_2 := by
  intro Obj _ _ _ P ct M N
  have hnat := ct.natural (β_ N M).hom
  rw [ct.fusion M N, ct.fusion N M] at hnat
  have hcancel := congr_arg (fun u => P.compB u (P.incl (β_ N M).inv)) hnat
  have hinv : P.compB (P.incl (β_ N M).hom) (P.incl (β_ N M).inv) = P.idB (M ⊗ N) := by
    rw [← P.incl_comp, CategoryTheory.Iso.inv_hom_id, P.incl_id]
  simpa only [P.compB_assoc, hinv, P.compB_id] using hcancel

-- ============================================================
-- Claim 3: Proposition 4.14 (prop:Kdkm)
-- ============================================================

noncomputable def hopfLeg0 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.includeLeft

noncomputable def hopfLeg1 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft

noncomputable def hopfLeg2 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight

private lemma hopfLeg0_comm_1 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] (a b : H) :
    Commute (hopfLeg0 k H a) (hopfLeg1 k H b) := by
  simp [Commute, SemiconjBy, hopfLeg0, hopfLeg1, Algebra.TensorProduct.tmul_mul_tmul]

private lemma hopfLeg0_comm_2 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] (a b : H) :
    Commute (hopfLeg0 k H a) (hopfLeg2 k H b) := by
  simp [Commute, SemiconjBy, hopfLeg0, hopfLeg2, Algebra.TensorProduct.tmul_mul_tmul]

private lemma hopfLeg1_comm_2 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] (a b : H) :
    Commute (hopfLeg1 k H a) (hopfLeg2 k H b) := by
  simp [Commute, SemiconjBy, hopfLeg1, hopfLeg2, Algebra.TensorProduct.tmul_mul_tmul]

noncomputable def hopfLeg01 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg0 k H) (hopfLeg1 k H) (hopfLeg0_comm_1 k H)

noncomputable def hopfLeg10 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg1 k H) (hopfLeg0 k H)
    (fun a b => (hopfLeg0_comm_1 k H b a).symm)

noncomputable def hopfLeg02 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg0 k H) (hopfLeg2 k H) (hopfLeg0_comm_2 k H)

noncomputable def hopfLeg20 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg2 k H) (hopfLeg0 k H)
    (fun a b => (hopfLeg0_comm_2 k H b a).symm)

noncomputable def hopfLeg12 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg1 k H) (hopfLeg2 k H) (hopfLeg1_comm_2 k H)

noncomputable def hopfLeg21 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg2 k H) (hopfLeg1 k H)
    (fun a b => (hopfLeg1_comm_2 k H b a).symm)

noncomputable def hopfFlip (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] H ≃ₐ[k] H ⊗[k] H :=
  Algebra.TensorProduct.comm k H H

noncomputable def hopfComulOp (k H : Type) [CommSemiring k] [Ring H] [Bialgebra k H] :
    H →ₐ[k] H ⊗[k] H :=
  (hopfFlip k H).toAlgHom.comp (Bialgebra.comulAlgHom k H)

noncomputable def hopfComulR (k H : Type) [CommSemiring k] [Ring H] [Bialgebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)

noncomputable def hopfComulL (k H : Type) [CommSemiring k] [Ring H] [Bialgebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H))

noncomputable def leftEvalLin (k H : Type) [CommSemiring k] [Ring H] [Algebra k H]
    (φ : H →ₗ[k] k) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H

noncomputable def leftEvalAlg (k H : Type) [CommSemiring k] [Ring H] [Algebra k H]
    (f : H →ₐ[k] k) : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map f (AlgHom.id k H))

def claim_3 : Prop :=
  ∀ (k : Type) [Field k] (H : Type) [Ring H] [HopfAlgebra k H]
    (R : (H ⊗[k] H)ˣ),
    let R21 : (H ⊗[k] H)ˣ := Units.map (hopfFlip k H).toMonoidHom R
    let Kdkm : (H ⊗[k] H)ˣ := R * R21
    (∀ x : H, hopfComulOp k H x = R.inv * Bialgebra.comulAlgHom k H x * (R : H ⊗[k] H)) →
    hopfComulL k H (R : H ⊗[k] H) = hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) →
    hopfComulR k H (R : H ⊗[k] H) = hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) →
    Function.Bijective (fun φ : Module.Dual k H => leftEvalLin k H φ (Kdkm : H ⊗[k] H)) →
    ∀ (θ : H),
      (∀ x : H, θ * x = x * θ) →
      Coalgebra.comul (R := k) θ = Kdkm.inv * (θ ⊗ₜ[k] θ) →
      Coalgebra.counit (R := k) θ = 1 →
      HopfAlgebra.antipode k θ = θ →
      ∀ (f : H →ₐ[k] k),
        let Bf : Subalgebra k H :=
          ((leftEvalAlg k H f).comp (Bialgebra.comulAlgHom k H)).range
        (∀ b ∈ Bf, Coalgebra.comul (R := k) b ∈
          LinearMap.range (Bf.toSubmodule.subtype.rTensor H)) ∧
        ∃ θ_inv : H, θ * θ_inv = 1 ∧ θ_inv * θ = 1 ∧
          let K : H := θ_inv * leftEvalAlg k H f (Kdkm : H ⊗[k] H)
          IsUnit K ∧
          (∀ b ∈ Bf, K * b = b * K) ∧
          Coalgebra.comul (R := k) K =
            (K ⊗ₜ[k] (1 : H)) * (R : H ⊗[k] H) * ((1 : H) ⊗ₜ[k] K) * (R21 : H ⊗[k] H)

-- Helper leg-permutation algebra homomorphisms on H ⊗ (H ⊗ H)
private noncomputable def hopfPerm120 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg1 k H) (hopfLeg20 k H) (by
    intro a t
    induction t using TensorProduct.inductionOn with
    | tmul b c =>
      simp [hopfLeg20, Algebra.TensorProduct.lift_tmul]
      exact (hopfLeg1_comm_2 k H a b).mul_right (hopfLeg0_comm_1 k H c a).symm
    | add x y hx hy =>
      rw [map_add]
      exact hx.add_right hy)

private noncomputable def hopfPerm102 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.lift (hopfLeg1 k H) (hopfLeg02 k H) (by
    intro a t
    induction t using TensorProduct.inductionOn with
    | tmul b c =>
      simp [hopfLeg02, Algebra.TensorProduct.lift_tmul]
      exact (hopfLeg0_comm_1 k H b a).symm.mul_right (hopfLeg1_comm_2 k H a c)
    | add x y hx hy =>
      rw [map_add]
      exact hx.add_right hy)

private noncomputable def hopfFlip12 (k H : Type) [CommSemiring k] [Ring H] [Algebra k H] :
    H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k H) (hopfFlip k H).toAlgHom

private noncomputable def eval0Alg (k H : Type) [CommSemiring k] [Ring H] [Algebra k H]
    (f : H →ₐ[k] k) : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] H :=
  (Algebra.TensorProduct.lid k (H ⊗[k] H)).toAlgHom.comp
    (Algebra.TensorProduct.map f (AlgHom.id k (H ⊗[k] H)))

theorem prove_claim_3 : claim_3 := by
  intro k _ H _ _ R R21 Kdkm hRx hHexL hHexR _ θ hθ_cent hθ_comul hθ_counit hθ_S f Bf
  -- Step 1: Bf is a right coideal subalgebra
  have hcoideal : ∀ b ∈ Bf, Coalgebra.comul (R := k) b ∈
      LinearMap.range (Bf.toSubmodule.subtype.rTensor H) := by
    intro b hb
    rcases hb with ⟨h, rfl⟩
    let φ : H →ₐ[k] H := (leftEvalAlg k H f).comp (Bialgebra.comulAlgHom k H)
    let φ' : H →ₗ[k] Bf :=
      { toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
        map_add' := fun x y => by ext; exact map_add φ x y
        map_smul' := fun r x => by ext; exact map_smul φ r x }
    refine ⟨φ'.rTensor H (Coalgebra.comul (R := k) h), ?_⟩
    have hsub : (Bf.toSubmodule.subtype.rTensor H) (φ'.rTensor H (Coalgebra.comul (R := k) h)) =
        φ.toLinearMap.rTensor H (Coalgebra.comul (R := k) h) := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      rfl
    rw [hsub]
    have hl : (eval0Alg k H f).toLinearMap ∘ₗ (Coalgebra.comul (R := k) (A := H)).lTensor H =
        Coalgebra.comul (R := k) (A := H) ∘ₗ (leftEvalAlg k H f).toLinearMap := by
      ext x y
      simp [eval0Alg, leftEvalAlg, map_smul]
    have hr : (eval0Alg k H f).toLinearMap ∘ₗ (TensorProduct.assoc k H H H).toLinearMap =
        (leftEvalAlg k H f).toLinearMap.rTensor H := by
      ext x y z
      simp [eval0Alg, leftEvalAlg, TensorProduct.smul_tmul']
    have h1 := congr_arg (fun t => eval0Alg k H f t) (Coalgebra.coassoc_apply (R := k) h)
    have hl' : eval0Alg k H f ((Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul (R := k) h)) =
        Coalgebra.comul (R := k) (leftEvalAlg k H f (Coalgebra.comul (R := k) h)) :=
      congr_arg (fun g => g (Coalgebra.comul (R := k) h)) hl
    have hr' : eval0Alg k H f (TensorProduct.assoc k H H H
        ((Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul (R := k) h))) =
        (leftEvalAlg k H f).toLinearMap.rTensor H
          ((Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul (R := k) h)) :=
      congr_arg (fun g => g ((Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul (R := k) h))) hr
    have hcomp : φ.toLinearMap.rTensor H =
        (leftEvalAlg k H f).toLinearMap.rTensor H ∘ₗ (Coalgebra.comul (R := k) (A := H)).rTensor H := by
      rw [← LinearMap.rTensor_comp]
      rfl
    change φ.toLinearMap.rTensor H (Coalgebra.comul (R := k) h) = Coalgebra.comul (R := k) (φ h)
    rw [hcomp, LinearMap.comp_apply, ← hr', h1, hl']
    rfl
  -- Step 2: θ is invertible via antipode
  let Φ : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H
  have hΦ_θ : ∀ t : H ⊗[k] H, Φ (t * (θ ⊗ₜ[k] θ)) = θ * (θ * Φ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, Φ, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, HopfAlgebra.antipode_mul_antidistrib, hθ_S]
      calc (x * θ) * (θ * HopfAlgebra.antipode k y)
          = x * (θ * θ) * HopfAlgebra.antipode k y := by simp only [mul_assoc]
        _ = (θ * θ) * x * HopfAlgebra.antipode k y := by
            rw [← mul_assoc x θ θ, ← hθ_cent x, mul_assoc θ x θ, ← hθ_cent x, ← mul_assoc]
        _ = θ * (θ * (x * HopfAlgebra.antipode k y)) := by simp only [mul_assoc]
    | add x y hx hy =>
      rw [add_mul, map_add, map_add, hx, hy, mul_add, mul_add]
  have hθ_eq : θ * (θ * Φ Kdkm.inv) = 1 := by
    have h1 := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) θ
    rw [hθ_counit, map_one] at h1
    change Φ (Coalgebra.comul (R := k) θ) = 1 at h1
    rw [hθ_comul, hΦ_θ] at h1
    exact h1
  let θ_inv : H := θ * Φ Kdkm.inv
  have hθ_mul : θ * θ_inv = 1 := hθ_eq
  have hθ_inv_mul : θ_inv * θ = 1 := by rw [← hθ_cent, hθ_mul]
  have hθ_inv_cent : ∀ x : H, θ_inv * x = x * θ_inv := by
    intro x
    calc θ_inv * x = θ_inv * x * (θ * θ_inv) := by rw [hθ_mul, mul_one]
      _ = θ_inv * (x * θ) * θ_inv := by simp only [mul_assoc]
      _ = θ_inv * (θ * x) * θ_inv := by rw [hθ_cent]
      _ = (θ_inv * θ) * x * θ_inv := by simp only [mul_assoc]
      _ = x * θ_inv := by rw [hθ_inv_mul, one_mul]
  refine ⟨hcoideal, θ_inv, hθ_mul, hθ_inv_mul, ?_⟩
  let K : H := θ_inv * leftEvalAlg k H f (Kdkm : H ⊗[k] H)
  -- Step 3: K is invertible
  have hK_unit : IsUnit K := by
    have h1 : IsUnit θ_inv := ⟨⟨θ_inv, θ, hθ_inv_mul, hθ_mul⟩, rfl⟩
    have h2 : IsUnit (leftEvalAlg k H f (Kdkm : H ⊗[k] H)) := Kdkm.isUnit.map (leftEvalAlg k H f)
    exact h1.mul h2
  -- Step 4: K commutes with Bf
  have hK_comm : ∀ b ∈ Bf, K * b = b * K := by
    intro b hb
    rcases hb with ⟨h, rfl⟩
    have hR_comm : (R : H ⊗[k] H) * hopfComulOp k H h = Bialgebra.comulAlgHom k H h * (R : H ⊗[k] H) := by
      rw [hRx, ← mul_assoc, ← mul_assoc, R.val_inv, one_mul]
    have hR21_comm : (R21 : H ⊗[k] H) * Bialgebra.comulAlgHom k H h =
        hopfComulOp k H h * (R21 : H ⊗[k] H) := by
      have hflip := congr_arg (hopfFlip k H) hR_comm
      simp only [map_mul] at hflip
      have hff : ∀ t : H ⊗[k] H, hopfFlip k H (hopfFlip k H t) = t := by
        intro t; induction t using TensorProduct.inductionOn with
        | tmul a b => simp [hopfFlip]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      have hff' : hopfFlip k H (hopfComulOp k H h) = Bialgebra.comulAlgHom k H h :=
        hff (Bialgebra.comulAlgHom k H h)
      rw [hff'] at hflip
      exact hflip
    have hKdkm_comm : (Kdkm : H ⊗[k] H) * Bialgebra.comulAlgHom k H h =
        Bialgebra.comulAlgHom k H h * (Kdkm : H ⊗[k] H) := by
      change ((R : H ⊗[k] H) * (R21 : H ⊗[k] H)) * Bialgebra.comulAlgHom k H h =
        Bialgebra.comulAlgHom k H h * ((R : H ⊗[k] H) * (R21 : H ⊗[k] H))
      rw [mul_assoc, hR21_comm, ← mul_assoc, hR_comm, mul_assoc]
    have hf_comm := congr_arg (leftEvalAlg k H f) hKdkm_comm
    simp only [map_mul] at hf_comm
    change θ_inv * leftEvalAlg k H f (Kdkm : H ⊗[k] H) *
        leftEvalAlg k H f (Bialgebra.comulAlgHom k H h) =
      leftEvalAlg k H f (Bialgebra.comulAlgHom k H h) *
        (θ_inv * leftEvalAlg k H f (Kdkm : H ⊗[k] H))
    rw [mul_assoc, hf_comm, ← mul_assoc, hθ_inv_cent, mul_assoc]
  -- Step 5: coproduct of K via QYBE and ribbon relation
  have hK_comul : Coalgebra.comul (R := k) K =
      (K ⊗ₜ[k] (1 : H)) * (R : H ⊗[k] H) * ((1 : H) ⊗ₜ[k] K) * (R21 : H ⊗[k] H) := by
    -- 5a: QYBE in H^(⊗3): R_{12} R_{02} R_{01} = R_{01} R_{02} R_{12}
    have hflip_comulR : ∀ t : H ⊗[k] H,
        hopfFlip12 k H (hopfComulR k H t) =
          hopfLeg12 k H R.inv * hopfComulR k H t * hopfLeg12 k H (R : H ⊗[k] H) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        have h12 : ∀ u : H ⊗[k] H, hopfLeg12 k H u = (1 : H) ⊗ₜ[k] u := by
          intro u
          induction u using TensorProduct.inductionOn with
          | tmul x y =>
            simp [hopfLeg12, hopfLeg1, hopfLeg2, Algebra.TensorProduct.tmul_mul_tmul]
          | add x y hx hy =>
            rw [map_add, hx, hy, TensorProduct.tmul_add]
        rw [h12, h12]
        simp only [hopfFlip12, hopfComulR, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        congr 1
        exact hRx b
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, mul_add, add_mul]
    have hflip_leg01 : ∀ t : H ⊗[k] H, hopfFlip12 k H (hopfLeg01 k H t) = hopfLeg02 k H t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfFlip12, hopfFlip, hopfLeg01, hopfLeg02, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hflip_leg02 : ∀ t : H ⊗[k] H, hopfFlip12 k H (hopfLeg02 k H t) = hopfLeg01 k H t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfFlip12, hopfFlip, hopfLeg01, hopfLeg02, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hQYBE :
        hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg01 k H (R : H ⊗[k] H) =
        hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) := by
      have h1 := hflip_comulR (R : H ⊗[k] H)
      rw [hHexR, map_mul, hflip_leg01, hflip_leg02] at h1
      have h2 := congr_arg (fun z => hopfLeg12 k H (R : H ⊗[k] H) * z) h1
      have hunit : hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg12 k H R.inv = 1 := by
        rw [← map_mul, R.val_inv, map_one]
      calc hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg01 k H (R : H ⊗[k] H)
          = hopfLeg12 k H (R : H ⊗[k] H) * (hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg01 k H (R : H ⊗[k] H)) :=
            mul_assoc _ _ _
        _ = hopfLeg12 k H (R : H ⊗[k] H) *
              (hopfLeg12 k H R.inv * (hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H)) *
              hopfLeg12 k H (R : H ⊗[k] H)) := h2
        _ = (hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg12 k H R.inv) *
              (hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H)) *
              hopfLeg12 k H (R : H ⊗[k] H) := by simp only [mul_assoc]
        _ = hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) := by
            rw [hunit, one_mul]
    -- 5b: Permutations of QYBE
    have hP120_01 : ∀ t, hopfPerm120 k H (hopfLeg01 k H t) = hopfLeg12 k H t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfPerm120, hopfLeg01, hopfLeg12, hopfLeg20, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hP120_02 : ∀ t, hopfPerm120 k H (hopfLeg02 k H t) = hopfLeg10 k H t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfPerm120, hopfLeg02, hopfLeg10, hopfLeg20, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hP120_12 : ∀ t, hopfPerm120 k H (hopfLeg12 k H t) = hopfLeg20 k H t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfPerm120, hopfLeg12, hopfLeg20, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hP102_01 : ∀ t, hopfPerm102 k H (hopfLeg01 k H t) = hopfLeg10 k H t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfPerm102, hopfLeg01, hopfLeg10, hopfLeg02, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hP102_02 : ∀ t, hopfPerm102 k H (hopfLeg02 k H t) = hopfLeg12 k H t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfPerm102, hopfLeg02, hopfLeg12, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hP102_12 : ∀ t, hopfPerm102 k H (hopfLeg12 k H t) = hopfLeg02 k H t := by
      intro t; induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [hopfPerm102, hopfLeg12, hopfLeg02, hopfLeg0, hopfLeg1, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hQYBE1 :
        hopfLeg20 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) =
        hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) * hopfLeg20 k H (R : H ⊗[k] H) := by
      have h := congr_arg (hopfPerm120 k H) hQYBE
      simpa only [map_mul, hP120_01, hP120_02, hP120_12] using h
    have hQYBE2 :
        hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) =
        hopfLeg10 k H (R : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) := by
      have h := congr_arg (hopfPerm102 k H) hQYBE
      simpa only [map_mul, hP102_01, hP102_02, hP102_12] using h
    -- 5c: (id ⊗ Δ)(R21) = R_{20} R_{10} via hopfPerm120 ∘ comulL = comulR ∘ flip
    have hComulR_R21 :
        hopfComulR k H (R21 : H ⊗[k] H) =
          hopfLeg20 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) := by
      have hcomp : ∀ t : H ⊗[k] H, hopfComulR k H (hopfFlip k H t) = hopfPerm120 k H (hopfComulL k H t) := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          have hinner : ∀ u : H ⊗[k] H,
              hopfPerm120 k H (Algebra.TensorProduct.assoc k k k H H H (u ⊗ₜ[k] b)) = b ⊗ₜ[k] u := by
            intro u
            induction u using TensorProduct.inductionOn with
            | tmul x y =>
              simp [hopfPerm120, hopfLeg20, hopfLeg1, hopfLeg2, hopfLeg0]
            | add x y hx hy =>
              rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, TensorProduct.tmul_add]
          simpa [hopfComulR, hopfComulL, hopfFlip] using (hinner (Bialgebra.comulAlgHom k H a)).symm
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      change hopfComulR k H (hopfFlip k H (R : H ⊗[k] H)) = _
      rw [hcomp, hHexL, map_mul, hP120_12, hP120_02]
    -- 5d: (id ⊗ Δ)(Kdkm) = Kdkm_{01} R_{12} Kdkm_{02} R_{21} (R_{12} R_{21})^{-1}
    have hleg12_R21 : hopfLeg12 k H (R21 : H ⊗[k] H) = hopfLeg21 k H (R : H ⊗[k] H) := by
      have h : ∀ t, hopfLeg12 k H (hopfFlip k H t) = hopfLeg21 k H t := by
        intro t; induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp [hopfLeg12, hopfLeg21, hopfFlip, hopfLeg1, hopfLeg2,
            Algebra.TensorProduct.tmul_mul_tmul]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      exact h (R : H ⊗[k] H)
    have hleg01_R21 : hopfLeg01 k H (R21 : H ⊗[k] H) = hopfLeg10 k H (R : H ⊗[k] H) := by
      have h : ∀ t, hopfLeg01 k H (hopfFlip k H t) = hopfLeg10 k H t := by
        intro t; induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp [hopfLeg01, hopfLeg10, hopfFlip, hopfLeg0, hopfLeg1,
            Algebra.TensorProduct.tmul_mul_tmul]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      exact h (R : H ⊗[k] H)
    have hleg02_R21 : hopfLeg02 k H (R21 : H ⊗[k] H) = hopfLeg20 k H (R : H ⊗[k] H) := by
      have h : ∀ t, hopfLeg02 k H (hopfFlip k H t) = hopfLeg20 k H t := by
        intro t; induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp [hopfLeg02, hopfLeg20, hopfFlip, hopfLeg0, hopfLeg2,
            Algebra.TensorProduct.tmul_mul_tmul]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      exact h (R : H ⊗[k] H)
    have hComulR_Kdkm :
        hopfComulR k H (Kdkm : H ⊗[k] H) =
          hopfLeg01 k H (Kdkm : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) *
          hopfLeg02 k H (Kdkm : H ⊗[k] H) * hopfLeg21 k H (R : H ⊗[k] H) *
          hopfLeg12 k H Kdkm.inv := by
      have hR12_inv : hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg12 k H R.inv = 1 := by
        rw [← map_mul, R.val_inv, map_one]
      have hR21_inv : hopfLeg12 k H (R21 : H ⊗[k] H) * hopfLeg12 k H R21.inv = 1 := by
        rw [← map_mul, R21.val_inv, map_one]
      have hKdkm_inv : hopfLeg12 k H Kdkm.inv =
          hopfLeg12 k H R21.inv * hopfLeg12 k H R.inv := by
        rw [← map_mul]; rfl
      have hbase : hopfComulR k H (Kdkm : H ⊗[k] H) =
          hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) *
          hopfLeg20 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) := by
        change hopfComulR k H ((R : H ⊗[k] H) * (R21 : H ⊗[k] H)) = _
        rw [map_mul, hHexR, hComulR_R21]
        simp only [mul_assoc]
      calc hopfComulR k H (Kdkm : H ⊗[k] H)
          = hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) *
              (hopfLeg20 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) *
              hopfLeg12 k H (R : H ⊗[k] H)) * hopfLeg12 k H R.inv := by
            rw [hbase]; simp only [mul_assoc, hR12_inv, mul_one]
        _ = hopfLeg01 k H (R : H ⊗[k] H) *
              (hopfLeg02 k H (R : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) *
              hopfLeg10 k H (R : H ⊗[k] H)) * hopfLeg20 k H (R : H ⊗[k] H) *
              hopfLeg12 k H R.inv := by
            rw [hQYBE1]; simp only [mul_assoc]
        _ = hopfLeg01 k H (R : H ⊗[k] H) * hopfLeg10 k H (R : H ⊗[k] H) *
              hopfLeg12 k H (R : H ⊗[k] H) * hopfLeg02 k H (R : H ⊗[k] H) *
              hopfLeg20 k H (R : H ⊗[k] H) *
              (hopfLeg12 k H (R21 : H ⊗[k] H) * hopfLeg12 k H R21.inv) *
              hopfLeg12 k H R.inv := by
            rw [hQYBE2, hR21_inv, mul_one]; simp only [mul_assoc]
        _ = hopfLeg01 k H (Kdkm : H ⊗[k] H) * hopfLeg12 k H (R : H ⊗[k] H) *
              hopfLeg02 k H (Kdkm : H ⊗[k] H) * hopfLeg21 k H (R : H ⊗[k] H) *
              hopfLeg12 k H Kdkm.inv := by
            rw [hKdkm_inv, hleg12_R21]
            change _ = hopfLeg01 k H ((R : H ⊗[k] H) * (R21 : H ⊗[k] H)) *
              hopfLeg12 k H (R : H ⊗[k] H) *
              hopfLeg02 k H ((R : H ⊗[k] H) * (R21 : H ⊗[k] H)) *
              hopfLeg21 k H (R : H ⊗[k] H) * _
            rw [map_mul, map_mul, hleg01_R21, hleg02_R21]
            simp only [mul_assoc]
    -- 5e: Δ(θ_inv) = Kdkm * (θ_inv ⊗ₜ θ_inv)
    have hθ_inv_comul : Coalgebra.comul (R := k) θ_inv =
        (Kdkm : H ⊗[k] H) * (θ_inv ⊗ₜ[k] θ_inv) := by
      have h2 : Coalgebra.comul (R := k) θ * ((Kdkm : H ⊗[k] H) * (θ_inv ⊗ₜ[k] θ_inv)) = 1 := by
        rw [hθ_comul]
        have hθ_tt_comm : (θ ⊗ₜ[k] θ) * (Kdkm : H ⊗[k] H) = (Kdkm : H ⊗[k] H) * (θ ⊗ₜ[k] θ) := by
          induction (Kdkm : H ⊗[k] H) using TensorProduct.inductionOn with
          | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, hθ_cent]
          | add x y hx hy => rw [mul_add, add_mul, hx, hy]
        rw [mul_assoc, ← mul_assoc (θ ⊗ₜ[k] θ), hθ_tt_comm, ← mul_assoc, ← mul_assoc Kdkm.inv,
          Kdkm.inv_val, one_mul, Algebra.TensorProduct.tmul_mul_tmul, hθ_mul,
          Algebra.TensorProduct.one_def]
      have h3 : Coalgebra.comul (R := k) θ_inv * Coalgebra.comul (R := k) θ = 1 := by
        rw [← Bialgebra.comul_mul, hθ_inv_mul, Bialgebra.comul_one]
      calc Coalgebra.comul (R := k) θ_inv
          = Coalgebra.comul (R := k) θ_inv *
              (Coalgebra.comul (R := k) θ * ((Kdkm : H ⊗[k] H) * (θ_inv ⊗ₜ[k] θ_inv))) := by
            rw [h2, mul_one]
        _ = (Coalgebra.comul (R := k) θ_inv * Coalgebra.comul (R := k) θ) *
              ((Kdkm : H ⊗[k] H) * (θ_inv ⊗ₜ[k] θ_inv)) := by simp only [mul_assoc]
        _ = (Kdkm : H ⊗[k] H) * (θ_inv ⊗ₜ[k] θ_inv) := by rw [h3, one_mul]
    -- 5f: Apply eval0Alg to (id ⊗ Δ)(Kdkm) and combine with Δ(θ_inv)
    have heval_comul : ∀ t : H ⊗[k] H,
        Coalgebra.comul (R := k) (leftEvalAlg k H f t) = eval0Alg k H f (hopfComulR k H t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [leftEvalAlg, eval0Alg, hopfComulR, map_smul]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    have heval_01 : ∀ t : H ⊗[k] H,
        eval0Alg k H f (hopfLeg01 k H t) = leftEvalAlg k H f t ⊗ₜ[k] (1 : H) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [eval0Alg, leftEvalAlg, hopfLeg01, hopfLeg0, hopfLeg1,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, TensorProduct.add_tmul]
    have heval_02 : ∀ t : H ⊗[k] H,
        eval0Alg k H f (hopfLeg02 k H t) = (1 : H) ⊗ₜ[k] leftEvalAlg k H f t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [eval0Alg, leftEvalAlg, hopfLeg02, hopfLeg0, hopfLeg2,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, TensorProduct.tmul_add]
    have heval_12 : ∀ t : H ⊗[k] H, eval0Alg k H f (hopfLeg12 k H t) = t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [eval0Alg, hopfLeg12, hopfLeg1, hopfLeg2]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have heval_21 : ∀ t : H ⊗[k] H, eval0Alg k H f (hopfLeg21 k H t) = hopfFlip k H t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp [eval0Alg, hopfLeg21, hopfFlip, hopfLeg1, hopfLeg2]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    let Kf : H := leftEvalAlg k H f (Kdkm : H ⊗[k] H)
    have hKf_comul : Coalgebra.comul (R := k) Kf =
        (Kf ⊗ₜ[k] (1 : H)) * (R : H ⊗[k] H) * ((1 : H) ⊗ₜ[k] Kf) * (R21 : H ⊗[k] H) *
        Kdkm.inv := by
      dsimp only [Kf]
      rw [heval_comul, hComulR_Kdkm]
      simp only [map_mul, heval_01, heval_02, heval_12, heval_21]
      rfl
    have hθ_inv_1_comm : ∀ u : H ⊗[k] H, (θ_inv ⊗ₜ[k] (1 : H)) * u = u * (θ_inv ⊗ₜ[k] (1 : H)) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hθ_inv_cent]
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    have h1_θ_inv_comm : ∀ u : H ⊗[k] H, ((1 : H) ⊗ₜ[k] θ_inv) * u = u * ((1 : H) ⊗ₜ[k] θ_inv) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hθ_inv_cent]
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    have hK_eq : K = Kf * θ_inv := hθ_inv_cent Kf
    rw [hK_eq, Bialgebra.comul_mul, hKf_comul, hθ_inv_comul]
    have hcancel : Kdkm.inv * (Kdkm : H ⊗[k] H) = 1 := Kdkm.inv_val
    have hsplit : (θ_inv ⊗ₜ[k] θ_inv) = (θ_inv ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] θ_inv) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    calc (Kf ⊗ₜ[k] (1 : H)) * (R : H ⊗[k] H) * ((1 : H) ⊗ₜ[k] Kf) * (R21 : H ⊗[k] H) *
            Kdkm.inv * ((Kdkm : H ⊗[k] H) * (θ_inv ⊗ₜ[k] θ_inv))
        = (Kf ⊗ₜ[k] (1 : H)) * (R : H ⊗[k] H) * ((1 : H) ⊗ₜ[k] Kf) * (R21 : H ⊗[k] H) *
            ((θ_inv ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] θ_inv)) := by
          rw [← mul_assoc _ (Kdkm : H ⊗[k] H), mul_assoc _ Kdkm.inv, hcancel, mul_one,
            hsplit]
      _ = ((Kf ⊗ₜ[k] (1 : H)) * (θ_inv ⊗ₜ[k] (1 : H))) * (R : H ⊗[k] H) *
            (((1 : H) ⊗ₜ[k] Kf) * ((1 : H) ⊗ₜ[k] θ_inv)) * (R21 : H ⊗[k] H) := by
          simp only [mul_assoc]
          rw [← mul_assoc (R21 : H ⊗[k] H) (θ_inv ⊗ₜ[k] 1), ← hθ_inv_1_comm (R21 : H ⊗[k] H)]
          simp only [mul_assoc]
          rw [← mul_assoc ((1 : H) ⊗ₜ[k] Kf) (θ_inv ⊗ₜ[k] 1), ← hθ_inv_1_comm ((1 : H) ⊗ₜ[k] Kf)]
          simp only [mul_assoc]
          rw [← mul_assoc (R : H ⊗[k] H) (θ_inv ⊗ₜ[k] 1), ← hθ_inv_1_comm (R : H ⊗[k] H)]
          simp only [mul_assoc]
          rw [← h1_θ_inv_comm (R21 : H ⊗[k] H)]
      _ = ((Kf * θ_inv) ⊗ₜ[k] (1 : H)) * (R : H ⊗[k] H) *
            ((1 : H) ⊗ₜ[k] (Kf * θ_inv)) * (R21 : H ⊗[k] H) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
  exact ⟨hK_unit, hK_comm, hK_comul⟩

end Audit.A3049
