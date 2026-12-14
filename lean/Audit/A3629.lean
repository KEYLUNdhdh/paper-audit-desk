import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629

/-! ### Core Definitions for Kron Reduction of Loopy Laplacian Matrices -/

def adjOf {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) : Matrix m m ℝ :=
  fun i j => if i = j then ∑ k, Q i k else -Q i j

def looplessOf {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) : Matrix m m ℝ :=
  Q - Matrix.diagonal (fun i => ∑ k, Q i k)

def graphOf {m : Type*} (Q : Matrix m m ℝ) : SimpleGraph m where
  Adj i j := i ≠ j ∧ Q i j < 0 ∧ Q j i < 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def IsLoopyLaplacian {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i j, i ≠ j → Q i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, Q i j)

def IsLooplessLaplacian {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ (∀ i, ∑ j, Q i j = 0)

def IsStrictlyLoopyLaplacian {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ (∃ i, 0 < ∑ j, Q i j)

def IsIrreducibleLaplacian {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ (graphOf Q).Connected

def subMat {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (s t : Finset (Fin n)) : Matrix {i : Fin n // i ∈ s} {j : Fin n // j ∈ t} R :=
  M.submatrix Subtype.val Subtype.val

noncomputable def schurComp {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (α : Finset (Fin n)) : Matrix {i : Fin n // i ∈ α} {j : Fin n // j ∈ α} K :=
  subMat M α α - subMat M α αᶜ * (subMat M αᶜ αᶜ)⁻¹ * subMat M αᶜ α

noncomputable def acMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (α : Finset (Fin n)) : Matrix {i : Fin n // i ∈ α} {j : Fin n // j ∈ αᶜ} ℝ :=
  -(subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹)

def boundaryEmbed {k n : ℕ} (h : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt h⟩

def interiorEmbed {k n : ℕ} (h : k ≤ n) (j : Fin (n - k)) : Fin n :=
  ⟨k + j.val, by omega⟩

def blockAA {R : Type*} {k n : ℕ} (h : k ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  M.submatrix (boundaryEmbed h) (boundaryEmbed h)

def blockAB {R : Type*} {k n : ℕ} (h : k ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin (n - k)) R :=
  M.submatrix (boundaryEmbed h) (interiorEmbed h)

def blockBA {R : Type*} {k n : ℕ} (h : k ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n - k)) (Fin k) R :=
  M.submatrix (interiorEmbed h) (boundaryEmbed h)

def blockBB {R : Type*} {k n : ℕ} (h : k ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  M.submatrix (interiorEmbed h) (interiorEmbed h)

noncomputable def kronRed {k n : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  blockAA h Q - blockAB h Q * (blockBB h Q)⁻¹ * blockBA h Q

noncomputable def kronAc {k n : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  -(blockAB h Q * (blockBB h Q)⁻¹)

def augmentedLaplacian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    Fin.lastCases
      (Fin.lastCases (∑ k : Fin n, adjOf Q k k) (fun j' => -adjOf Q j' j') j)
      (fun i' => Fin.lastCases (-adjOf Q i' i') (fun j' => Q i' j') j)
      i

/-! ### Quadratic Form, Positive (Semi)Definiteness, and SPD Z-Matrix Inverse Positivity -/

theorem quadForm_symm {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hSym : Q.IsSymm) (x : m → ℝ) :
    dotProduct x (Q.mulVec x) =
      (1 / 2 : ℝ) * (∑ i : m, ∑ j : m, (-Q i j) * (x i - x j) ^ 2) +
        ∑ i : m, (∑ j : m, Q i j) * (x i) ^ 2 := by
  have hsym : ∀ i j, Q j i = Q i j := fun i j => congrFun (congrFun hSym i) j
  have h1 : ∑ i : m, ∑ j : m, (-Q i j) * (x i - x j) ^ 2 =
      2 * (∑ i : m, (∑ j : m, (-Q i j)) * (x i) ^ 2) +
      2 * (∑ i : m, ∑ j : m, Q i j * x i * x j) := by
    have hexp : ∀ i j : m, (-Q i j) * (x i - x j) ^ 2 =
        (-Q i j) * (x i) ^ 2 + (-Q i j) * (x j) ^ 2 + 2 * (Q i j * x i * x j) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hswap : (∑ i : m, ∑ j : m, (-Q i j) * (x j) ^ 2) =
        ∑ i : m, ∑ j : m, (-Q i j) * (x i) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym]
    rw [hswap]
    have hfactor : ∀ i : m, ∑ j : m, (-Q i j) * (x i) ^ 2 = (∑ j : m, (-Q i j)) * (x i) ^ 2 :=
      fun i => (Finset.sum_mul _ _ _).symm
    simp_rw [hfactor, ← Finset.mul_sum]
    ring
  rw [h1]
  have hneg : ∑ i : m, (∑ j : m, (-Q i j)) * (x i) ^ 2 =
      -(∑ i : m, (∑ j : m, Q i j) * (x i) ^ 2) := by
    simp_rw [Finset.sum_neg_distrib, neg_mul, Finset.sum_neg_distrib]
  rw [hneg]
  have hdot : dotProduct x (Q.mulVec x) = ∑ i : m, ∑ j : m, Q i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdot]
  ring

theorem quadForm_loopy_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hQ : IsLoopyLaplacian Q) (x : m → ℝ) :
    0 ≤ dotProduct x (Q.mulVec x) := by
  rw [quadForm_symm Q hQ.1 x]
  apply add_nonneg
  · apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (neg_nonneg.mpr (hQ.2.1 i j hij)) (sq_nonneg _)
  · apply Finset.sum_nonneg; intro i _
    exact mul_nonneg (hQ.2.2 i) (sq_nonneg _)

theorem isSymm_to_isHermitian {m : Type*} {A : Matrix m m ℝ} (h : A.IsSymm) : A.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j

theorem loopyLaplacian_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hQ : IsLoopyLaplacian Q) : Q.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_to_isHermitian hQ.1, fun x => ?_⟩
  simpa using quadForm_loopy_nonneg Q hQ x

theorem quadForm_loopy_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hQ : IsLoopyLaplacian Q) (x : m → ℝ)
    (h0 : dotProduct x (Q.mulVec x) = 0) :
    (∀ i j, (graphOf Q).Adj i j → x i = x j) ∧
      (∀ i, (∑ j, Q i j) * (x i) ^ 2 = 0) := by
  rw [quadForm_symm Q hQ.1 x] at h0
  have ht1 : 0 ≤ (1 / 2 : ℝ) * (∑ i : m, ∑ j : m, (-Q i j) * (x i - x j) ^ 2) := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (neg_nonneg.mpr (hQ.2.1 i j hij)) (sq_nonneg _)
  have ht2 : 0 ≤ ∑ i : m, (∑ j : m, Q i j) * (x i) ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    exact mul_nonneg (hQ.2.2 i) (sq_nonneg _)
  have hs1 : ∑ i : m, ∑ j : m, (-Q i j) * (x i - x j) ^ 2 = 0 := by linarith
  have hs2 : ∑ i : m, (∑ j : m, Q i j) * (x i) ^ 2 = 0 := by linarith
  have hterm2 : ∀ i : m, (∑ j : m, Q i j) * (x i) ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hQ.2.2 k) (sq_nonneg _))).mp
      hs2 i (Finset.mem_univ i)
  have hterm1 : ∀ i j : m, (-Q i j) * (x i - x j) ^ 2 = 0 := by
    have hrow : ∀ i : m, ∑ j : m, (-Q i j) * (x i - x j) ^ 2 = 0 := by
      intro i
      refine (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ?_)).mp hs1 i (Finset.mem_univ i)
      apply Finset.sum_nonneg; intro l _
      by_cases hkl : k = l
      · subst hkl; simp
      · exact mul_nonneg (neg_nonneg.mpr (hQ.2.1 k l hkl)) (sq_nonneg _)
    intro i j
    refine (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => ?_)).mp (hrow i) j (Finset.mem_univ j)
    by_cases hil : i = l
    · subst hil; simp
    · exact mul_nonneg (neg_nonneg.mpr (hQ.2.1 i l hil)) (sq_nonneg _)
  refine ⟨?_, hterm2⟩
  intro i j hadj
  have hprod := hterm1 i j
  have hpos : 0 < -Q i j := neg_pos.mpr hadj.2.1
  have hsq : (x i - x j) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hprod with hq | hsq
    · linarith
    · exact hsq
  linarith [sq_eq_zero_iff.mp hsq]

theorem eq_of_walk_eq_adj {m : Type*} {G : SimpleGraph m} {x : m → ℝ}
    (hadj : ∀ u v, G.Adj u v → x u = x v) {u v : m} (w : G.Walk u v) : x u = x v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

theorem quadForm_irreducible_const {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hQ : IsIrreducibleLaplacian Q) (x : m → ℝ)
    (h0 : dotProduct x (Q.mulVec x) = 0) :
    ∀ i j : m, x i = x j := by
  have ⟨hadj, _⟩ := quadForm_loopy_eq_zero Q hQ.1 x h0
  intro i j
  exact (hQ.2 i j).elim (fun w => eq_of_walk_eq_adj hadj w)

theorem strictlyLoopy_posDef {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hIrr : IsIrreducibleLaplacian Q) (hSL : IsStrictlyLoopyLaplacian Q) :
    Q.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_to_isHermitian hIrr.1.1, ?_⟩
  intro x hx
  have hnn : 0 ≤ dotProduct x (Q.mulVec x) := quadForm_loopy_nonneg Q hIrr.1 x
  refine lt_of_le_of_ne (by simpa using hnn) ?_
  intro heq
  have h0 : dotProduct x (Q.mulVec x) = 0 := by simpa using heq.symm
  have hconst := quadForm_irreducible_const Q hIrr x h0
  have ⟨_, hdiag⟩ := quadForm_loopy_eq_zero Q hIrr.1 x h0
  obtain ⟨i0, hi0⟩ := hSL.2
  have hxi0 : x i0 = 0 := by
    rcases mul_eq_zero.mp (hdiag i0) with h | h
    · linarith
    · exact sq_eq_zero_iff.mp h
  apply hx
  funext j
  exact (hconst j i0).trans hxi0

theorem subMat_compl_posDef {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty) :
    (subMat Q αᶜ αᶜ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hSym : (subMat Q αᶜ αᶜ).IsSymm := by
    ext i j
    exact congrFun (congrFun hIrr.1.1 i.val) j.val
  refine ⟨isSymm_to_isHermitian hSym, ?_⟩
  intro y hy
  let x : Fin n → ℝ := fun i => if hi : i ∈ αᶜ then y ⟨i, hi⟩ else 0
  have hx_mem : ∀ i : {i : Fin n // i ∈ αᶜ}, x i.val = y i := fun i => by
    change (if hi : i.val ∈ αᶜ then y ⟨i.val, hi⟩ else 0) = y i
    split_ifs with h
    · rfl
    · exact absurd i.property h
  have hx_nmem : ∀ i : Fin n, i ∉ αᶜ → x i = 0 := fun i hi => by
    change (if h : i ∈ αᶜ then y ⟨i, h⟩ else 0) = 0
    split_ifs; rfl
  have hquad : dotProduct y ((subMat Q αᶜ αᶜ).mulVec y) = dotProduct x (Q.mulVec x) := by
    simp only [dotProduct, Matrix.mulVec, subMat, Matrix.submatrix_apply]
    have hsum1 : ∀ i : {i : Fin n // i ∈ αᶜ},
        ∑ j : {j : Fin n // j ∈ αᶜ}, Q i.val j.val * y j =
        ∑ j : Fin n, Q i.val j * x j := by
      intro i
      trans (∑ j : {j : Fin n // j ∈ αᶜ}, Q i.val j.val * x j.val)
      · exact Finset.sum_congr rfl fun j _ => by rw [hx_mem j]
      · rw [Finset.sum_coe_sort (s := αᶜ) (f := fun j => Q i.val j * x j)]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ αᶜ)]
        intro j _ hj; rw [hx_nmem j hj, mul_zero]
    simp_rw [hsum1]
    trans (∑ i : {i : Fin n // i ∈ αᶜ}, x i.val * ∑ j : Fin n, Q i.val j * x j)
    · exact Finset.sum_congr rfl fun i _ => by rw [hx_mem i]
    · rw [Finset.sum_coe_sort (s := αᶜ) (f := fun i => x i * ∑ j : Fin n, Q i j * x j)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ αᶜ)]
      intro i _ hi; rw [hx_nmem i hi, zero_mul]
  have hnn : 0 ≤ dotProduct y ((subMat Q αᶜ αᶜ).mulVec y) := by
    rw [hquad]; exact quadForm_loopy_nonneg Q hIrr.1 x
  refine lt_of_le_of_ne (by simpa using hnn) ?_
  intro heq
  have h0 : dotProduct x (Q.mulVec x) = 0 := by rw [← hquad]; simpa using heq.symm
  have hconst := quadForm_irreducible_const Q hIrr x h0
  obtain ⟨a, ha⟩ := hα
  have hxa : x a = 0 := hx_nmem a (by simp [ha])
  apply hy
  funext i
  exact (hx_mem i).symm.trans ((hconst i.val a).trans hxa)
theorem spd_zmatrix_sol_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (hPD : M.PosDef) (hZ : ∀ i j, i ≠ j → M i j ≤ 0)
    (x b : m → ℝ) (hMx : M.mulVec x = b) (hb : ∀ i, 0 ≤ b i) :
    ∀ i, 0 ≤ x i := by
  let xp : m → ℝ := fun i => max (x i) 0
  let xm : m → ℝ := fun i => max (-x i) 0
  have hx_eq : x = xp - xm := by
    funext i; dsimp [xp, xm]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hxm_nn : ∀ i, 0 ≤ xm i := fun i => le_max_right _ _
  have hxp_nn : ∀ i, 0 ≤ xp i := fun i => le_max_right _ _
  have hdisj : ∀ i, xm i * xp i = 0 := by
    intro i; dsimp [xp, xm]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_right (by linarith), zero_mul]
    · rw [max_eq_right h, mul_zero]
  have h1 : 0 ≤ dotProduct xm (M.mulVec x) := by
    rw [hMx]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hxm_nn i) (hb i)
  have h2 : dotProduct xm (M.mulVec xp) ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_nonpos; intro i _
    apply Finset.sum_nonpos; intro j _
    by_cases hij : i = j
    · subst hij
      have : xm i * (M i i * xp i) = M i i * (xm i * xp i) := by ring
      rw [this, hdisj i, mul_zero]
    · have : xm i * (M i j * xp j) = (xm i * xp j) * M i j := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hxm_nn i) (hxp_nn j)) (hZ i j hij)
  have hsplit : dotProduct xm (M.mulVec x) =
      dotProduct xm (M.mulVec xp) - dotProduct xm (M.mulVec xm) := by
    rw [hx_eq, Matrix.mulVec_sub, dotProduct_sub]
  have hxm_le : dotProduct xm (M.mulVec xm) ≤ 0 := by linarith
  have hxm_zero : xm = 0 := by
    by_contra hne
    have hpos : 0 < dotProduct xm (M.mulVec xm) := by
      simpa using hPD.dotProduct_mulVec_pos hne
    linarith
  intro i
  have hi : xm i = 0 := congrFun hxm_zero i
  have hle : -x i ≤ 0 := by
    have : -x i ≤ max (-x i) 0 := le_max_left _ _
    linarith
  linarith

theorem spd_zmatrix_inv_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (hPD : M.PosDef) (hZ : ∀ i j, i ≠ j → M i j ≤ 0) :
    ∀ i j, 0 ≤ M⁻¹ i j := by
  intro i j
  have hUnit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (hPD.posSemidef.posDef_iff_isUnit.mp hPD)
  let x : m → ℝ := fun k => M⁻¹ k j
  have hMx : M.mulVec x = Pi.single j (1 : ℝ) := by
    funext k
    have hmul : (M * M⁻¹) k j = (1 : Matrix m m ℝ) k j := by
      rw [Matrix.mul_nonsing_inv M hUnit]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, x, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hmul
  have hb : ∀ k, 0 ≤ (Pi.single j (1 : ℝ) : m → ℝ) k := by
    intro k; by_cases h : k = j <;> simp [h]
  exact spd_zmatrix_sol_nonneg M hPD hZ x (Pi.single j 1) hMx hb i

theorem spd_zmatrix_inv_pos {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (hPD : M.PosDef) (hZ : ∀ i j, i ≠ j → M i j ≤ 0)
    (hConn : (graphOf M).Connected) :
    ∀ i j, 0 < M⁻¹ i j := by
  have hnn := spd_zmatrix_inv_nonneg M hPD hZ
  have hUnit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (hPD.posSemidef.posDef_iff_isUnit.mp hPD)
  intro i j
  have hdiag : 0 < M⁻¹ j j := by
    refine lt_of_le_of_ne (hnn j j) ?_
    intro h0
    have hmul : (M * M⁻¹) j j = 1 := by
      rw [Matrix.mul_nonsing_inv M hUnit]; simp
    rw [Matrix.mul_apply] at hmul
    have hle : ∑ k : m, M j k * M⁻¹ k j ≤ 0 := by
      apply Finset.sum_nonpos; intro k _
      by_cases hkj : k = j
      · subst hkj; rw [← h0, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hZ j k (Ne.symm hkj)) (hnn k j)
    linarith
  have hstep : ∀ u v : m, (graphOf M).Adj u v → 0 < M⁻¹ u j → 0 < M⁻¹ v j := by
    intro u v hadj hu
    refine lt_of_le_of_ne (hnn v j) ?_
    intro hv0
    by_cases hvj : v = j
    · subst hvj; linarith
    · have hmul : (M * M⁻¹) v j = 0 := by
        rw [Matrix.mul_nonsing_inv M hUnit]; simp [hvj]
      rw [Matrix.mul_apply] at hmul
      have hterm : M v u * M⁻¹ u j < 0 :=
        mul_neg_of_neg_of_pos hadj.2.2 hu
      have hrest : ∀ k : m, k ≠ u → M v k * M⁻¹ k j ≤ 0 := by
        intro k _
        by_cases hkv : k = v
        · subst hkv; rw [← hv0, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hZ v k (Ne.symm hkv)) (hnn k j)
      have hsum_neg : ∑ k : m, M v k * M⁻¹ k j < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have h2 : ∑ k ∈ Finset.univ.erase u, M v k * M⁻¹ k j ≤ 0 :=
          Finset.sum_nonpos fun k hk => hrest k (Finset.ne_of_mem_erase hk)
        linarith
      linarith
  have hwalk : ∀ {a b : m}, (graphOf M).Walk a b → 0 < M⁻¹ a j → 0 < M⁻¹ b j := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep _ _ hadj ha)
  exact (hConn j i).elim fun w => hwalk w hdiag

/-! ### Lemma 2.1: Structural Properties of Kron Reduction -/

theorem subMat_compl_det_isUnit {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty) :
    IsUnit (subMat Q αᶜ αᶜ).det := by
  have hPD := subMat_compl_posDef Q hIrr α hα
  exact (Matrix.isUnit_iff_isUnit_det _).mp (hPD.posSemidef.posDef_iff_isUnit.mp hPD)

theorem subMat_compl_inv_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty) :
    ∀ i j, 0 ≤ (subMat Q αᶜ αᶜ)⁻¹ i j := by
  apply spd_zmatrix_inv_nonneg (subMat Q αᶜ αᶜ) (subMat_compl_posDef Q hIrr α hα)
  intro i j hij
  exact hIrr.1.2.1 i.val j.val (fun h => hij (Subtype.ext h))

theorem acMat_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty) :
    ∀ i j, 0 ≤ acMat Q α i j := by
  intro i j
  have hinv := subMat_compl_inv_nonneg Q hIrr α hα
  simp only [acMat, Matrix.neg_apply, Matrix.mul_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_nonneg
  intro k _
  have hne : i.val ≠ k.val := by
    intro h
    have hk := k.property
    rw [← h] at hk
    exact (Finset.mem_compl.mp hk) i.property
  have hq : subMat Q α αᶜ i k ≤ 0 := hIrr.1.2.1 i.val k.val hne
  have hterm : -(subMat Q α αᶜ i k * (subMat Q αᶜ αᶜ)⁻¹ k j) =
      (-subMat Q α αᶜ i k) * (subMat Q αᶜ αᶜ)⁻¹ k j := by ring
  rw [hterm]
  exact mul_nonneg (neg_nonneg.mpr hq) (hinv k j)
theorem acMat_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty)
    (hIntConn : (graphOf (subMat Q αᶜ αᶜ)).Connected)
    (hBdryAdj : ∀ i : {i : Fin n // i ∈ α}, ∃ j : {j : Fin n // j ∈ αᶜ},
      (graphOf Q).Adj i.val j.val) :
    ∀ i j, 0 < acMat Q α i j := by
  have hinv_pos : ∀ k j, 0 < (subMat Q αᶜ αᶜ)⁻¹ k j := by
    apply spd_zmatrix_inv_pos (subMat Q αᶜ αᶜ) (subMat_compl_posDef Q hIrr α hα)
    · intro u v huv; exact hIrr.1.2.1 u.val v.val (fun h => huv (Subtype.ext h))
    · exact hIntConn
  intro i j
  obtain ⟨k0, hk0⟩ := hBdryAdj i
  simp only [acMat, Matrix.neg_apply, Matrix.mul_apply]
  rw [← Finset.sum_neg_distrib]
  have hnn : ∀ k : {k : Fin n // k ∈ αᶜ},
      0 ≤ -(subMat Q α αᶜ i k * (subMat Q αᶜ αᶜ)⁻¹ k j) := by
    intro k
    have hne : i.val ≠ k.val := by
      intro h; have hk := k.property; rw [← h] at hk
      exact (Finset.mem_compl.mp hk) i.property
    have hterm : -(subMat Q α αᶜ i k * (subMat Q αᶜ αᶜ)⁻¹ k j) =
        (-subMat Q α αᶜ i k) * (subMat Q αᶜ αᶜ)⁻¹ k j := by ring
    rw [hterm]
    exact mul_nonneg (neg_nonneg.mpr (hIrr.1.2.1 i.val k.val hne)) (le_of_lt (hinv_pos k j))
  have hpos0 : 0 < -(subMat Q α αᶜ i k0 * (subMat Q αᶜ αᶜ)⁻¹ k0 j) := by
    have hterm : -(subMat Q α αᶜ i k0 * (subMat Q αᶜ αᶜ)⁻¹ k0 j) =
        (-subMat Q α αᶜ i k0) * (subMat Q αᶜ αᶜ)⁻¹ k0 j := by ring
    rw [hterm]
    exact mul_pos (neg_pos.mpr hk0.2.1) (hinv_pos k0 j)
  calc
    0 < -(subMat Q α αᶜ i k0 * (subMat Q αᶜ αᶜ)⁻¹ k0 j) := hpos0
    _ ≤ ∑ k : {k : Fin n // k ∈ αᶜ}, -(subMat Q α αᶜ i k * (subMat Q αᶜ αᶜ)⁻¹ k j) :=
      Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k0)
theorem schurComp_isSymm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hSym : Q.IsSymm)
    (α : Finset (Fin n)) : (schurComp Q α).IsSymm := by
  have hAA : (subMat Q α α).IsSymm := by
    ext i j; exact congrFun (congrFun hSym i.val) j.val
  have hBB : (subMat Q αᶜ αᶜ).IsSymm := by
    ext i j; exact congrFun (congrFun hSym i.val) j.val
  have hAB : (subMat Q α αᶜ).transpose = subMat Q αᶜ α := by
    ext i j; exact congrFun (congrFun hSym i.val) j.val
  have hBA : (subMat Q αᶜ α).transpose = subMat Q α αᶜ := by
    ext i j; exact congrFun (congrFun hSym i.val) j.val
  have hInv : (subMat Q αᶜ αᶜ)⁻¹.transpose = (subMat Q αᶜ αᶜ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hBB]
  unfold Matrix.IsSymm schurComp
  rw [Matrix.transpose_sub, hAA, Matrix.transpose_mul, Matrix.transpose_mul, hBA, hInv, hAB,
    Matrix.mul_assoc]
theorem schurComp_le_subMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty) :
    ∀ i j, schurComp Q α i j ≤ subMat Q α α i j := by
  have hac := acMat_nonneg Q hIrr α hα
  intro i j
  have hsub : subMat Q α α i j - schurComp Q α i j =
      (acMat Q α * (-(subMat Q αᶜ α))) i j := by
    simp [schurComp, acMat, Matrix.mul_neg, Matrix.neg_mul]
  have hnn : 0 ≤ (acMat Q α * (-(subMat Q αᶜ α))) i j := by
    simp only [Matrix.mul_apply, Matrix.neg_apply, subMat, Matrix.submatrix_apply]
    apply Finset.sum_nonneg
    intro k _
    have hne : k.val ≠ j.val := by
      intro h; have hk := k.property; rw [h] at hk
      exact (Finset.mem_compl.mp hk) j.property
    exact mul_nonneg (hac i k) (neg_nonneg.mpr (hIrr.1.2.1 k.val j.val hne))
  linarith

theorem sum_fin_split {n : ℕ} (α : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) =
      (∑ i : {i : Fin n // i ∈ α}, f i.val) + (∑ j : {j : Fin n // j ∈ αᶜ}, f j.val) := by
  rw [Finset.sum_coe_sort (s := α) (f := f), Finset.sum_coe_sort (s := αᶜ) (f := f)]
  exact (Finset.sum_add_sum_compl α f).symm

theorem schurComp_rowSum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty)
    (i : {i : Fin n // i ∈ α}) :
    ∑ j : {j : Fin n // j ∈ α}, schurComp Q α i j =
      (∑ k : Fin n, Q i.val k) +
        ∑ j : {j : Fin n // j ∈ αᶜ}, acMat Q α i j * (∑ k : Fin n, Q j.val k) := by
  have hUnit := subMat_compl_det_isUnit Q hIrr α hα
  have hrowA : ∑ j : {j : Fin n // j ∈ α}, subMat Q α α i j =
      (∑ k : Fin n, Q i.val k) - ∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q α αᶜ i k := by
    have h := sum_fin_split α (fun k => Q i.val k)
    simp only [subMat, Matrix.submatrix_apply]
    linarith
  have hrowB : ∀ m : {m : Fin n // m ∈ αᶜ},
      ∑ j : {j : Fin n // j ∈ α}, subMat Q αᶜ α m j =
        (∑ k : Fin n, Q m.val k) - ∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q αᶜ αᶜ m k := by
    intro m
    have h := sum_fin_split α (fun k => Q m.val k)
    simp only [subMat, Matrix.submatrix_apply]
    linarith
  have hmul : ∑ j : {j : Fin n // j ∈ α},
      (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ α) i j =
      ∑ m : {m : Fin n // m ∈ αᶜ},
        (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹) i m *
          (∑ j : {j : Fin n // j ∈ α}, subMat Q αᶜ α m j) := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hcancel : ∑ m : {m : Fin n // m ∈ αᶜ},
      (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹) i m *
        (∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q αᶜ αᶜ m k) =
      ∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q α αᶜ i k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ αᶜ) i k = subMat Q α αᶜ i k := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUnit, Matrix.mul_one]
    simpa [Matrix.mul_apply] using h1
  calc
    ∑ j : {j : Fin n // j ∈ α}, schurComp Q α i j
        = (∑ j : {j : Fin n // j ∈ α}, subMat Q α α i j) -
          (∑ j : {j : Fin n // j ∈ α},
            (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ α) i j) := by
          simp only [schurComp, Matrix.sub_apply, Finset.sum_sub_distrib]
    _ = ((∑ k : Fin n, Q i.val k) - ∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q α αᶜ i k) -
          ∑ m : {m : Fin n // m ∈ αᶜ},
            (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹) i m *
              ((∑ k : Fin n, Q m.val k) -
                ∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q αᶜ αᶜ m k) := by
          rw [hrowA, hmul]
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [hrowB m]
    _ = (∑ k : Fin n, Q i.val k) -
          ∑ m : {m : Fin n // m ∈ αᶜ},
            (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹) i m * (∑ k : Fin n, Q m.val k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [hcancel]
          ring
    _ = (∑ k : Fin n, Q i.val k) +
          ∑ j : {j : Fin n // j ∈ αᶜ}, acMat Q α i j * (∑ k : Fin n, Q j.val k) := by
          simp only [acMat, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
          ring

theorem schurComp_isLoopyLaplacian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty) :
    IsLoopyLaplacian (schurComp Q α) := by
  refine ⟨schurComp_isSymm Q hIrr.1.1 α, ?_, ?_⟩
  · intro i j hij
    have hle := schurComp_le_subMat Q hIrr α hα i j
    have hq : subMat Q α α i j ≤ 0 := hIrr.1.2.1 i.val j.val (fun h => hij (Subtype.ext h))
    linarith
  · intro i
    rw [schurComp_rowSum Q hIrr α hα i]
    apply add_nonneg (hIrr.1.2.2 i.val)
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (acMat_nonneg Q hIrr α hα i j) (hIrr.1.2.2 j.val)

theorem schurComp_isLooplessLaplacian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (hLL : IsLooplessLaplacian Q)
    (α : Finset (Fin n)) (hα : α.Nonempty) :
    IsLooplessLaplacian (schurComp Q α) := by
  refine ⟨schurComp_isLoopyLaplacian Q hIrr α hα, ?_⟩
  intro i
  rw [schurComp_rowSum Q hIrr α hα i, hLL.2 i.val]
  simp [hLL.2]

theorem schurComp_quadForm_lift {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (α : Finset (Fin n)) (hα : α.Nonempty)
    (y : {i : Fin n // i ∈ α} → ℝ) :
    let z : {j : Fin n // j ∈ αᶜ} → ℝ :=
      -((subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ α).mulVec y
    let x : Fin n → ℝ := fun k => if hk : k ∈ α then y ⟨k, hk⟩ else z ⟨k, Finset.mem_compl.mpr hk⟩
    dotProduct y ((schurComp Q α).mulVec y) = dotProduct x (Q.mulVec x) := by
  intro z x
  have hUnit := subMat_compl_det_isUnit Q hIrr α hα
  have hxA : ∀ i : {i : Fin n // i ∈ α}, x i.val = y i := fun i => by
    change (if hk : i.val ∈ α then y ⟨i.val, hk⟩ else _) = y i
    split_ifs with h
    · rfl
    · exact absurd i.property h
  have hxB : ∀ j : {j : Fin n // j ∈ αᶜ}, x j.val = z j := fun j => by
    change (if hk : j.val ∈ α then y ⟨j.val, hk⟩ else _) = z j
    split_ifs with h
    · exact absurd h (Finset.mem_compl.mp j.property)
    · rfl
  have hQxB : ∀ j : {j : Fin n // j ∈ αᶜ}, (Q.mulVec x) j.val = 0 := by
    intro j
    have hsplit : (Q.mulVec x) j.val =
        ((subMat Q αᶜ α).mulVec y) j + ((subMat Q αᶜ αᶜ).mulVec z) j := by
      simp only [Matrix.mulVec, dotProduct, subMat, Matrix.submatrix_apply]
      rw [sum_fin_split α (fun k => Q j.val k * x k)]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [hxA i]
      · exact Finset.sum_congr rfl fun k _ => by rw [hxB k]
    rw [hsplit]
    have hBz : (subMat Q αᶜ αᶜ).mulVec z = -((subMat Q αᶜ α).mulVec y) := by
      dsimp [z]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mul]
    rw [hBz, Pi.neg_apply, add_neg_cancel]
  have hQxA : ∀ i : {i : Fin n // i ∈ α}, (Q.mulVec x) i.val = ((schurComp Q α).mulVec y) i := by
    intro i
    have hsplit : (Q.mulVec x) i.val =
        ((subMat Q α α).mulVec y) i + ((subMat Q α αᶜ).mulVec z) i := by
      simp only [Matrix.mulVec, dotProduct, subMat, Matrix.submatrix_apply]
      rw [sum_fin_split α (fun k => Q i.val k * x k)]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by rw [hxA k]
      · exact Finset.sum_congr rfl fun k _ => by rw [hxB k]
    rw [hsplit]
    have hAz : (subMat Q α αᶜ).mulVec z =
        -((subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ α).mulVec y) := by
      dsimp [z]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hAz, Pi.neg_apply, ← sub_eq_add_neg]
    change ((subMat Q α α).mulVec y -
      (subMat Q α αᶜ * (subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ α).mulVec y) i = _
    rw [← Matrix.sub_mulVec]
    rfl
  simp only [dotProduct]
  rw [sum_fin_split α (fun k => x k * Q.mulVec x k)]
  have htermB : ∑ j : {j : Fin n // j ∈ αᶜ}, x j.val * Q.mulVec x j.val = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hQxB j, mul_zero]
  rw [htermB, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [hxA i, hQxA i]

theorem schurComp_isStrictlyLoopyLaplacian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (hSL : IsStrictlyLoopyLaplacian Q)
    (α : Finset (Fin n)) (hα : α.Nonempty) :
    IsStrictlyLoopyLaplacian (schurComp Q α) := by
  have hLoopy := schurComp_isLoopyLaplacian Q hIrr α hα
  refine ⟨hLoopy, ?_⟩
  let ones : {i : Fin n // i ∈ α} → ℝ := fun _ => 1
  have hquad := schurComp_quadForm_lift Q hIrr α hα ones
  have hPD := strictlyLoopy_posDef Q hIrr hSL
  obtain ⟨a0, ha0⟩ := hα
  have hxne : (fun k => if hk : k ∈ α then ones ⟨k, hk⟩
      else (-((subMat Q αᶜ αᶜ)⁻¹ * subMat Q αᶜ α).mulVec ones) ⟨k, Finset.mem_compl.mpr hk⟩) ≠ 0 := by
    intro h0
    have ha := congrFun h0 a0
    simp only [ha0, dite_true, ones, Pi.zero_apply] at ha
    exact one_ne_zero ha
  have hpos : 0 < dotProduct ones ((schurComp Q α).mulVec ones) := by
    rw [hquad]
    simpa using hPD.dotProduct_mulVec_pos hxne
  have hsum : dotProduct ones ((schurComp Q α).mulVec ones) =
      ∑ i : {i : Fin n // i ∈ α}, ∑ j : {j : Fin n // j ∈ α}, schurComp Q α i j := by
    simp [dotProduct, Matrix.mulVec, ones]
  rw [hsum] at hpos
  by_contra hno
  push Not at hno
  have hle : ∑ i : {i : Fin n // i ∈ α}, ∑ j : {j : Fin n // j ∈ α}, schurComp Q α i j ≤ 0 :=
    Finset.sum_nonpos fun i _ => hno i
  linarith

theorem acMat_colStochastic {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (hLL : IsLooplessLaplacian Q)
    (α : Finset (Fin n)) (hα : α.Nonempty) :
    ∀ j : {j : Fin n // j ∈ αᶜ}, ∑ i : {i : Fin n // i ∈ α}, acMat Q α i j = 1 := by
  have hUnit := subMat_compl_det_isUnit Q hIrr α hα
  have hSym := hIrr.1.1
  have hBA : ∀ m : {m : Fin n // m ∈ αᶜ},
      ∑ i : {i : Fin n // i ∈ α}, subMat Q αᶜ α m i =
        -(∑ k : {k : Fin n // k ∈ αᶜ}, subMat Q αᶜ αᶜ m k) := by
    intro m
    have h0 : ∑ k : Fin n, Q m.val k = 0 := hLL.2 m.val
    rw [sum_fin_split α (fun k => Q m.val k)] at h0
    simp only [subMat, Matrix.submatrix_apply]
    linarith
  have hAB : ∀ i : {i : Fin n // i ∈ α}, ∀ m : {m : Fin n // m ∈ αᶜ},
      subMat Q α αᶜ i m = subMat Q αᶜ α m i := fun i m => by
    simp only [subMat, Matrix.submatrix_apply]
    exact (congrFun (congrFun hSym i.val) m.val).symm
  intro j
  simp only [acMat, Matrix.neg_apply, Matrix.mul_apply]
  simp_rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have h1 : ∀ m : {m : Fin n // m ∈ αᶜ},
      ∑ i : {i : Fin n // i ∈ α}, -(subMat Q α αᶜ i m * (subMat Q αᶜ αᶜ)⁻¹ m j) =
      (-(∑ i : {i : Fin n // i ∈ α}, subMat Q αᶜ α m i)) * (subMat Q αᶜ αᶜ)⁻¹ m j := by
    intro m
    simp_rw [hAB _ m, ← neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
  simp_rw [h1, hBA, neg_neg]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ k : {k : Fin n // k ∈ αᶜ},
      ∑ m : {m : Fin n // m ∈ αᶜ}, subMat Q αᶜ αᶜ m k * (subMat Q αᶜ αᶜ)⁻¹ m j =
      (subMat Q αᶜ αᶜ * (subMat Q αᶜ αᶜ)⁻¹) k j := by
    intro k
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmk : subMat Q αᶜ αᶜ m k = subMat Q αᶜ αᶜ k m :=
      congrFun (congrFun hSym k.val) m.val
    rw [hmk]
  simp_rw [h2, Matrix.mul_nonsing_inv _ hUnit]
  simp [Matrix.one_apply]

/-! ### Reindexing Bridge between General Subset α and Initial Segment α = I_k -/

theorem submatrix_equiv_mul {m₁ m₂ n₁ n₂ p₁ p₂ : Type*}
    [Fintype n₁] [Fintype n₂] {R : Type*} [Semiring R]
    (A : Matrix m₂ n₂ R) (B : Matrix n₂ p₂ R)
    (e₁ : m₁ → m₂) (e₂ : n₁ ≃ n₂) (e₃ : p₁ → p₂) :
    A.submatrix e₁ e₂ * B.submatrix e₂ e₃ = (A * B).submatrix e₁ e₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₂ _ _ fun _ => rfl

theorem submatrix_equiv_det_isUnit {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {K : Type*} [Field K]
    (A : Matrix m₂ m₂ K) (e : m₁ ≃ m₂) (hA : IsUnit A.det) :
    IsUnit (A.submatrix e e).det := by
  have h1 : (A⁻¹.submatrix e e) * (A.submatrix e e) = 1 := by
    rw [submatrix_equiv_mul, Matrix.nonsing_inv_mul A hA]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hdet : (A⁻¹.submatrix e e).det * (A.submatrix e e).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact IsUnit.of_mul_eq_one_right _ hdet

theorem submatrix_equiv_inv {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {K : Type*} [Field K]
    (A : Matrix m₂ m₂ K) (e : m₁ ≃ m₂) (hA : IsUnit A.det) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  apply Matrix.inv_eq_left_inv
  rw [submatrix_equiv_mul, Matrix.nonsing_inv_mul A hA]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

def initFinset {k n : ℕ} (_h : k ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

def boundaryEquiv {k n : ℕ} (h : k ≤ n) : Fin k ≃ {i : Fin n // i ∈ initFinset h} where
  toFun i := ⟨boundaryEmbed h i, by simp [initFinset, boundaryEmbed]⟩
  invFun x := ⟨x.val.val, by simpa [initFinset] using x.property⟩
  left_inv i := by ext; rfl
  right_inv x := by ext; rfl

def interiorEquiv {k n : ℕ} (h : k ≤ n) : Fin (n - k) ≃ {i : Fin n // i ∈ (initFinset h)ᶜ} where
  toFun j := ⟨interiorEmbed h j, by simp [initFinset, interiorEmbed]⟩
  invFun x := ⟨x.val.val - k, by
    have hge : k ≤ x.val.val := by
      have hx := x.property
      simp only [Finset.mem_compl, initFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hx
      exact hx
    omega⟩
  left_inv j := by ext; simp [interiorEmbed]
  right_inv x := by
    ext
    have hge : k ≤ x.val.val := by
      have hx := x.property
      simp only [Finset.mem_compl, initFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hx
      exact hx
    simp [interiorEmbed]; omega

theorem initFinset_nonempty {k n : ℕ} (h : k ≤ n) (hk : 0 < k) :
    (initFinset h).Nonempty :=
  ⟨boundaryEmbed h ⟨0, hk⟩, by simp [initFinset, boundaryEmbed, hk]⟩

theorem blockBB_eq_submatrix {k n : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    blockBB h Q = (subMat Q (initFinset h)ᶜ (initFinset h)ᶜ).submatrix
      (interiorEquiv h) (interiorEquiv h) := by
  ext i j; rfl

theorem blockBB_det_isUnit {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    IsUnit (blockBB h Q).det := by
  rw [blockBB_eq_submatrix]
  exact submatrix_equiv_det_isUnit _ (interiorEquiv h)
    (subMat_compl_det_isUnit Q hIrr (initFinset h) (initFinset_nonempty h hk))

theorem kronRed_eq_submatrix_schurComp {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    kronRed h Q = (schurComp Q (initFinset h)).submatrix
      (boundaryEquiv h) (boundaryEquiv h) := by
  have hUnit := subMat_compl_det_isUnit Q hIrr (initFinset h) (initFinset_nonempty h hk)
  have hInv : (blockBB h Q)⁻¹ = (subMat Q (initFinset h)ᶜ (initFinset h)ᶜ)⁻¹.submatrix
      (interiorEquiv h) (interiorEquiv h) := by
    rw [blockBB_eq_submatrix]
    exact submatrix_equiv_inv _ (interiorEquiv h) hUnit
  have hAB : blockAB h Q = (subMat Q (initFinset h) (initFinset h)ᶜ).submatrix
      (boundaryEquiv h) (interiorEquiv h) := by ext i j; rfl
  have hBA : blockBA h Q = (subMat Q (initFinset h)ᶜ (initFinset h)).submatrix
      (interiorEquiv h) (boundaryEquiv h) := by ext i j; rfl
  have hAA : blockAA h Q = (subMat Q (initFinset h) (initFinset h)).submatrix
      (boundaryEquiv h) (boundaryEquiv h) := by ext i j; rfl
  unfold kronRed schurComp
  rw [hAA, hAB, hInv, hBA, submatrix_equiv_mul, submatrix_equiv_mul]
  rfl

theorem kronAc_eq_submatrix_acMat {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    kronAc h Q = (acMat Q (initFinset h)).submatrix
      (boundaryEquiv h) (interiorEquiv h) := by
  have hUnit := subMat_compl_det_isUnit Q hIrr (initFinset h) (initFinset_nonempty h hk)
  have hInv : (blockBB h Q)⁻¹ = (subMat Q (initFinset h)ᶜ (initFinset h)ᶜ)⁻¹.submatrix
      (interiorEquiv h) (interiorEquiv h) := by
    rw [blockBB_eq_submatrix]
    exact submatrix_equiv_inv _ (interiorEquiv h) hUnit
  have hAB : blockAB h Q = (subMat Q (initFinset h) (initFinset h)ᶜ).submatrix
      (boundaryEquiv h) (interiorEquiv h) := by ext i j; rfl
  unfold kronAc acMat
  rw [hAB, hInv, submatrix_equiv_mul]
  rfl

theorem isLoopyLaplacian_submatrix {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (M : Matrix m₂ m₂ ℝ) (e : m₁ ≃ m₂)
    (hM : IsLoopyLaplacian M) : IsLoopyLaplacian (M.submatrix e e) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; exact congrFun (congrFun hM.1 (e i)) (e j)
  · intro i j hij; exact hM.2.1 (e i) (e j) (fun h => hij (e.injective h))
  · intro i
    have hsum : ∑ j : m₁, M.submatrix e e i j = ∑ j : m₂, M (e i) j :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum]; exact hM.2.2 (e i)

theorem isLooplessLaplacian_submatrix {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (M : Matrix m₂ m₂ ℝ) (e : m₁ ≃ m₂)
    (hM : IsLooplessLaplacian M) : IsLooplessLaplacian (M.submatrix e e) := by
  refine ⟨isLoopyLaplacian_submatrix M e hM.1, ?_⟩
  intro i
  have hsum : ∑ j : m₁, M.submatrix e e i j = ∑ j : m₂, M (e i) j :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum]; exact hM.2 (e i)

theorem isStrictlyLoopyLaplacian_submatrix {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (M : Matrix m₂ m₂ ℝ) (e : m₁ ≃ m₂)
    (hM : IsStrictlyLoopyLaplacian M) : IsStrictlyLoopyLaplacian (M.submatrix e e) := by
  refine ⟨isLoopyLaplacian_submatrix M e hM.1, ?_⟩
  obtain ⟨i0, hi0⟩ := hM.2
  refine ⟨e.symm i0, ?_⟩
  have hsum : ∑ j : m₁, M.submatrix e e (e.symm i0) j = ∑ j : m₂, M i0 j := by
    have : ∑ j : m₁, M (e (e.symm i0)) (e j) = ∑ j : m₂, M i0 j := by
      simp only [Equiv.apply_symm_apply]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    exact this
  rw [hsum]; exact hi0

theorem kronRed_isLoopyLaplacian {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    IsLoopyLaplacian (kronRed h Q) := by
  rw [kronRed_eq_submatrix_schurComp h hk Q hIrr]
  exact isLoopyLaplacian_submatrix _ _ (schurComp_isLoopyLaplacian Q hIrr _ (initFinset_nonempty h hk))

theorem kronRed_isLooplessLaplacian {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) (hLL : IsLooplessLaplacian Q) :
    IsLooplessLaplacian (kronRed h Q) := by
  rw [kronRed_eq_submatrix_schurComp h hk Q hIrr]
  exact isLooplessLaplacian_submatrix _ _
    (schurComp_isLooplessLaplacian Q hIrr hLL _ (initFinset_nonempty h hk))

theorem kronRed_isStrictlyLoopyLaplacian {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) :
    IsStrictlyLoopyLaplacian (kronRed h Q) := by
  rw [kronRed_eq_submatrix_schurComp h hk Q hIrr]
  exact isStrictlyLoopyLaplacian_submatrix _ _
    (schurComp_isStrictlyLoopyLaplacian Q hIrr hSL _ (initFinset_nonempty h hk))

theorem kronRed_rowSum {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) (i : Fin k) :
    ∑ j : Fin k, kronRed h Q i j =
      (∑ m : Fin n, Q (boundaryEmbed h i) m) +
        ∑ j : Fin (n - k), kronAc h Q i j * (∑ m : Fin n, Q (interiorEmbed h j) m) := by
  rw [kronRed_eq_submatrix_schurComp h hk Q hIrr, kronAc_eq_submatrix_acMat h hk Q hIrr]
  have hsumL : ∑ j : Fin k, (schurComp Q (initFinset h)).submatrix
      (boundaryEquiv h) (boundaryEquiv h) i j =
      ∑ j : {j : Fin n // j ∈ initFinset h}, schurComp Q (initFinset h) (boundaryEquiv h i) j :=
    Fintype.sum_equiv (boundaryEquiv h) _ _ fun _ => rfl
  have hsumR : ∑ j : Fin (n - k),
      (acMat Q (initFinset h)).submatrix (boundaryEquiv h) (interiorEquiv h) i j *
        (∑ m : Fin n, Q (interiorEmbed h j) m) =
      ∑ j : {j : Fin n // j ∈ (initFinset h)ᶜ},
        acMat Q (initFinset h) (boundaryEquiv h i) j * (∑ m : Fin n, Q j.val m) :=
    Fintype.sum_equiv (interiorEquiv h) _ _ fun _ => rfl
  rw [hsumL, hsumR]
  exact schurComp_rowSum Q hIrr (initFinset h) (initFinset_nonempty h hk) (boundaryEquiv h i)

/-! ### Lemma 3.1 (Parts 1 and 3): Augmented Laplacian Algebra and Commutation -/

theorem augmentedLaplacian_castSucc_castSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    augmentedLaplacian Q (Fin.castSucc i) (Fin.castSucc j) = Q i j := by
  simp [augmentedLaplacian]

theorem augmentedLaplacian_castSucc_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    augmentedLaplacian Q (Fin.castSucc i) (Fin.last n) = -adjOf Q i i := by
  simp [augmentedLaplacian]

theorem augmentedLaplacian_last_castSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    augmentedLaplacian Q (Fin.last n) (Fin.castSucc j) = -adjOf Q j j := by
  simp [augmentedLaplacian]

theorem augmentedLaplacian_last_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    augmentedLaplacian Q (Fin.last n) (Fin.last n) = ∑ k : Fin n, adjOf Q k k := by
  simp [augmentedLaplacian]

theorem augmentedLaplacian_isLoopless {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsLoopyLaplacian Q) :
    IsLooplessLaplacian (augmentedLaplacian Q) := by
  have hSym : (augmentedLaplacian Q).IsSymm := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rfl
      · simp [augmentedLaplacian]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [augmentedLaplacian]
      · simpa [augmentedLaplacian] using congrFun (congrFun hQ.1 i') j'
  have hOff : ∀ i j : Fin (n + 1), i ≠ j → augmentedLaplacian Q i j ≤ 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _
        simp only [augmentedLaplacian_last_castSucc, adjOf, ↓reduceIte]
        linarith [hQ.2.2 j']
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [augmentedLaplacian_castSucc_last, adjOf, ↓reduceIte]
        linarith [hQ.2.2 i']
      · intro hij
        simp only [augmentedLaplacian_castSucc_castSucc]
        exact hQ.2.1 i' j' (fun h => hij (by rw [h]))
  have hRow : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), augmentedLaplacian Q i j = 0 := by
    intro i
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [augmentedLaplacian_last_castSucc, augmentedLaplacian_last_last,
        Finset.sum_neg_distrib, neg_add_cancel]
    · simp only [augmentedLaplacian_castSucc_castSucc, augmentedLaplacian_castSucc_last,
        adjOf, ↓reduceIte, add_neg_cancel]
  exact ⟨⟨hSym, hOff, fun i => by rw [hRow i]⟩, hRow⟩

theorem augmentedLaplacian_isIrreducible {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (hSL : IsStrictlyLoopyLaplacian Q) :
    IsIrreducibleLaplacian (augmentedLaplacian Q) := by
  have hLL := augmentedLaplacian_isLoopless Q hIrr.1
  refine ⟨hLL.1, ?_⟩
  have : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
  have hLift : ∀ u v : Fin n, (graphOf Q).Adj u v →
      (graphOf (augmentedLaplacian Q)).Adj (Fin.castSucc u) (Fin.castSucc v) := by
    intro u v hadj
    refine ⟨fun h => hadj.1 (Fin.castSucc_injective n h), ?_, ?_⟩
    · simpa [augmentedLaplacian] using hadj.2.1
    · simpa [augmentedLaplacian] using hadj.2.2
  have hReachCast : ∀ u v : Fin n,
      (graphOf (augmentedLaplacian Q)).Reachable (Fin.castSucc u) (Fin.castSucc v) := by
    intro u v
    exact (hIrr.2 u v).elim fun w =>
      ⟨w.map ⟨Fin.castSucc, fun {a b} h => hLift a b h⟩⟩
  obtain ⟨i0, hi0⟩ := hSL.2
  have hAdjLast : (graphOf (augmentedLaplacian Q)).Adj (Fin.castSucc i0) (Fin.last n) := by
    refine ⟨Fin.castSucc_ne_last i0, ?_, ?_⟩
    · simp only [augmentedLaplacian_castSucc_last, adjOf, ↓reduceIte]; linarith
    · simp only [augmentedLaplacian_last_castSucc, adjOf, ↓reduceIte]; linarith
  refine SimpleGraph.Connected.mk fun u v => ?_
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · refine Fin.lastCases ?_ (fun v' => ?_) v
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable hAdjLast.symm).trans (hReachCast i0 v')
  · refine Fin.lastCases ?_ (fun v' => ?_) v
    · exact (hReachCast u' i0).trans (SimpleGraph.Adj.reachable hAdjLast)
    · exact hReachCast u' v'

def augBoundaryFinset {k n : ℕ} (h : k ≤ n) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) ((initFinset h).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)

def augBoundaryEquiv {k n : ℕ} (h : k ≤ n) :
    Fin (k + 1) ≃ {i : Fin (n + 1) // i ∈ augBoundaryFinset h} where
  toFun := Fin.lastCases
    ⟨Fin.last n, by simp [augBoundaryFinset]⟩
    (fun i => ⟨Fin.castSucc (boundaryEmbed h i), by
      simp only [augBoundaryFinset, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
        initFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨boundaryEmbed h i, by simp [boundaryEmbed], rfl⟩⟩)
  invFun x :=
    if hx : x.val = Fin.last n then Fin.last k
    else Fin.castSucc ⟨x.val.val, by
      have hm := x.property
      simp only [augBoundaryFinset, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
        initFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hm with hlast | ⟨a, ha, heq⟩
      · exact absurd hlast hx
      · have : x.val.val = a.val := by rw [← heq]; rfl
        omega⟩
  left_inv i := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp
    · simp only [Fin.lastCases_castSucc]
      split_ifs with hx
      · exact absurd hx (Fin.castSucc_ne_last (boundaryEmbed h i'))
      · ext; rfl
  right_inv x := by
    ext
    by_cases hx : x.val = Fin.last n
    · simp [hx]
    · simp only [hx, ↓reduceDIte, Fin.lastCases_castSucc, Fin.val_castSucc, boundaryEmbed]
noncomputable def kronRedAug {k n : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (schurComp (augmentedLaplacian Q) (augBoundaryFinset h)).submatrix
    (augBoundaryEquiv h) (augBoundaryEquiv h)

def augInteriorEquiv {k n : ℕ} (h : k ≤ n) :
    Fin (n - k) ≃ {i : Fin (n + 1) // i ∈ (augBoundaryFinset h)ᶜ} where
  toFun j := ⟨Fin.castSucc (interiorEmbed h j), by
    simp only [Finset.mem_compl, augBoundaryFinset, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, initFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_exists, not_and]
    refine ⟨Fin.castSucc_ne_last _, fun a ha heq => ?_⟩
    have hval : a.val = (interiorEmbed h j).val := congrArg Fin.val (Fin.castSucc_injective n heq)
    simp only [interiorEmbed] at hval
    omega⟩
  invFun x := ⟨x.val.val - k, by
    have hm := x.property
    simp only [Finset.mem_compl, augBoundaryFinset, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, initFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_exists, not_and] at hm
    have hne : x.val ≠ Fin.last n := hm.1
    have hlt : x.val.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.val.isLt)
      (fun heq => hne (Fin.ext heq))
    have hge : k ≤ x.val.val := by
      by_contra hlt_k
      push Not at hlt_k
      exact hm.2 ⟨x.val.val, hlt⟩ hlt_k (Fin.ext rfl)
    omega⟩
  left_inv j := by ext; simp [interiorEmbed]
  right_inv x := by
    ext
    have hm := x.property
    simp only [Finset.mem_compl, augBoundaryFinset, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, initFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_exists, not_and] at hm
    have hne : x.val ≠ Fin.last n := hm.1
    have hlt : x.val.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.val.isLt)
      (fun heq => hne (Fin.ext heq))
    have hge : k ≤ x.val.val := by
      by_contra hlt_k
      push Not at hlt_k
      exact hm.2 ⟨x.val.val, hlt⟩ hlt_k (Fin.ext rfl)
    simp [interiorEmbed]; omega

theorem augmentedLaplacian_kronRed_comm {k n : ℕ} (h : k ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) :
    kronRedAug h Q = augmentedLaplacian (kronRed h Q) := by
  have hAugIrr := augmentedLaplacian_isIrreducible Q hIrr hSL
  have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
  have hBne : (augBoundaryFinset h).Nonempty := ⟨Fin.last n, by simp [augBoundaryFinset]⟩
  have hRedLL : IsLooplessLaplacian (kronRedAug h Q) := by
    unfold kronRedAug
    exact isLooplessLaplacian_submatrix _ (augBoundaryEquiv h)
      (schurComp_isLooplessLaplacian _ hAugIrr hAugLL _ hBne)
  have hIntEq : (subMat (augmentedLaplacian Q) (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ).submatrix
      (augInteriorEquiv h) (augInteriorEquiv h) = blockBB h Q := by
    ext i j
    simp [subMat, augInteriorEquiv, blockBB, augmentedLaplacian]
  have hIntUnit := subMat_compl_det_isUnit (augmentedLaplacian Q) hAugIrr (augBoundaryFinset h) hBne
  have hInv : (blockBB h Q)⁻¹ =
      (subMat (augmentedLaplacian Q) (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹.submatrix
        (augInteriorEquiv h) (augInteriorEquiv h) := by
    rw [← hIntEq]
    exact submatrix_equiv_inv _ (augInteriorEquiv h) hIntUnit
  have hTopLeft : ∀ i j : Fin k,
      kronRedAug h Q (Fin.castSucc i) (Fin.castSucc j) = kronRed h Q i j := by
    intro i j
    unfold kronRedAug schurComp kronRed
    simp only [Matrix.submatrix_apply, Matrix.sub_apply]
    congr 1
    · simp [augBoundaryEquiv, subMat, blockAA, augmentedLaplacian]
    · simp only [Matrix.mul_apply]
      rw [← Fintype.sum_equiv (augInteriorEquiv h) _ _ fun _ => rfl]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hL : (subMat (augmentedLaplacian Q) (augBoundaryFinset h) (augBoundaryFinset h)ᶜ *
          (subMat (augmentedLaplacian Q) (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹)
            (augBoundaryEquiv h (Fin.castSucc i)) (augInteriorEquiv h m) =
          (blockAB h Q * (blockBB h Q)⁻¹) i m := by
        simp only [Matrix.mul_apply]
        rw [← Fintype.sum_equiv (augInteriorEquiv h) _ _ fun _ => rfl]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : subMat (augmentedLaplacian Q) (augBoundaryFinset h) (augBoundaryFinset h)ᶜ
            (augBoundaryEquiv h (Fin.castSucc i)) (augInteriorEquiv h r) = blockAB h Q i r := by
          simp [subMat, augBoundaryEquiv, augInteriorEquiv, blockAB, augmentedLaplacian]
        have h2 : (subMat (augmentedLaplacian Q) (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹
            (augInteriorEquiv h r) (augInteriorEquiv h m) = (blockBB h Q)⁻¹ r m := by
          rw [hInv]; rfl
        rw [h1, h2]
      have hR : subMat (augmentedLaplacian Q) (augBoundaryFinset h)ᶜ (augBoundaryFinset h)
          (augInteriorEquiv h m) (augBoundaryEquiv h (Fin.castSucc j)) = blockBA h Q m j := by
        simp [subMat, augBoundaryEquiv, augInteriorEquiv, blockBA, augmentedLaplacian]
      simp only [Matrix.mul_apply] at hL
      rw [hL, hR]
  have hTopRight : ∀ i : Fin k,
      kronRedAug h Q (Fin.castSucc i) (Fin.last k) = -adjOf (kronRed h Q) i i := by
    intro i
    have hrow := hRedLL.2 (Fin.castSucc i)
    rw [Fin.sum_univ_castSucc] at hrow
    simp_rw [hTopLeft i] at hrow
    simp only [adjOf, ↓reduceIte]
    linarith
  have hBotLeft : ∀ j : Fin k,
      kronRedAug h Q (Fin.last k) (Fin.castSucc j) = -adjOf (kronRed h Q) j j := by
    intro j
    have hsym := congrFun (congrFun hRedLL.1.1 (Fin.castSucc j)) (Fin.last k)
    simpa [Matrix.transpose_apply, hTopRight j] using hsym
  have hBotRight : kronRedAug h Q (Fin.last k) (Fin.last k) =
      ∑ i : Fin k, adjOf (kronRed h Q) i i := by
    have hrow := hRedLL.2 (Fin.last k)
    rw [Fin.sum_univ_castSucc] at hrow
    simp_rw [hBotLeft] at hrow
    rw [Finset.sum_neg_distrib] at hrow
    linarith
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [hBotRight, augmentedLaplacian_last_last]
    · rw [hBotLeft j', augmentedLaplacian_last_castSucc]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [hTopRight i', augmentedLaplacian_castSucc_last]
    · rw [hTopLeft i' j', augmentedLaplacian_castSucc_castSucc]

/-! ### Iterative Kron Reduction (Definition 3.2 & Lemma 3.3) -/

noncomputable def oneStepKron {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    Q (Fin.castSucc i) (Fin.castSucc j) -
      Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) /
        Q (Fin.last m) (Fin.last m)

noncomputable def iterKron : ∀ (ℓ : ℕ) {n : ℕ}, Matrix (Fin n) (Fin n) ℝ →
    Matrix (Fin (n - ℓ)) (Fin (n - ℓ)) ℝ
  | 0, _, Q => Q
  | ℓ + 1, n, Q =>
    if h : ℓ < n then
      oneStepKron ((iterKron ℓ Q).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)))
    else
      0
theorem oneStepKron_pivot_pos {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    0 < Q (Fin.last m) (Fin.last m) := by
  have hPD := subMat_compl_posDef Q hIrr (initFinset (Nat.le_succ m))
    (initFinset_nonempty (Nat.le_succ m) hm)
  have hmem : Fin.last m ∈ (initFinset (Nat.le_succ m))ᶜ := by
    simp [initFinset]
  let y : {i : Fin (m + 1) // i ∈ (initFinset (Nat.le_succ m))ᶜ} → ℝ := fun _ => 1
  have hyne : y ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨Fin.last m, hmem⟩
    exact one_ne_zero this
  have hpos : 0 < dotProduct y ((subMat Q (initFinset (Nat.le_succ m))ᶜ
      (initFinset (Nat.le_succ m))ᶜ).mulVec y) := by
    simpa using hPD.dotProduct_mulVec_pos hyne
  have huniq : ∀ x : {i : Fin (m + 1) // i ∈ (initFinset (Nat.le_succ m))ᶜ},
      x = ⟨Fin.last m, hmem⟩ := by
    intro x
    ext
    have hx := x.property
    simp only [Finset.mem_compl, initFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt] at hx
    have hlt := x.val.isLt
    simp only [Fin.val_last]
    omega
  have hcard : dotProduct y ((subMat Q (initFinset (Nat.le_succ m))ᶜ
      (initFinset (Nat.le_succ m))ᶜ).mulVec y) = Q (Fin.last m) (Fin.last m) := by
    simp only [dotProduct, Matrix.mulVec, y, one_mul, mul_one]
    have hfin : (Finset.univ : Finset {i : Fin (m + 1) // i ∈ (initFinset (Nat.le_succ m))ᶜ}) =
        {⟨Fin.last m, hmem⟩} := by
      ext x; simp [huniq x]
    rw [hfin]
    simp [subMat]
  linarith

theorem oneStepKron_eq_kronRed {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    oneStepKron Q = kronRed (Nat.le_succ m) Q := by
  have hpiv : Q (Fin.last m) (Fin.last m) ≠ 0 := ne_of_gt (oneStepKron_pivot_pos hm Q hIrr)
  have h0 : interiorEmbed (Nat.le_succ m) ⟨0, by omega⟩ = Fin.last m := by
    ext; simp [interiorEmbed]
  have huniv : (Finset.univ : Finset (Fin (m + 1 - m))) = {⟨0, by omega⟩} := by
    ext x; simp [Fin.ext_iff]; omega
  have hBB_inv : (blockBB (Nat.le_succ m) Q)⁻¹ =
      Matrix.of (fun _ _ => (Q (Fin.last m) (Fin.last m))⁻¹) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
      huniv, Finset.sum_singleton, blockBB, Matrix.submatrix_apply, h0]
    exact inv_mul_cancel₀ hpiv
  ext i j
  simp only [oneStepKron, kronRed, Matrix.sub_apply, blockAA, blockAB, blockBA,
    Matrix.submatrix_apply, Matrix.mul_apply, hBB_inv, Matrix.of_apply,
    huniv, Finset.sum_singleton]
  have hbi : boundaryEmbed (Nat.le_succ m) i = Fin.castSucc i := by ext; rfl
  have hbj : boundaryEmbed (Nat.le_succ m) j = Fin.castSucc j := by ext; rfl
  rw [hbi, hbj, h0]
  ring
theorem oneStepKron_adj_iff {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (i j : Fin m) (hij : i ≠ j) :
    (graphOf (oneStepKron Q)).Adj i j ↔
      (graphOf Q).Adj (Fin.castSucc i) (Fin.castSucc j) ∨
        ((graphOf Q).Adj (Fin.castSucc i) (Fin.last m) ∧
          (graphOf Q).Adj (Fin.last m) (Fin.castSucc j)) := by
  have hpiv : 0 < Q (Fin.last m) (Fin.last m) := oneStepKron_pivot_pos hm Q hIrr
  have hSym : ∀ a b, Q b a = Q a b := fun a b => congrFun (congrFun hIrr.1.1 a) b
  have h1Sym : (oneStepKron Q).IsSymm := by
    rw [oneStepKron_eq_kronRed hm Q hIrr]
    exact (kronRed_isLoopyLaplacian (Nat.le_succ m) hm Q hIrr).1
  have h1s : ∀ a b, oneStepKron Q b a = oneStepKron Q a b :=
    fun a b => congrFun (congrFun h1Sym a) b
  have hne_ij : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective m h)
  have hqij : Q (Fin.castSucc i) (Fin.castSucc j) ≤ 0 := hIrr.1.2.1 _ _ hne_ij
  have hqim : Q (Fin.castSucc i) (Fin.last m) ≤ 0 := hIrr.1.2.1 _ _ (Fin.castSucc_ne_last i)
  have hqmj : Q (Fin.last m) (Fin.castSucc j) ≤ 0 :=
    hIrr.1.2.1 _ _ (Fin.castSucc_ne_last j).symm
  have hprod_nn : 0 ≤ Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) /
      Q (Fin.last m) (Fin.last m) :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos hqim hqmj) (le_of_lt hpiv)
  constructor
  · intro hadj
    have hlt : oneStepKron Q i j < 0 := hadj.2.1
    unfold oneStepKron at hlt
    by_cases h1 : Q (Fin.castSucc i) (Fin.castSucc j) < 0
    · exact Or.inl ⟨hne_ij, h1, by rw [hSym]; exact h1⟩
    · have h1eq : Q (Fin.castSucc i) (Fin.castSucc j) = 0 := le_antisymm hqij (not_lt.mp h1)
      have hdiv_pos : 0 < Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) /
          Q (Fin.last m) (Fin.last m) := by linarith
      have hmul_pos : 0 < Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) := by
        rwa [div_pos_iff_of_pos_right hpiv] at hdiv_pos
      have him_lt : Q (Fin.castSucc i) (Fin.last m) < 0 := by
        refine lt_of_le_of_ne hqim fun h0 => ?_
        rw [h0, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
      have hmj_lt : Q (Fin.last m) (Fin.castSucc j) < 0 := by
        refine lt_of_le_of_ne hqmj fun h0 => ?_
        rw [h0, mul_zero] at hmul_pos; exact lt_irrefl 0 hmul_pos
      exact Or.inr ⟨⟨Fin.castSucc_ne_last i, him_lt, by rw [hSym]; exact him_lt⟩,
        ⟨(Fin.castSucc_ne_last j).symm, hmj_lt, by rw [hSym]; exact hmj_lt⟩⟩
  · intro h
    refine ⟨hij, ?_, ?_⟩
    · unfold oneStepKron
      rcases h with h1 | ⟨h1, h2⟩
      · linarith [h1.2.1]
      · have hmul_pos : 0 < Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) :=
          mul_pos_of_neg_of_neg h1.2.1 h2.2.1
        have hdiv_pos : 0 < Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) /
            Q (Fin.last m) (Fin.last m) := div_pos hmul_pos hpiv
        linarith
    · rw [h1s]
      unfold oneStepKron
      rcases h with h1 | ⟨h1, h2⟩
      · linarith [h1.2.1]
      · have hmul_pos : 0 < Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) :=
          mul_pos_of_neg_of_neg h1.2.1 h2.2.1
        have hdiv_pos : 0 < Q (Fin.castSucc i) (Fin.last m) * Q (Fin.last m) (Fin.castSucc j) /
            Q (Fin.last m) (Fin.last m) := div_pos hmul_pos hpiv
        linarith

theorem walk_shortcut_last {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (P : Fin m → Prop) :
    ∀ (L : ℕ) (a b : Fin (m + 1)) (i j : Fin m)
      (_ha : a = Fin.castSucc i) (_hb : b = Fin.castSucc j)
      (w : (graphOf Q).Walk a b),
      w.length ≤ L →
      (∀ v ∈ w.support, v = Fin.last m ∨ ∃ u : Fin m, v = Fin.castSucc u ∧ P u) →
      ∃ w' : (graphOf (oneStepKron Q)).Walk i j, ∀ u ∈ w'.support, P u := by
  intro L
  induction L with
  | zero =>
    intro a b i j ha hb w hlen hsupp
    cases w with
    | nil =>
      have hij : i = j := Fin.castSucc_injective m (ha.symm.trans hb)
      subst hij
      have hi : P i := by
        rcases hsupp a (by simp) with hlast | ⟨u, hu, hPu⟩
        · exact absurd (ha.symm.trans hlast) (Fin.castSucc_ne_last i)
        · rwa [Fin.castSucc_injective m (ha.symm.trans hu)]
      exact ⟨SimpleGraph.Walk.nil, fun u hu => by simp at hu; rwa [hu]⟩
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro a b i j ha hb w hlen hsupp
    have hPi : P i := by
      rcases hsupp a (by simp) with hlast | ⟨u, hu, hPu⟩
      · exact absurd (ha.symm.trans hlast) (Fin.castSucc_ne_last i)
      · rwa [Fin.castSucc_injective m (ha.symm.trans hu)]
    cases w with
    | nil =>
      have hij : i = j := Fin.castSucc_injective m (ha.symm.trans hb)
      subst hij
      exact ⟨SimpleGraph.Walk.nil, fun u hu => by simp at hu; rwa [hu]⟩
    | @cons _ v _ hadj w1 =>
      by_cases hv : v = Fin.last m
      · cases w1 with
        | nil =>
          exact absurd (hv.symm.trans hb) (Fin.castSucc_ne_last j).symm
        | @cons _ u _ hadj2 w2 =>
          have hu_ne : u ≠ Fin.last m := fun hu => hadj2.1 (hv.trans hu.symm)
          obtain ⟨u', hu'⟩ := Fin.exists_castSucc_eq.mpr hu_ne
          have hlen2 : w2.length ≤ L := by simp at hlen; omega
          have hsupp2 : ∀ x ∈ w2.support, x = Fin.last m ∨ ∃ t : Fin m, x = Fin.castSucc t ∧ P t :=
            fun x hx => hsupp x (by simp [hx])
          obtain ⟨w2', hw2'⟩ := ih u b u' j hu'.symm hb w2 hlen2 hsupp2
          by_cases hiu : i = u'
          · subst hiu; exact ⟨w2', hw2'⟩
          · have hadj_im : (graphOf Q).Adj (Fin.castSucc i) (Fin.last m) := by
              rwa [← ha, ← hv]
            have hadj_mu : (graphOf Q).Adj (Fin.last m) (Fin.castSucc u') := by
              rwa [← hv, hu']
            have hadj' : (graphOf (oneStepKron Q)).Adj i u' :=
              (oneStepKron_adj_iff hm Q hIrr i u' hiu).mpr (Or.inr ⟨hadj_im, hadj_mu⟩)
            refine ⟨SimpleGraph.Walk.cons hadj' w2', fun x hx => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hPi
            · exact hw2' x hx
      · obtain ⟨v', hv'⟩ := Fin.exists_castSucc_eq.mpr hv
        have hlen1 : w1.length ≤ L := by simp at hlen; omega
        have hsupp1 : ∀ x ∈ w1.support, x = Fin.last m ∨ ∃ t : Fin m, x = Fin.castSucc t ∧ P t :=
          fun x hx => hsupp x (by simp [hx])
        obtain ⟨w1', hw1'⟩ := ih v b v' j hv'.symm hb w1 hlen1 hsupp1
        have hadj_iv : (graphOf Q).Adj (Fin.castSucc i) (Fin.castSucc v') := by
          rwa [← ha, hv']
        have hiv : i ≠ v' := fun h => hadj_iv.1 (by rw [h])
        have hadj' : (graphOf (oneStepKron Q)).Adj i v' :=
          (oneStepKron_adj_iff hm Q hIrr i v' hiv).mpr (Or.inl hadj_iv)
        refine ⟨SimpleGraph.Walk.cons hadj' w1', fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hPi
        · exact hw1' x hx
theorem oneStepKron_irreducible {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    IsIrreducibleLaplacian (oneStepKron Q) := by
  have hLoopy : IsLoopyLaplacian (oneStepKron Q) := by
    rw [oneStepKron_eq_kronRed hm Q hIrr]
    exact kronRed_isLoopyLaplacian (Nat.le_succ m) hm Q hIrr
  refine ⟨hLoopy, ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine SimpleGraph.Connected.mk fun i j => ?_
  exact (hIrr.2 (Fin.castSucc i) (Fin.castSucc j)).elim fun w => by
    obtain ⟨w', _⟩ := walk_shortcut_last hm Q hIrr (fun _ => True) w.length _ _ i j rfl rfl w le_rfl
      (fun v _ => Fin.lastCases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl, trivial⟩) v)
    exact ⟨w'⟩
theorem kronRed_unique_char {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (S : Matrix (Fin k) (Fin k) ℝ)
    (hchar : ∀ x : Fin k → ℝ, ∃ y : Fin (n - k) → ℝ,
      (blockBA h Q).mulVec x + (blockBB h Q).mulVec y = 0 ∧
      (blockAA h Q).mulVec x + (blockAB h Q).mulVec y = S.mulVec x) :
    S = kronRed h Q := by
  have hUnit := blockBB_det_isUnit h hk Q hIrr
  have hvec : ∀ x : Fin k → ℝ, S.mulVec x = (kronRed h Q).mulVec x := by
    intro x
    obtain ⟨y, hy1, hy2⟩ := hchar x
    have hy : y = -((blockBB h Q)⁻¹ * blockBA h Q).mulVec x := by
      have h1 : (blockBB h Q).mulVec y = -((blockBA h Q).mulVec x) :=
        eq_neg_of_add_eq_zero_right hy1
      have h2 := congrArg (blockBB h Q)⁻¹.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h2
      exact h2
    rw [← hy2, hy, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    unfold kronRed
    rw [Matrix.sub_mulVec, sub_eq_add_neg]
  ext i j
  have hx := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hx
theorem kronRed_oneStep_quotient {k m : ℕ} (h : k ≤ m) (hk : 0 < k)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    kronRed (Nat.le_succ_of_le h) Q = kronRed h (oneStepKron Q) := by
  have hm : 0 < m := lt_of_lt_of_le hk h
  have hpiv : Q (Fin.last m) (Fin.last m) ≠ 0 := ne_of_gt (oneStepKron_pivot_pos hm Q hIrr)
  have h1Irr := oneStepKron_irreducible hm Q hIrr
  have hUnit := blockBB_det_isUnit (Nat.le_succ_of_le h) hk Q hIrr
  apply kronRed_unique_char h hk (oneStepKron Q) h1Irr (kronRed (Nat.le_succ_of_le h) Q)
  intro x
  let yFull : Fin (m + 1 - k) → ℝ :=
    -((blockBB (Nat.le_succ_of_le h) Q)⁻¹ * blockBA (Nat.le_succ_of_le h) Q).mulVec x
  have hFullB : (blockBA (Nat.le_succ_of_le h) Q).mulVec x +
      (blockBB (Nat.le_succ_of_le h) Q).mulVec yFull = 0 := by
    dsimp [yFull]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mul, add_neg_cancel]
  have hFullA : (blockAA (Nat.le_succ_of_le h) Q).mulVec x +
      (blockAB (Nat.le_succ_of_le h) Q).mulVec yFull =
      (kronRed (Nat.le_succ_of_le h) Q).mulVec x := by
    dsimp [yFull]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    unfold kronRed
    rw [Matrix.sub_mulVec, sub_eq_add_neg]
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  let e : Fin ((m - k) + 1) ≃ Fin (m + 1 - k) := Fin.castOrderIso hsub.symm |>.toEquiv
  let y : Fin (m - k) → ℝ := fun j => yFull (e (Fin.castSucc j))
  let yL : ℝ := yFull (e (Fin.last (m - k)))
  have hEmbCast : ∀ j : Fin (m - k),
      interiorEmbed (Nat.le_succ_of_le h) (e (Fin.castSucc j)) =
        Fin.castSucc (interiorEmbed h j) := fun j => by
    ext; simp [interiorEmbed, e]
  have hEmbLast : interiorEmbed (Nat.le_succ_of_le h) (e (Fin.last (m - k))) = Fin.last m := by
    ext; simp [interiorEmbed, e]; omega
  have hBdry : ∀ i : Fin k,
      boundaryEmbed (Nat.le_succ_of_le h) i = Fin.castSucc (boundaryEmbed h i) := fun i => by
    ext; rfl
  have hLastEq :
      (∑ j : Fin k, Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) * x j) +
      (∑ j : Fin (m - k), Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) * y j) +
      Q (Fin.last m) (Fin.last m) * yL = 0 := by
    have h0 := congrFun hFullB (e (Fin.last (m - k)))
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, blockBA, blockBB,
      Matrix.submatrix_apply] at h0
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fin.sum_univ_castSucc] at h0
    simp_rw [hEmbLast, hBdry, hEmbCast] at h0
    linarith
  have hyL : yL =
      -((∑ j : Fin k, Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) * x j) +
        (∑ j : Fin (m - k), Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) * y j)) /
        Q (Fin.last m) (Fin.last m) := by
    field_simp [hpiv]
    linarith
  refine ⟨y, ?_, ?_⟩
  · funext i
    have h0 := congrFun hFullB (e (Fin.castSucc i))
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, blockBA, blockBB,
      Matrix.submatrix_apply] at h0
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fin.sum_univ_castSucc] at h0
    simp_rw [hEmbCast, hBdry, hEmbLast] at h0
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, blockBA, blockBB,
      Matrix.submatrix_apply, oneStepKron]
    have hterm1 : ∑ j : Fin k,
        (Q (Fin.castSucc (interiorEmbed h i)) (Fin.castSucc (boundaryEmbed h j)) -
          Q (Fin.castSucc (interiorEmbed h i)) (Fin.last m) *
            Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) /
              Q (Fin.last m) (Fin.last m)) * x j =
        (∑ j : Fin k, Q (Fin.castSucc (interiorEmbed h i)) (Fin.castSucc (boundaryEmbed h j)) * x j) -
        (Q (Fin.castSucc (interiorEmbed h i)) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          (∑ j : Fin k, Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) * x j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm2 : ∑ j : Fin (m - k),
        (Q (Fin.castSucc (interiorEmbed h i)) (Fin.castSucc (interiorEmbed h j)) -
          Q (Fin.castSucc (interiorEmbed h i)) (Fin.last m) *
            Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) /
              Q (Fin.last m) (Fin.last m)) * y j =
        (∑ j : Fin (m - k), Q (Fin.castSucc (interiorEmbed h i)) (Fin.castSucc (interiorEmbed h j)) * y j) -
        (Q (Fin.castSucc (interiorEmbed h i)) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          (∑ j : Fin (m - k), Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) * y j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hterm1, hterm2]
    have hsubst : Q (Fin.castSucc (interiorEmbed h i)) (Fin.last m) * yL =
        -(Q (Fin.castSucc (interiorEmbed h i)) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          ((∑ j : Fin k, Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) * x j) +
           (∑ j : Fin (m - k), Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) * y j)) := by
      rw [hyL]; ring
    linarith
  · funext i
    have h0 := congrFun hFullA i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, blockAA, blockAB,
      Matrix.submatrix_apply] at h0
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fin.sum_univ_castSucc] at h0
    simp_rw [hEmbCast, hBdry, hEmbLast] at h0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, blockAA, blockAB,
      Matrix.submatrix_apply, oneStepKron]
    have hterm1 : ∑ j : Fin k,
        (Q (Fin.castSucc (boundaryEmbed h i)) (Fin.castSucc (boundaryEmbed h j)) -
          Q (Fin.castSucc (boundaryEmbed h i)) (Fin.last m) *
            Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) /
              Q (Fin.last m) (Fin.last m)) * x j =
        (∑ j : Fin k, Q (Fin.castSucc (boundaryEmbed h i)) (Fin.castSucc (boundaryEmbed h j)) * x j) -
        (Q (Fin.castSucc (boundaryEmbed h i)) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          (∑ j : Fin k, Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) * x j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm2 : ∑ j : Fin (m - k),
        (Q (Fin.castSucc (boundaryEmbed h i)) (Fin.castSucc (interiorEmbed h j)) -
          Q (Fin.castSucc (boundaryEmbed h i)) (Fin.last m) *
            Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) /
              Q (Fin.last m) (Fin.last m)) * y j =
        (∑ j : Fin (m - k), Q (Fin.castSucc (boundaryEmbed h i)) (Fin.castSucc (interiorEmbed h j)) * y j) -
        (Q (Fin.castSucc (boundaryEmbed h i)) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          (∑ j : Fin (m - k), Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) * y j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hterm1, hterm2]
    have hsubst : Q (Fin.castSucc (boundaryEmbed h i)) (Fin.last m) * yL =
        -(Q (Fin.castSucc (boundaryEmbed h i)) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          ((∑ j : Fin k, Q (Fin.last m) (Fin.castSucc (boundaryEmbed h j)) * x j) +
           (∑ j : Fin (m - k), Q (Fin.last m) (Fin.castSucc (interiorEmbed h j)) * y j)) := by
      rw [hyL]; ring
    linarith

theorem isIrreducibleLaplacian_submatrix {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (M : Matrix m₂ m₂ ℝ) (e : m₁ ≃ m₂)
    (hM : IsIrreducibleLaplacian M) : IsIrreducibleLaplacian (M.submatrix e e) := by
  refine ⟨isLoopyLaplacian_submatrix M e hM.1, ?_⟩
  have : Nonempty m₁ := ⟨e.symm hM.2.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun i j => ?_
  have hmap : (graphOf M).Reachable (e i) (e j) →
      (graphOf (M.submatrix e e)).Reachable (e.symm (e i)) (e.symm (e j)) := by
    intro hr
    exact hr.elim fun w =>
      ⟨w.map ⟨e.symm, fun {a b} hab => by
        refine ⟨fun h => hab.1 (e.symm.injective h), ?_, ?_⟩
        · simpa using hab.2.1
        · simpa using hab.2.2⟩⟩
  simpa using hmap (hM.2 (e i) (e j))

theorem oneStepKron_submatrix_cast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Q : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) :
    (oneStepKron Q).submatrix (Fin.cast h.symm) (Fin.cast h.symm) =
      oneStepKron (Q.submatrix (Fin.cast (congrArg (· + 1) h.symm))
        (Fin.cast (congrArg (· + 1) h.symm))) := by
  subst h; ext i j; rfl

theorem iterKron_oneStep : ∀ (ℓ m : ℕ) (hℓ : ℓ ≤ m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
    iterKron (ℓ + 1) Q =
      (iterKron ℓ (oneStepKron Q)).submatrix
        (Fin.cast (show m + 1 - (ℓ + 1) = m - ℓ by omega))
        (Fin.cast (show m + 1 - (ℓ + 1) = m - ℓ by omega)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro m _ Q
    have hstep : iterKron 1 Q =
        oneStepKron (Q.submatrix (Fin.cast (by omega)) (Fin.cast (by omega))) := by
      simp [iterKron]
    rw [hstep]
    ext i j; rfl
  | succ ℓ ih =>
    intro m hℓ Q
    have hlt1 : ℓ + 1 < m + 1 := by omega
    have hlt2 : ℓ < m := by omega
    have hL : iterKron (ℓ + 2) Q =
        oneStepKron ((iterKron (ℓ + 1) Q).submatrix
          (Fin.cast (show (m + 1 - (ℓ + 2)) + 1 = m + 1 - (ℓ + 1) by omega))
          (Fin.cast (show (m + 1 - (ℓ + 2)) + 1 = m + 1 - (ℓ + 1) by omega))) := by
      simp [iterKron, hlt1]
    have hR : iterKron (ℓ + 1) (oneStepKron Q) =
        oneStepKron ((iterKron ℓ (oneStepKron Q)).submatrix
          (Fin.cast (show (m - (ℓ + 1)) + 1 = m - ℓ by omega))
          (Fin.cast (show (m - (ℓ + 1)) + 1 = m - ℓ by omega))) := by
      simp [iterKron, hlt2]
    rw [hL, hR, ih m (by omega) Q]
    ext i j
    simp only [oneStepKron, Matrix.submatrix_apply]
    have hci' : Fin.cast (show m + 1 - (ℓ + 1) = m - ℓ by omega)
          (Fin.cast (show (m + 1 - (ℓ + 2)) + 1 = m + 1 - (ℓ + 1) by omega) i.castSucc) =
        Fin.cast (show (m - (ℓ + 1)) + 1 = m - ℓ by omega)
          (Fin.cast (show m + 1 - (ℓ + 2) = m - (ℓ + 1) by omega) i).castSucc := by
      ext; simp
    have hcj' : Fin.cast (show m + 1 - (ℓ + 1) = m - ℓ by omega)
          (Fin.cast (show (m + 1 - (ℓ + 2)) + 1 = m + 1 - (ℓ + 1) by omega) j.castSucc) =
        Fin.cast (show (m - (ℓ + 1)) + 1 = m - ℓ by omega)
          (Fin.cast (show m + 1 - (ℓ + 2) = m - (ℓ + 1) by omega) j).castSucc := by
      ext; simp
    have hcl' : Fin.cast (show m + 1 - (ℓ + 1) = m - ℓ by omega)
          (Fin.cast (show (m + 1 - (ℓ + 2)) + 1 = m + 1 - (ℓ + 1) by omega)
            (Fin.last (m + 1 - (ℓ + 2)))) =
        Fin.cast (show (m - (ℓ + 1)) + 1 = m - ℓ by omega) (Fin.last (m - (ℓ + 1))) := by
      ext; simp
    rw [hci', hcj', hcl']

theorem kronRed_cast {k₁ k₂ n : ℕ} (heq : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (kronRed h₂ Q).submatrix (Fin.cast heq) (Fin.cast heq) = kronRed h₁ Q := by
  subst heq; ext i j; rfl

theorem iterKron_eq_kronRed : ∀ (ℓ n : ℕ) (_hℓ : ℓ < n)
    (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    iterKron ℓ Q = kronRed (Nat.sub_le n ℓ) Q := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n _ Q _
    ext i j
    have hzero : (blockAB (Nat.sub_le n 0) Q * (blockBB (Nat.sub_le n 0) Q)⁻¹ *
        blockBA (Nat.sub_le n 0) Q) i j = 0 := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      exact absurd x.isLt (by omega)
    simp [iterKron, kronRed, blockAA, boundaryEmbed, hzero]
  | succ ℓ ih =>
    intro n hℓ Q hIrr
    cases n with
    | zero => omega
    | succ m =>
      have hm : 0 < m := by omega
      have hpos : 0 < m - ℓ := by omega
      have h1Irr := oneStepKron_irreducible hm Q hIrr
      rw [iterKron_oneStep ℓ m (by omega) Q, ih m (by omega) (oneStepKron Q) h1Irr]
      rw [← kronRed_oneStep_quotient (Nat.sub_le m ℓ) hpos Q hIrr]
      exact kronRed_cast (show m + 1 - (ℓ + 1) = m - ℓ by omega)
        (Nat.sub_le (m + 1) (ℓ + 1)) (Nat.le_succ_of_le (Nat.sub_le m ℓ)) Q
theorem iterKron_irreducible : ∀ (ℓ n : ℕ) (_hℓ : ℓ < n)
    (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    IsIrreducibleLaplacian (iterKron ℓ Q) := by
  intro ℓ
  induction ℓ with
  | zero => intro n _ Q hIrr; exact hIrr
  | succ ℓ ih =>
    intro n hℓ Q hIrr
    have hlt : ℓ < n := by omega
    have hpos : 0 < n - (ℓ + 1) := by omega
    have hstep : iterKron (ℓ + 1) Q =
        oneStepKron ((iterKron ℓ Q).submatrix
          (Fin.cast (show (n - (ℓ + 1)) + 1 = n - ℓ by omega))
          (Fin.cast (show (n - (ℓ + 1)) + 1 = n - ℓ by omega))) := by
      simp [iterKron, hlt]
    rw [hstep]
    let e : Fin ((n - (ℓ + 1)) + 1) ≃ Fin (n - ℓ) :=
      (Fin.castOrderIso (show (n - (ℓ + 1)) + 1 = n - ℓ by omega)).toEquiv
    exact oneStepKron_irreducible hpos _ (isIrreducibleLaplacian_submatrix _ e (ih n hlt Q hIrr))
theorem iterKron_isLoopless : ∀ (ℓ n : ℕ) (_hℓ : ℓ < n)
    (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q → IsLooplessLaplacian Q →
    IsLooplessLaplacian (iterKron ℓ Q) := by
  intro ℓ n hℓ Q hIrr hLL
  rw [iterKron_eq_kronRed ℓ n hℓ Q hIrr]
  exact kronRed_isLooplessLaplacian (Nat.sub_le n ℓ) (by omega) Q hIrr hLL
theorem iterKron_isStrictlyLoopy : ∀ (ℓ n : ℕ) (_hℓ : ℓ < n)
    (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q → IsStrictlyLoopyLaplacian Q →
    IsStrictlyLoopyLaplacian (iterKron ℓ Q) := by
  intro ℓ n hℓ Q hIrr hSL
  rw [iterKron_eq_kronRed ℓ n hℓ Q hIrr]
  exact kronRed_isStrictlyLoopyLaplacian (Nat.sub_le n ℓ) (by omega) Q hIrr hSL
theorem iterKron_step_eq {n : ℕ} (ℓ : ℕ) (hℓ : ℓ < n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    iterKron (ℓ + 1) Q =
      oneStepKron ((iterKron ℓ Q).submatrix (Fin.cast (by omega)) (Fin.cast (by omega))) := by
  simp [iterKron, hℓ]
theorem oneStepKron_rowSum {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hpiv : 0 < Q (Fin.last m) (Fin.last m)) (i : Fin m) :
    (∑ j : Fin m, oneStepKron Q i j = adjOf (oneStepKron Q) i i) ∧
    (adjOf Q (Fin.last m) (Fin.last m) = 0 →
      adjOf (oneStepKron Q) i i = adjOf Q (Fin.castSucc i) (Fin.castSucc i)) ∧
    (0 < adjOf Q (Fin.last m) (Fin.last m) →
      adjOf (oneStepKron Q) i i =
        adjOf Q (Fin.castSucc i) (Fin.castSucc i) +
          adjOf Q (Fin.castSucc i) (Fin.last m) *
            (1 - looplessOf Q (Fin.last m) (Fin.last m) /
              (looplessOf Q (Fin.last m) (Fin.last m) + adjOf Q (Fin.last m) (Fin.last m)))) := by
  have h1 : ∑ j : Fin m, oneStepKron Q i j = adjOf (oneStepKron Q) i i := by
    simp [adjOf]
  have hQmm : looplessOf Q (Fin.last m) (Fin.last m) + adjOf Q (Fin.last m) (Fin.last m) =
      Q (Fin.last m) (Fin.last m) := by
    simp [looplessOf, adjOf, Matrix.diagonal]
  have hSumLast : ∑ j : Fin m, Q (Fin.last m) (Fin.castSucc j) =
      -looplessOf Q (Fin.last m) (Fin.last m) := by
    have hrow : ∑ j : Fin (m + 1), Q (Fin.last m) j = adjOf Q (Fin.last m) (Fin.last m) := by
      simp [adjOf]
    rw [Fin.sum_univ_castSucc] at hrow
    linarith
  have hSumRow : ∑ j : Fin m, Q (Fin.castSucc i) (Fin.castSucc j) =
      adjOf Q (Fin.castSucc i) (Fin.castSucc i) + adjOf Q (Fin.castSucc i) (Fin.last m) := by
    have hrow : ∑ j : Fin (m + 1), Q (Fin.castSucc i) j =
        adjOf Q (Fin.castSucc i) (Fin.castSucc i) := by
      simp [adjOf]
    rw [Fin.sum_univ_castSucc] at hrow
    have hne : Fin.castSucc i ≠ Fin.last m := Fin.castSucc_ne_last i
    have hAim : adjOf Q (Fin.castSucc i) (Fin.last m) = -Q (Fin.castSucc i) (Fin.last m) := by
      simp [adjOf, hne]
    linarith
  have hFormula : adjOf (oneStepKron Q) i i =
      adjOf Q (Fin.castSucc i) (Fin.castSucc i) +
        adjOf Q (Fin.castSucc i) (Fin.last m) *
          (1 - looplessOf Q (Fin.last m) (Fin.last m) / Q (Fin.last m) (Fin.last m)) := by
    rw [← h1]
    simp only [oneStepKron, Finset.sum_sub_distrib]
    have hfac : ∑ j : Fin m, Q (Fin.castSucc i) (Fin.last m) *
        Q (Fin.last m) (Fin.castSucc j) / Q (Fin.last m) (Fin.last m) =
        (Q (Fin.castSucc i) (Fin.last m) / Q (Fin.last m) (Fin.last m)) *
          ∑ j : Fin m, Q (Fin.last m) (Fin.castSucc j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, hSumRow, hSumLast]
    have hne : Fin.castSucc i ≠ Fin.last m := Fin.castSucc_ne_last i
    have hAim : adjOf Q (Fin.castSucc i) (Fin.last m) = -Q (Fin.castSucc i) (Fin.last m) := by
      simp [adjOf, hne]
    rw [hAim]
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro h0
    rw [hFormula]
    have hL : looplessOf Q (Fin.last m) (Fin.last m) = Q (Fin.last m) (Fin.last m) := by linarith
    rw [hL, div_self (ne_of_gt hpiv)]
    ring
  · intro _
    rw [hFormula, hQmm]

/-! ### Theorem 3.4: Topological Properties of Kron Reduction -/

theorem exists_path_via_iff_walk_via {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : V → Prop} {u v : V} :
    (∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, P x) ↔
      (∃ w : G.Walk u v, ∀ x ∈ w.support, P x) := by
  constructor
  · rintro ⟨p, _, hp⟩; exact ⟨p, hp⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.toPath.val, w.toPath.property,
      fun x hx => hw x (SimpleGraph.Walk.support_toPath_subset_support w hx)⟩

theorem adj_of_walk_support_two {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (w : G.Walk a b) (hw : ∀ x ∈ w.support, x = a ∨ x = b) :
    G.Adj a b := by
  cases w with
  | nil => exact absurd rfl hab
  | @cons _ c _ hadj _ =>
    rcases hw c (by simp) with rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact hadj

theorem walk_ne_decompose {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (w : G.Walk a b) :
    ∃ (u : V) (h : G.Adj a u) (w' : G.Walk u b), w = SimpleGraph.Walk.cons h w' := by
  cases w with
  | nil => exact absurd rfl hab
  | cons h w' => exact ⟨_, h, w', rfl⟩

theorem walk_expand_last {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (P : Fin m → Prop) {i j : Fin m}
    (w : (graphOf (oneStepKron Q)).Walk i j) (hw : ∀ u ∈ w.support, P u) :
    ∃ w' : (graphOf Q).Walk (Fin.castSucc i) (Fin.castSucc j),
      ∀ v ∈ w'.support, v = Fin.last m ∨ ∃ u : Fin m, v = Fin.castSucc u ∧ P u := by
  induction w with
  | nil =>
    refine ⟨SimpleGraph.Walk.nil, fun v hv => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact Or.inr ⟨_, hv, hw _ (by simp)⟩
  | @cons a b c hadj w1 ih =>
    have hPa : P a := hw a (by simp)
    obtain ⟨w1', hw1'⟩ := ih (fun u hu => hw u (by simp [hu]))
    rcases (oneStepKron_adj_iff hm Q hIrr a b hadj.1).mp hadj with hdir | ⟨h1, h2⟩
    · refine ⟨SimpleGraph.Walk.cons hdir w1', fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact Or.inr ⟨a, rfl, hPa⟩
      · exact hw1' v hv
    · refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w1'), fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact Or.inr ⟨a, rfl, hPa⟩
      · exact Or.inl rfl
      · exact hw1' v hv

theorem kronRed_adj_iff_walk : ∀ (d n k : ℕ) (h : k ≤ n) (_hd : n - k = d) (_hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (_hIrr : IsIrreducibleLaplacian Q)
    (i j : Fin k) (_hij : i ≠ j),
    (graphOf (kronRed h Q)).Adj i j ↔
      ∃ w : (graphOf Q).Walk (boundaryEmbed h i) (boundaryEmbed h j),
        ∀ v ∈ w.support, v = boundaryEmbed h i ∨ v = boundaryEmbed h j ∨ k ≤ v.val := by
  intro d
  induction d with
  | zero =>
    intro n k h hd _ Q _ i j hij
    have hkn : k = n := by omega
    subst hkn
    have hkr : kronRed h Q = Q := by
      ext a b
      have hzero : (blockAB h Q * (blockBB h Q)⁻¹ * blockBA h Q) a b = 0 := by
        simp only [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro x _; exact absurd x.isLt (by omega)
      simp [kronRed, blockAA, boundaryEmbed, hzero]
    have hbi : boundaryEmbed h i = i := by ext; rfl
    have hbj : boundaryEmbed h j = j := by ext; rfl
    rw [hkr, hbi, hbj]
    constructor
    · intro hadj
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro ⟨w, hw⟩
      apply adj_of_walk_support_two hij w
      intro v hv
      rcases hw v hv with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h3 (not_le.mpr v.isLt)
  | succ d ih =>
    intro n k h hd hk Q hIrr i j hij
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      have hm : 0 < m := lt_of_lt_of_le hk hkm
      have h1Irr := oneStepKron_irreducible hm Q hIrr
      have hq := kronRed_oneStep_quotient hkm hk Q hIrr
      have hbi : boundaryEmbed h i = Fin.castSucc (boundaryEmbed hkm i) := by ext; rfl
      have hbj : boundaryEmbed h j = Fin.castSucc (boundaryEmbed hkm j) := by ext; rfl
      have hkr_eq : kronRed h Q = kronRed hkm (oneStepKron Q) := hq
      rw [hkr_eq, ih m k hkm (by omega) hk (oneStepKron Q) h1Irr i j hij, hbi, hbj]
      let P : Fin m → Prop := fun u =>
        u = boundaryEmbed hkm i ∨ u = boundaryEmbed hkm j ∨ k ≤ u.val
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨w', hw'⟩ := walk_expand_last hm Q hIrr P w hw
        refine ⟨w', fun v hv => ?_⟩
        rcases hw' v hv with rfl | ⟨u, rfl, hPu⟩
        · exact Or.inr (Or.inr (by simp [hkm]))
        · rcases hPu with rfl | rfl | hge
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hge)
      · rintro ⟨w, hw⟩
        apply walk_shortcut_last hm Q hIrr P w.length _ _ _ _ rfl rfl w le_rfl
        intro v
        refine Fin.lastCases (fun _ => Or.inl rfl) (fun u hv => Or.inr ⟨u, rfl, ?_⟩) v
        rcases hw (Fin.castSucc u) hv with h1 | h2 | h3
        · exact Or.inl (Fin.castSucc_injective m h1)
        · exact Or.inr (Or.inl (Fin.castSucc_injective m h2))
        · exact Or.inr (Or.inr h3)

theorem oneStepKron_selfLoop_iff {m : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hIrr : IsIrreducibleLaplacian Q) (i : Fin m) :
    0 < adjOf (oneStepKron Q) i i ↔
      0 < adjOf Q (Fin.castSucc i) (Fin.castSucc i) ∨
        ((graphOf Q).Adj (Fin.castSucc i) (Fin.last m) ∧
          0 < adjOf Q (Fin.last m) (Fin.last m)) := by
  have hpiv : 0 < Q (Fin.last m) (Fin.last m) := oneStepKron_pivot_pos hm Q hIrr
  have ⟨_, h0case, hposcase⟩ := oneStepKron_rowSum Q hpiv i
  have hAnn_nn : 0 ≤ adjOf Q (Fin.last m) (Fin.last m) := by
    simpa [adjOf] using hIrr.1.2.2 (Fin.last m)
  have hAii_nn : 0 ≤ adjOf Q (Fin.castSucc i) (Fin.castSucc i) := by
    simpa [adjOf] using hIrr.1.2.2 (Fin.castSucc i)
  have hAim_nn : 0 ≤ adjOf Q (Fin.castSucc i) (Fin.last m) := by
    simp only [adjOf, Fin.castSucc_ne_last, ↓reduceIte]
    exact neg_nonneg.mpr (hIrr.1.2.1 _ _ (Fin.castSucc_ne_last i))
  have hSym : ∀ a b, Q b a = Q a b := fun a b => congrFun (congrFun hIrr.1.1 a) b
  have hAdj_iff : (graphOf Q).Adj (Fin.castSucc i) (Fin.last m) ↔
      0 < adjOf Q (Fin.castSucc i) (Fin.last m) := by
    simp only [graphOf, adjOf, Fin.castSucc_ne_last, ↓reduceIte]
    constructor
    · intro h; linarith [h.2.1]
    · intro h; exact ⟨Fin.castSucc_ne_last i, by linarith, by rw [hSym]; linarith⟩
  rw [hAdj_iff]
  rcases eq_or_lt_of_le hAnn_nn with hAnn0 | hAnnPos
  · rw [h0case hAnn0.symm]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, h⟩)
      · exact h
      · linarith
  · rw [hposcase hAnnPos]
    have hLmm_nn : 0 ≤ looplessOf Q (Fin.last m) (Fin.last m) := by
      have hsum : ∑ j : Fin m, Q (Fin.last m) (Fin.castSucc j) =
          -looplessOf Q (Fin.last m) (Fin.last m) := by
        have hrow : ∑ j : Fin (m + 1), Q (Fin.last m) j = ∑ j : Fin (m + 1), Q (Fin.last m) j := rfl
        conv_lhs at hrow => rw [Fin.sum_univ_castSucc]
        simp only [looplessOf, Matrix.sub_apply, Matrix.diagonal_apply_eq]
        linarith
      have hle : ∑ j : Fin m, Q (Fin.last m) (Fin.castSucc j) ≤ 0 :=
        Finset.sum_nonpos fun j _ => hIrr.1.2.1 _ _ (Fin.castSucc_ne_last j).symm
      linarith
    have hden : 0 < looplessOf Q (Fin.last m) (Fin.last m) + adjOf Q (Fin.last m) (Fin.last m) := by
      linarith
    have hcoeff : 0 < 1 - looplessOf Q (Fin.last m) (Fin.last m) /
        (looplessOf Q (Fin.last m) (Fin.last m) + adjOf Q (Fin.last m) (Fin.last m)) := by
      have hlt : looplessOf Q (Fin.last m) (Fin.last m) /
          (looplessOf Q (Fin.last m) (Fin.last m) + adjOf Q (Fin.last m) (Fin.last m)) < 1 := by
        rw [div_lt_one hden]; linarith
      linarith
    constructor
    · intro h
      by_cases hAii : 0 < adjOf Q (Fin.castSucc i) (Fin.castSucc i)
      · exact Or.inl hAii
      · have hAii0 : adjOf Q (Fin.castSucc i) (Fin.castSucc i) = 0 :=
          le_antisymm (not_lt.mp hAii) hAii_nn
        rw [hAii0, zero_add] at h
        have hAim : 0 < adjOf Q (Fin.castSucc i) (Fin.last m) := by
          refine lt_of_le_of_ne hAim_nn fun h0 => ?_
          rw [← h0, zero_mul] at h; exact lt_irrefl 0 h
        exact Or.inr ⟨hAim, hAnnPos⟩
    · rintro (hAii | ⟨hAim, _⟩)
      · linarith [mul_nonneg hAim_nn (le_of_lt hcoeff)]
      · linarith [mul_pos hAim hcoeff]

theorem kronRed_selfLoop_iff_walk : ∀ (d n k : ℕ) (h : k ≤ n) (_hd : n - k = d) (_hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (_hIrr : IsIrreducibleLaplacian Q) (i : Fin k),
    0 < adjOf (kronRed h Q) i i ↔
      0 < adjOf Q (boundaryEmbed h i) (boundaryEmbed h i) ∨
        ∃ j : Fin (n - k), 0 < adjOf Q (interiorEmbed h j) (interiorEmbed h j) ∧
          ∃ w : (graphOf Q).Walk (boundaryEmbed h i) (interiorEmbed h j),
            ∀ v ∈ w.support, v = boundaryEmbed h i ∨ k ≤ v.val := by
  intro d
  induction d with
  | zero =>
    intro n k h hd _ Q _ i
    have hkn : k = n := by omega
    subst hkn
    have hkr : kronRed h Q = Q := by
      ext a b
      have hzero : (blockAB h Q * (blockBB h Q)⁻¹ * blockBA h Q) a b = 0 := by
        simp only [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro x _; exact absurd x.isLt (by omega)
      simp [kronRed, blockAA, boundaryEmbed, hzero]
    have hbi : boundaryEmbed h i = i := by ext; rfl
    rw [hkr, hbi]
    constructor
    · intro hp; exact Or.inl hp
    · rintro (hp | ⟨j, _⟩)
      · exact hp
      · exact absurd j.isLt (by omega)
  | succ d ih =>
    intro n k h hd hk Q hIrr i
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      have hm : 0 < m := lt_of_lt_of_le hk hkm
      have h1Irr := oneStepKron_irreducible hm Q hIrr
      have hq := kronRed_oneStep_quotient hkm hk Q hIrr
      have hbi : boundaryEmbed h i = Fin.castSucc (boundaryEmbed hkm i) := by ext; rfl
      rw [hq, ih m k hkm (by omega) hk (oneStepKron Q) h1Irr i, hbi]
      let P : Fin m → Prop := fun u => u = boundaryEmbed hkm i ∨ k ≤ u.val
      constructor
      · intro hLHS
        rcases hLHS with h1 | ⟨j, hjSL, w, hw⟩
        · rcases (oneStepKron_selfLoop_iff hm Q hIrr (boundaryEmbed hkm i)).mp h1 with hSLi | ⟨hadj, hSLm⟩
          · exact Or.inl hSLi
          · refine Or.inr ⟨⟨m - k, by omega⟩, ?_, ?_⟩
            · have hemb : interiorEmbed h ⟨m - k, by omega⟩ = Fin.last m := by
                ext; simp [interiorEmbed]; omega
              rw [hemb]; exact hSLm
            · have hemb : interiorEmbed h ⟨m - k, by omega⟩ = Fin.last m := by
                ext; simp [interiorEmbed]; omega
              rw [hemb]
              refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun v hv => ?_⟩
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (by simp [hkm])
        · obtain ⟨w', hw'⟩ := walk_expand_last hm Q hIrr P w hw
          have hsupp : ∀ v ∈ w'.support, v = Fin.castSucc (boundaryEmbed hkm i) ∨ k ≤ v.val := by
            intro v hv
            rcases hw' v hv with rfl | ⟨u, rfl, hPu⟩
            · exact Or.inr (by simp [hkm])
            · rcases hPu with rfl | hge
              · exact Or.inl rfl
              · exact Or.inr hge
          rcases (oneStepKron_selfLoop_iff hm Q hIrr (interiorEmbed hkm j)).mp hjSL with hSLj | ⟨hadj, hSLm⟩
          · refine Or.inr ⟨⟨j.val, by omega⟩, ?_, ?_⟩
            · have hemb : interiorEmbed h ⟨j.val, by omega⟩ = Fin.castSucc (interiorEmbed hkm j) := by
                ext; rfl
              rw [hemb]; exact hSLj
            · have hemb : interiorEmbed h ⟨j.val, by omega⟩ = Fin.castSucc (interiorEmbed hkm j) := by
                ext; rfl
              rw [hemb]; exact ⟨w', hsupp⟩
          · refine Or.inr ⟨⟨m - k, by omega⟩, ?_, ?_⟩
            · have hemb : interiorEmbed h ⟨m - k, by omega⟩ = Fin.last m := by
                ext; simp [interiorEmbed]; omega
              rw [hemb]; exact hSLm
            · have hemb : interiorEmbed h ⟨m - k, by omega⟩ = Fin.last m := by
                ext; simp [interiorEmbed]; omega
              rw [hemb]
              refine ⟨w'.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun v hv => ?_⟩
              rw [SimpleGraph.Walk.mem_support_append_iff] at hv
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with hv1 | rfl | rfl
              · exact hsupp v hv1
              · exact Or.inr (by simp [interiorEmbed])
              · exact Or.inr (by simp [hkm])
      · rintro (hSLi | ⟨j, hjSL, w, hw⟩)
        · exact Or.inl ((oneStepKron_selfLoop_iff hm Q hIrr (boundaryEmbed hkm i)).mpr (Or.inl hSLi))
        · by_cases hlast : interiorEmbed h j = Fin.last m
          · have hSLm : 0 < adjOf Q (Fin.last m) (Fin.last m) := hlast ▸ hjSL
            let w0 : (graphOf Q).Walk (Fin.castSucc (boundaryEmbed hkm i)) (Fin.last m) :=
              w.copy rfl hlast
            have hw0 : ∀ v ∈ w0.support, v = Fin.castSucc (boundaryEmbed hkm i) ∨ k ≤ v.val := by
              intro v hv; exact hw v (by simpa [w0] using hv)
            obtain ⟨u, hadj_mu, w_rest, hrev⟩ :=
              walk_ne_decompose (Fin.castSucc_ne_last (boundaryEmbed hkm i)).symm w0.reverse
            have hu_ne : u ≠ Fin.last m := hadj_mu.1.symm
            obtain ⟨u', hu'⟩ := Fin.exists_castSucc_eq.mpr hu_ne
            have hu_mem : u ∈ w0.support := by
              have : u ∈ w0.reverse.support := by rw [hrev]; simp
              simpa [SimpleGraph.Walk.support_reverse] using this
            have hu_cond := hw0 u hu_mem
            have hadj_um : (graphOf Q).Adj (Fin.castSucc u') (Fin.last m) := by
              rw [hu']; exact hadj_mu.symm
            have hu'SL : 0 < adjOf (oneStepKron Q) u' u' :=
              (oneStepKron_selfLoop_iff hm Q hIrr u').mpr (Or.inr ⟨hadj_um, hSLm⟩)
            rcases hu_cond with hu_i | hu_k
            · have heq : u' = boundaryEmbed hkm i := Fin.castSucc_injective m (hu'.trans hu_i)
              subst heq; exact Or.inl hu'SL
            · have hu'_ge : k ≤ u'.val := by rw [← Fin.val_castSucc u', hu']; exact hu_k
              let j' : Fin (m - k) := ⟨u'.val - k, by omega⟩
              have hj'_eq : interiorEmbed hkm j' = u' := by ext; simp [interiorEmbed, j']; omega
              have hw_sub : ∀ x ∈ w_rest.reverse.support,
                  x = Fin.last m ∨ ∃ t : Fin m, x = Fin.castSucc t ∧ P t := by
                intro x
                refine Fin.lastCases (fun _ => Or.inl rfl) (fun t hx => Or.inr ⟨t, rfl, ?_⟩) x
                have hx_w : Fin.castSucc t ∈ w0.support := by
                  have hx1 : Fin.castSucc t ∈ w_rest.support := by
                    simpa [SimpleGraph.Walk.support_reverse] using hx
                  have hx2 : Fin.castSucc t ∈ w0.reverse.support := by rw [hrev]; simp [hx1]
                  simpa [SimpleGraph.Walk.support_reverse] using hx2
                rcases hw0 (Fin.castSucc t) hx_w with h1 | h2
                · exact Or.inl (Fin.castSucc_injective m h1)
                · exact Or.inr h2
              obtain ⟨w', hw'⟩ := walk_shortcut_last hm Q hIrr P w_rest.reverse.length _ _
                (boundaryEmbed hkm i) u' rfl hu'.symm w_rest.reverse le_rfl hw_sub
              refine Or.inr ⟨j', by rwa [hj'_eq], w'.copy rfl hj'_eq.symm, fun v hv => ?_⟩
              exact hw' v (by simpa using hv)
          · obtain ⟨u', hu'⟩ := Fin.exists_castSucc_eq.mpr hlast
            have hu'_ge : k ≤ u'.val := by
              have : u'.val = (interiorEmbed h j).val := by rw [← Fin.val_castSucc u', hu']
              simp only [interiorEmbed] at this; omega
            let j' : Fin (m - k) := ⟨u'.val - k, by omega⟩
            have hj'_eq : interiorEmbed hkm j' = u' := by ext; simp [interiorEmbed, j']; omega
            have hu'SL : 0 < adjOf (oneStepKron Q) u' u' :=
              (oneStepKron_selfLoop_iff hm Q hIrr u').mpr (Or.inl (by rwa [hu']))
            have hw_sub : ∀ x ∈ w.support,
                x = Fin.last m ∨ ∃ t : Fin m, x = Fin.castSucc t ∧ P t := by
              intro x
              refine Fin.lastCases (fun _ => Or.inl rfl) (fun t hx => Or.inr ⟨t, rfl, ?_⟩) x
              rcases hw (Fin.castSucc t) hx with h1 | h2
              · exact Or.inl (Fin.castSucc_injective m h1)
              · exact Or.inr h2
            obtain ⟨w', hw'⟩ := walk_shortcut_last hm Q hIrr P w.length _ _
              (boundaryEmbed hkm i) u' rfl hu'.symm w le_rfl hw_sub
            refine Or.inr ⟨j', by rwa [hj'_eq], w'.copy rfl hj'_eq.symm, fun v hv => ?_⟩
            exact hw' v (by simpa using hv)

theorem kronRed_selfLoop_iff_aug {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) (i : Fin k) :
    0 < adjOf (kronRed h Q) i i ↔
      ∃ p : (graphOf (augmentedLaplacian Q)).Walk (Fin.castSucc (boundaryEmbed h i)) (Fin.last n),
        p.IsPath ∧
        ∀ v ∈ p.support, v = Fin.castSucc (boundaryEmbed h i) ∨ v = Fin.last n ∨
          ∃ j : Fin (n - k), v = Fin.castSucc (interiorEmbed h j) := by
  rw [exists_path_via_iff_walk_via, kronRed_selfLoop_iff_walk (n - k) n k h rfl hk Q hIrr i]
  have hAdjAug : ∀ u : Fin n,
      (graphOf (augmentedLaplacian Q)).Adj (Fin.castSucc u) (Fin.last n) ↔ 0 < adjOf Q u u := by
    intro u
    simp only [graphOf, augmentedLaplacian_castSucc_last, augmentedLaplacian_last_castSucc]
    constructor
    · intro h'; linarith [h'.2.1]
    · intro h'; exact ⟨Fin.castSucc_ne_last u, by linarith, by linarith⟩
  have hLift : ∀ u v : Fin n, (graphOf Q).Adj u v →
      (graphOf (augmentedLaplacian Q)).Adj (Fin.castSucc u) (Fin.castSucc v) := fun u v hadj =>
    ⟨fun heq => hadj.1 (Fin.castSucc_injective n heq),
      by simpa [augmentedLaplacian] using hadj.2.1,
      by simpa [augmentedLaplacian] using hadj.2.2⟩
  constructor
  · rintro (hSLi | ⟨j, hjSL, w, hw⟩)
    · refine ⟨SimpleGraph.Walk.cons ((hAdjAug _).mpr hSLi) SimpleGraph.Walk.nil, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · let wMap : (graphOf (augmentedLaplacian Q)).Walk
          (Fin.castSucc (boundaryEmbed h i)) (Fin.castSucc (interiorEmbed h j)) :=
        w.map ⟨Fin.castSucc, fun {a b} hab => hLift a b hab⟩
      refine ⟨wMap.append (SimpleGraph.Walk.cons ((hAdjAug _).mpr hjSL) SimpleGraph.Walk.nil),
        fun v hv => ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff] at hv
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv1 | rfl | rfl
      · rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1
        obtain ⟨u, hu, rfl⟩ := hv1
        rcases hw u hu with rfl | hge
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨⟨u.val - k, by omega⟩, by ext; simp [interiorEmbed]; omega⟩)
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · exact Or.inr (Or.inl rfl)
  · rintro ⟨w, hw⟩
    let hpath := w.toPath
    have hp_supp : ∀ v ∈ hpath.val.support,
        v = Fin.castSucc (boundaryEmbed h i) ∨ v = Fin.last n ∨
          ∃ j : Fin (n - k), v = Fin.castSucc (interiorEmbed h j) :=
      fun v hv => hw v (SimpleGraph.Walk.support_toPath_subset_support w hv)
    have hnodup : hpath.val.support.Nodup := hpath.property.support_nodup
    obtain ⟨u, hadj_lu, w_rest, hrev⟩ :=
      walk_ne_decompose (Fin.castSucc_ne_last (boundaryEmbed h i)).symm hpath.val.reverse
    have hu_ne : u ≠ Fin.last n := hadj_lu.1.symm
    obtain ⟨u', hu'⟩ := Fin.exists_castSucc_eq.mpr hu_ne
    have hu'_SL : 0 < adjOf Q u' u' := (hAdjAug u').mp (by rw [hu']; exact hadj_lu.symm)
    have hu_mem : u ∈ hpath.val.support := by
      have : u ∈ hpath.val.reverse.support := by rw [hrev]; simp
      simp [SimpleGraph.Walk.support_reverse] at this
      exact this
    have hrest_no_last : ∀ x ∈ w_rest.reverse.support, x ≠ Fin.last n := by
      intro x hx heq
      subst heq
      have hnd : hpath.val.reverse.support.Nodup := by
        simp [SimpleGraph.Walk.support_reverse, hnodup]
      rw [hrev, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (by simpa [SimpleGraph.Walk.support_reverse] using hx)
    rcases hp_supp u hu_mem with hu_i | hu_l | ⟨j, hj⟩
    · have heq : u' = boundaryEmbed h i := Fin.castSucc_injective n (hu'.trans hu_i)
      subst heq; exact Or.inl hu'_SL
    · exact absurd hu_l hu_ne
    · have heq : u' = interiorEmbed h j := Fin.castSucc_injective n (hu'.trans hj)
      subst heq
      have hback : ∀ (a b : Fin (n + 1)) (a' b' : Fin n)
          (_ : a = Fin.castSucc a') (_ : b = Fin.castSucc b')
          (p : (graphOf (augmentedLaplacian Q)).Walk a b),
          (∀ x ∈ p.support, x ≠ Fin.last n) →
          (∀ x ∈ p.support, x = Fin.castSucc (boundaryEmbed h i) ∨ x = Fin.last n ∨
            ∃ r : Fin (n - k), x = Fin.castSucc (interiorEmbed h r)) →
          ∃ q : (graphOf Q).Walk a' b',
            ∀ v ∈ q.support, v = boundaryEmbed h i ∨ k ≤ v.val := by
        intro a b a' b' ha hb p
        induction p generalizing a' with
        | nil =>
          intro _ hp
          have hab' : a' = b' := Fin.castSucc_injective n (ha.symm.trans hb)
          subst hab'
          refine ⟨SimpleGraph.Walk.nil, fun v hv => ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
          subst hv
          rcases hp _ (SimpleGraph.Walk.start_mem_support _) with h1 | h2 | ⟨r, hr⟩
          · exact Or.inl (Fin.castSucc_injective n (ha.symm.trans h1))
          · exact absurd (ha.symm.trans h2) (Fin.castSucc_ne_last _)
          · have hvr : v = interiorEmbed h r := Fin.castSucc_injective n (ha.symm.trans hr)
            rw [hvr]; exact Or.inr (by simp [interiorEmbed])
        | @cons x y z hxy p1 ihp =>
          intro hno hp
          have hy_ne : y ≠ Fin.last n := hno y (by simp)
          obtain ⟨y', hy'⟩ := Fin.exists_castSucc_eq.mpr hy_ne
          obtain ⟨q1, hq1⟩ := ihp y' hy'.symm hb
            (fun t ht => hno t (by simp [ht])) (fun t ht => hp t (by simp [ht]))
          have hxy' : (graphOf Q).Adj a' y' := by
            have h' : (graphOf (augmentedLaplacian Q)).Adj (Fin.castSucc a') (Fin.castSucc y') := by
              rwa [← ha, hy']
            refine ⟨fun heq => h'.1 (by rw [heq]), ?_, ?_⟩
            · simpa [augmentedLaplacian] using h'.2.1
            · simpa [augmentedLaplacian] using h'.2.2
          refine ⟨SimpleGraph.Walk.cons hxy' q1, fun v hv => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · rcases hp x (by simp) with h1 | h2 | ⟨r, hr⟩
            · exact Or.inl (Fin.castSucc_injective n (ha.symm.trans h1))
            · exact absurd (ha.symm.trans h2) (Fin.castSucc_ne_last _)
            · have hvr : v = interiorEmbed h r := Fin.castSucc_injective n (ha.symm.trans hr)
              rw [hvr]; exact Or.inr (by simp [interiorEmbed])
          · exact hq1 v hv
      have hrest_supp : ∀ x ∈ w_rest.reverse.support,
          x = Fin.castSucc (boundaryEmbed h i) ∨ x = Fin.last n ∨
            ∃ r : Fin (n - k), x = Fin.castSucc (interiorEmbed h r) := by
        intro x hx
        have hx1 : x ∈ w_rest.support := by simpa [SimpleGraph.Walk.support_reverse] using hx
        have hx2 : x ∈ hpath.val.reverse.support := by rw [hrev]; simp [hx1]
        exact hp_supp x (by simpa [SimpleGraph.Walk.support_reverse] using hx2)
      obtain ⟨q, hq⟩ := hback _ _ (boundaryEmbed h i) (interiorEmbed h j) rfl hj w_rest.reverse
        hrest_no_last hrest_supp
      exact Or.inr ⟨j, hu'_SL, q, hq⟩

/-! ### Theorem 3.7: Algebraic Properties of Kron Reduction -/

theorem smGeneralReal {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (hA : IsUnit A.det) (hAB : IsUnit (A + B).det) :
    (A + B)⁻¹ = A⁻¹ - A⁻¹ * (1 + B * A⁻¹)⁻¹ * B * A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hQ' : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul (A + B) hAB
  have hC : 1 + B * A⁻¹ = (A + B) * A⁻¹ := by rw [Matrix.add_mul, hAA]
  have h1 : (A * (A + B)⁻¹) * (1 + B * A⁻¹) = 1 := by
    have e : (A * (A + B)⁻¹) * (1 + B * A⁻¹) = A * ((A + B)⁻¹ * ((A + B) * A⁻¹)) := by
      rw [hC, Matrix.mul_assoc]
    rw [e, Matrix.nonsing_inv_mul_cancel_left (A + B) A⁻¹ hAB, hAA]
  have hCinv : (1 + B * A⁻¹)⁻¹ = A * (A + B)⁻¹ := Matrix.inv_eq_left_inv h1
  have h2 : A⁻¹ * (A * (A + B)⁻¹) = (A + B)⁻¹ :=
    Matrix.nonsing_inv_mul_cancel_left A (A + B)⁻¹ hA
  have h3 : (A + B)⁻¹ * (1 + B * A⁻¹) = A⁻¹ := by
    rw [hC, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have h4 : (A + B)⁻¹ + (A + B)⁻¹ * B * A⁻¹ = A⁻¹ := by
    have hh := h3
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc] at hh
    exact hh
  rw [hCinv, h2, eq_sub_iff_add_eq]
  exact h4

theorem looplessOf_isLoopless {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hQ : IsLoopyLaplacian Q) :
    IsLooplessLaplacian (looplessOf Q) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j
    simp only [looplessOf, Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte, sub_zero]
      exact congrFun (congrFun hQ.1 i) j
  · intro i j hij
    simp only [looplessOf, Matrix.sub_apply, Matrix.diagonal_apply, hij, ↓reduceIte, sub_zero]
    exact hQ.2.1 i j hij
  · intro i
    have hrow : ∑ j : m, looplessOf Q i j = 0 := by
      simp [looplessOf, Finset.sum_sub_distrib, Matrix.diagonal_apply]
    rw [hrow]
  · intro i
    simp [looplessOf, Finset.sum_sub_distrib, Matrix.diagonal_apply]

theorem looplessOf_graph_eq {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) :
    graphOf (looplessOf Q) = graphOf Q := by
  ext i j
  simp only [graphOf, looplessOf, Matrix.sub_apply, Matrix.diagonal_apply]
  constructor
  · rintro ⟨hij, h1, h2⟩
    simp only [hij, Ne.symm hij, ↓reduceIte, sub_zero] at h1 h2
    exact ⟨hij, h1, h2⟩
  · rintro ⟨hij, h1, h2⟩
    simp only [hij, Ne.symm hij, ↓reduceIte, sub_zero]
    exact ⟨hij, h1, h2⟩

theorem looplessOf_irreducible {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    IsIrreducibleLaplacian (looplessOf Q) :=
  ⟨(looplessOf_isLoopless Q hIrr.1).1, by rw [looplessOf_graph_eq]; exact hIrr.2⟩

theorem kronRed_irreducible {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    IsIrreducibleLaplacian (kronRed h Q) := by
  have h1 := iterKron_eq_kronRed (n - k) n (by omega) Q hIrr
  have h2 := iterKron_irreducible (n - k) n (by omega) Q hIrr
  rw [h1] at h2
  have hcast := kronRed_cast (show k = n - (n - k) by omega) h (Nat.sub_le n (n - k)) Q
  rw [← hcast]
  exact isIrreducibleLaplacian_submatrix _ (Fin.castOrderIso (by omega)).toEquiv h2

theorem kronRed_le_blockAA {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    ∀ i j : Fin k, kronRed h Q i j ≤ blockAA h Q i j := by
  intro i j
  rw [kronRed_eq_submatrix_schurComp h hk Q hIrr]
  exact schurComp_le_subMat Q hIrr (initFinset h) (initFinset_nonempty h hk)
    (boundaryEquiv h i) (boundaryEquiv h j)

theorem adjOf_kronRed_ge_blockAA {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    ∀ i j : Fin k, adjOf (kronRed h Q) i j ≥ blockAA h (adjOf Q) i j := by
  intro i j
  by_cases hij : i = j
  · subst hij
    have hrow := kronRed_rowSum h hk Q hIrr i
    have hnn : ∀ m : Fin (n - k), 0 ≤ kronAc h Q i m * (∑ r : Fin n, Q (interiorEmbed h m) r) := by
      intro m
      have hac : 0 ≤ kronAc h Q i m := by
        rw [kronAc_eq_submatrix_acMat h hk Q hIrr]
        exact acMat_nonneg Q hIrr (initFinset h) (initFinset_nonempty h hk)
          (boundaryEquiv h i) (interiorEquiv h m)
      exact mul_nonneg hac (hIrr.1.2.2 _)
    have hsum_nn : 0 ≤ ∑ m : Fin (n - k), kronAc h Q i m * (∑ r : Fin n, Q (interiorEmbed h m) r) :=
      Finset.sum_nonneg fun m _ => hnn m
    simp only [adjOf, ↓reduceIte, blockAA, Matrix.submatrix_apply]
    linarith
  · have hne : boundaryEmbed h i ≠ boundaryEmbed h j := by
      intro heq; apply hij; exact Fin.ext (by simpa [boundaryEmbed] using congrArg Fin.val heq)
    have hle := kronRed_le_blockAA h hk Q hIrr i j
    simp only [adjOf, hij, hne, ↓reduceIte, blockAA, Matrix.submatrix_apply] at hle ⊢
    linarith

theorem kronRed_selfLoop_decomp {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    let L := looplessOf Q
    let Dα := Matrix.diagonal (fun i : Fin k => adjOf Q (boundaryEmbed h i) (boundaryEmbed h i))
    let Dβ := Matrix.diagonal (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j))
    let S := kronAc h L * (1 + Dβ * (blockBB h L)⁻¹)⁻¹ * Dβ * (kronAc h L).transpose
    kronRed h Q = kronRed h L + Dα + S ∧
    S = kronAc h L * Dβ * (kronAc h Q).transpose ∧
    S.IsSymm ∧
    (∀ i j : Fin k, 0 ≤ S i j) := by
  intro L Dα Dβ S
  have hLIrr := looplessOf_irreducible Q hIrr
  have hQUnit := blockBB_det_isUnit h hk Q hIrr
  have hLUnit := blockBB_det_isUnit h hk L hLIrr
  have hQeq : Q = L + Matrix.diagonal (fun i : Fin n => adjOf Q i i) := by
    ext i j
    simp [L, looplessOf, adjOf, Matrix.diagonal]
  have hAA : blockAA h Q = blockAA h L + Dα := by
    ext i j
    simp only [blockAA, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Dα]
    rw [congrFun (congrFun hQeq (boundaryEmbed h i)) (boundaryEmbed h j)]
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : boundaryEmbed h i ≠ boundaryEmbed h j := fun heq =>
        hij (Fin.ext (by simpa [boundaryEmbed] using congrArg Fin.val heq))
      simp [hij, hne]
  have hAB : blockAB h Q = blockAB h L := by
    ext i j
    have hne : boundaryEmbed h i ≠ interiorEmbed h j := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [boundaryEmbed, interiorEmbed] at hv; omega
    simp only [blockAB, Matrix.submatrix_apply]
    rw [congrFun (congrFun hQeq (boundaryEmbed h i)) (interiorEmbed h j)]
    simp [hne]
  have hBA : blockBA h Q = blockBA h L := by
    ext i j
    have hne : interiorEmbed h i ≠ boundaryEmbed h j := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [boundaryEmbed, interiorEmbed] at hv; omega
    simp only [blockBA, Matrix.submatrix_apply]
    rw [congrFun (congrFun hQeq (interiorEmbed h i)) (boundaryEmbed h j)]
    simp [hne]
  have hBB : blockBB h Q = blockBB h L + Dβ := by
    ext i j
    simp only [blockBB, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Dβ]
    rw [congrFun (congrFun hQeq (interiorEmbed h i)) (interiorEmbed h j)]
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : interiorEmbed h i ≠ interiorEmbed h j := by
        intro heq; have hv := congrArg Fin.val heq
        simp only [interiorEmbed] at hv; apply hij; exact Fin.ext (by omega)
      simp [hij, hne]
  have hSM : (blockBB h Q)⁻¹ =
      (blockBB h L)⁻¹ - (blockBB h L)⁻¹ * (1 + Dβ * (blockBB h L)⁻¹)⁻¹ * Dβ * (blockBB h L)⁻¹ := by
    rw [hBB]
    exact smGeneralReal (blockBB h L) Dβ hLUnit (hBB ▸ hQUnit)
  have hLBA_trans : (kronAc h L).transpose = -((blockBB h L)⁻¹ * blockBA h L) := by
    have hSymL : (blockBB h L).IsSymm := by
      ext i j; exact congrFun (congrFun hLIrr.1.1 (interiorEmbed h i)) (interiorEmbed h j)
    have hABT : (blockAB h L).transpose = blockBA h L := by
      ext i j; exact congrFun (congrFun hLIrr.1.1 (interiorEmbed h i)) (boundaryEmbed h j)
    unfold kronAc
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSymL, hABT]
  have hQBA_trans : (kronAc h Q).transpose = -((blockBB h Q)⁻¹ * blockBA h Q) := by
    have hSymQ : (blockBB h Q).IsSymm := by
      ext i j; exact congrFun (congrFun hIrr.1.1 (interiorEmbed h i)) (interiorEmbed h j)
    have hABT : (blockAB h Q).transpose = blockBA h Q := by
      ext i j; exact congrFun (congrFun hIrr.1.1 (interiorEmbed h i)) (boundaryEmbed h j)
    unfold kronAc
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSymQ, hABT]
  have hDecomp : kronRed h Q = kronRed h L + Dα + S := by
    unfold kronRed
    rw [hAA, hAB, hBA, hSM]
    have hS_eq : S = blockAB h L *
        ((blockBB h L)⁻¹ * (1 + Dβ * (blockBB h L)⁻¹)⁻¹ * Dβ * (blockBB h L)⁻¹) * blockBA h L := by
      dsimp only [S]
      rw [hLBA_trans]
      unfold kronAc
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hS_eq]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hInvDiff : (blockBB h L)⁻¹ - (blockBB h Q)⁻¹ = (blockBB h L)⁻¹ * Dβ * (blockBB h Q)⁻¹ := by
    have h1 : (blockBB h L)⁻¹ * (blockBB h Q - blockBB h L) * (blockBB h Q)⁻¹ =
        (blockBB h L)⁻¹ - (blockBB h Q)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQUnit,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hLUnit, Matrix.one_mul]
    have hsub : blockBB h Q - blockBB h L = Dβ := by rw [hBB, add_sub_cancel_left]
    rw [hsub] at h1
    exact h1.symm
  have hS_alt : S = kronAc h L * Dβ * (kronAc h Q).transpose := by
    have hS1 : S = kronRed h Q - kronRed h L - Dα := by
      rw [hDecomp]; abel
    rw [hS1]
    unfold kronRed
    rw [hAA, hAB, hBA]
    have h2 : blockAA h L + Dα - blockAB h L * (blockBB h Q)⁻¹ * blockBA h L -
        (blockAA h L - blockAB h L * (blockBB h L)⁻¹ * blockBA h L) - Dα =
        blockAB h L * ((blockBB h L)⁻¹ - (blockBB h Q)⁻¹) * blockBA h L := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h2, hInvDiff, hQBA_trans, hBA]
    unfold kronAc
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hS_symm : S.IsSymm := by
    have h1 : S = kronRed h Q - kronRed h L - Dα := by rw [hDecomp]; abel
    rw [h1]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_sub, Matrix.transpose_sub,
      (kronRed_isLoopyLaplacian h hk Q hIrr).1,
      (kronRed_isLoopyLaplacian h hk L hLIrr).1,
      Matrix.diagonal_transpose]
  have hS_nn : ∀ i j : Fin k, 0 ≤ S i j := by
    intro i j
    rw [hS_alt]
    have hLac : ∀ a b, 0 ≤ kronAc h L a b := fun a b => by
      rw [kronAc_eq_submatrix_acMat h hk L hLIrr]
      exact acMat_nonneg L hLIrr (initFinset h) (initFinset_nonempty h hk) _ _
    have hQac : ∀ a b, 0 ≤ kronAc h Q a b := fun a b => by
      rw [kronAc_eq_submatrix_acMat h hk Q hIrr]
      exact acMat_nonneg Q hIrr (initFinset h) (initFinset_nonempty h hk) _ _
    rw [Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro m _
    simp only [Dβ, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact mul_nonneg (mul_nonneg (hLac i m) (by simpa [adjOf] using hIrr.1.2.2 (interiorEmbed h m)))
      (hQac j m)
  exact ⟨hDecomp, hS_alt, hS_symm, hS_nn⟩

theorem kronRed_selfLoop_S_pos {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hIntConn : (graphOf (blockBB h Q)).Connected)
    (hBdryAdj : ∀ i : Fin k, ∃ j : Fin (n - k),
      (graphOf Q).Adj (boundaryEmbed h i) (interiorEmbed h j))
    (hIntSL : ∃ j : Fin (n - k), 0 < adjOf Q (interiorEmbed h j) (interiorEmbed h j)) :
    let L := looplessOf Q
    let Dβ := Matrix.diagonal (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j))
    let S := kronAc h L * (1 + Dβ * (blockBB h L)⁻¹)⁻¹ * Dβ * (kronAc h L).transpose
    (∀ i j : Fin k, 0 < S i j) ∧ (∀ i : Fin k, ∀ j : Fin (n - k), 0 < kronAc h Q i j) := by
  intro L Dβ S
  have hLIrr := looplessOf_irreducible Q hIrr
  have hQac_pos : ∀ i : Fin k, ∀ j : Fin (n - k), 0 < kronAc h Q i j := by
    intro i j
    rw [kronAc_eq_submatrix_acMat h hk Q hIrr]
    apply acMat_pos Q hIrr (initFinset h) (initFinset_nonempty h hk)
    · have heq : subMat Q (initFinset h)ᶜ (initFinset h)ᶜ =
          (blockBB h Q).submatrix (interiorEquiv h).symm (interiorEquiv h).symm := by
        ext a b
        simp only [subMat, blockBB, Matrix.submatrix_apply]
        have ha : interiorEmbed h ((interiorEquiv h).symm a) = a.val :=
          congrArg Subtype.val ((interiorEquiv h).apply_symm_apply a)
        have hb : interiorEmbed h ((interiorEquiv h).symm b) = b.val :=
          congrArg Subtype.val ((interiorEquiv h).apply_symm_apply b)
        rw [ha, hb]
      rw [heq]
      have : Nonempty {i : Fin n // i ∈ (initFinset h)ᶜ} :=
        ⟨interiorEquiv h hIntConn.nonempty.some⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hr := hIntConn ((interiorEquiv h).symm a) ((interiorEquiv h).symm b)
      exact hr.elim fun w =>
        ⟨(w.map ⟨interiorEquiv h, fun {u v} huv => by
          refine ⟨fun heq => huv.1 ((interiorEquiv h).injective heq), ?_, ?_⟩
          · simpa using huv.2.1
          · simpa using huv.2.2⟩).copy ((interiorEquiv h).apply_symm_apply a)
            ((interiorEquiv h).apply_symm_apply b)⟩
    · intro a
      obtain ⟨j0, hj0⟩ := hBdryAdj ((boundaryEquiv h).symm a)
      refine ⟨interiorEquiv h j0, ?_⟩
      have ha : boundaryEmbed h ((boundaryEquiv h).symm a) = a.val :=
        congrArg Subtype.val ((boundaryEquiv h).apply_symm_apply a)
      rwa [ha] at hj0
  have hLac_pos : ∀ i : Fin k, ∀ j : Fin (n - k), 0 < kronAc h L i j := by
    intro i j
    rw [kronAc_eq_submatrix_acMat h hk L hLIrr]
    apply acMat_pos L hLIrr (initFinset h) (initFinset_nonempty h hk)
    · have hgraph : graphOf (subMat L (initFinset h)ᶜ (initFinset h)ᶜ) =
          graphOf (subMat Q (initFinset h)ᶜ (initFinset h)ᶜ) := by
        ext a b
        have hL := congrFun (congrFun (congrArg SimpleGraph.Adj (looplessOf_graph_eq Q)) a.val) b.val
        simp only [graphOf, subMat, Matrix.submatrix_apply] at hL ⊢
        constructor
        · rintro ⟨hab, h1, h2⟩
          have h' := hL.mp ⟨fun heq => hab (Subtype.ext heq), h1, h2⟩
          exact ⟨hab, h'.2.1, h'.2.2⟩
        · rintro ⟨hab, h1, h2⟩
          have h' := hL.mpr ⟨fun heq => hab (Subtype.ext heq), h1, h2⟩
          exact ⟨hab, h'.2.1, h'.2.2⟩
      rw [hgraph]
      have heq : subMat Q (initFinset h)ᶜ (initFinset h)ᶜ =
          (blockBB h Q).submatrix (interiorEquiv h).symm (interiorEquiv h).symm := by
        ext a b
        simp only [subMat, blockBB, Matrix.submatrix_apply]
        have ha : interiorEmbed h ((interiorEquiv h).symm a) = a.val :=
          congrArg Subtype.val ((interiorEquiv h).apply_symm_apply a)
        have hb : interiorEmbed h ((interiorEquiv h).symm b) = b.val :=
          congrArg Subtype.val ((interiorEquiv h).apply_symm_apply b)
        rw [ha, hb]
      rw [heq]
      have : Nonempty {i : Fin n // i ∈ (initFinset h)ᶜ} :=
        ⟨interiorEquiv h hIntConn.nonempty.some⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hr := hIntConn ((interiorEquiv h).symm a) ((interiorEquiv h).symm b)
      exact hr.elim fun w =>
        ⟨(w.map ⟨interiorEquiv h, fun {u v} huv => by
          refine ⟨fun heq => huv.1 ((interiorEquiv h).injective heq), ?_, ?_⟩
          · simpa using huv.2.1
          · simpa using huv.2.2⟩).copy ((interiorEquiv h).apply_symm_apply a)
            ((interiorEquiv h).apply_symm_apply b)⟩
    · intro a
      obtain ⟨j0, hj0⟩ := hBdryAdj ((boundaryEquiv h).symm a)
      refine ⟨interiorEquiv h j0, ?_⟩
      have ha : boundaryEmbed h ((boundaryEquiv h).symm a) = a.val :=
        congrArg Subtype.val ((boundaryEquiv h).apply_symm_apply a)
      rw [ha] at hj0
      dsimp only [L]
      rw [looplessOf_graph_eq]
      exact hj0
  have ⟨_, hS_alt, _, _⟩ := kronRed_selfLoop_decomp h hk Q hIrr
  refine ⟨fun i j => ?_, hQac_pos⟩
  dsimp only [S, L, Dβ]
  rw [hS_alt]
  obtain ⟨j0, hj0⟩ := hIntSL
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hnn : ∀ m : Fin (n - k),
      0 ≤ kronAc h L i m * adjOf Q (interiorEmbed h m) (interiorEmbed h m) * kronAc h Q j m := by
    intro m
    exact mul_nonneg (mul_nonneg (le_of_lt (hLac_pos i m))
      (by simpa [adjOf] using hIrr.1.2.2 (interiorEmbed h m))) (le_of_lt (hQac_pos j m))
  have hpos0 : 0 < kronAc h L i j0 * adjOf Q (interiorEmbed h j0) (interiorEmbed h j0) *
      kronAc h Q j j0 :=
    mul_pos (mul_pos (hLac_pos i j0) hj0) (hQac_pos j j0)
  calc
    0 < kronAc h L i j0 * adjOf Q (interiorEmbed h j0) (interiorEmbed h j0) * kronAc h Q j j0 := hpos0
    _ ≤ ∑ m : Fin (n - k),
        kronAc h L i m * adjOf Q (interiorEmbed h m) (interiorEmbed h m) * kronAc h Q j m :=
      Finset.single_le_sum (fun m _ => hnn m) (Finset.mem_univ j0)

/-! ### Spectral Theory: Courant-Fischer, Weyl, Cauchy & Schur Interlacing (Lemmas 3.1(2), 3.6, Theorem 3.5) -/

noncomputable def eigAsc {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (r : Fin (Fintype.card m)) : ℝ :=
  hA.eigenvalues₀ r.rev

theorem eigAsc_monotone {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) : Monotone (eigAsc hA) := by
  intro i j hij
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

theorem quadForm_eq_eigenvalues₀_sum {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 m) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) =
      ∑ j : Fin (Fintype.card m), hA.eigenvalues₀ j * ‖(b.repr x).ofLp j‖ ^ 2 := by
  intro hT b
  have hinner : dotProduct (star x.ofLp) (A.mulVec x.ofLp) =
      @inner 𝕜 _ _ x (Matrix.toEuclideanLin A x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner, ← b.repr.inner_map_map x (Matrix.toEuclideanLin A x),
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have heig : (b.repr (Matrix.toEuclideanLin A x)).ofLp j =
      (hA.eigenvalues₀ j : 𝕜) * (b.repr x).ofLp j := by
    exact hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x j
  rw [heig, Pi.star_apply, mul_assoc, RCLike.re_ofReal_mul]
  congr 1
  have hmul : (b.repr x).ofLp j * star ((b.repr x).ofLp j) =
      ((‖(b.repr x).ofLp j‖ : 𝕜) ^ 2) := by
    change (b.repr x).ofLp j * starRingEnd 𝕜 ((b.repr x).ofLp j) = _
    rw [RCLike.mul_conj]
  rw [hmul]
  norm_cast

theorem finrank_map_of_injective {𝕜 : Type*} [DivisionRing 𝕜]
    {U V : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
    (f : U →ₗ[𝕜] V) (hf : Function.Injective f) (W : Submodule 𝕜 U) :
    Module.finrank 𝕜 (W.map f) = Module.finrank 𝕜 W := by
  let g : W →ₗ[𝕜] V := f.comp W.subtype
  have hg : Function.Injective g := hf.comp Subtype.val_injective
  have hrange : LinearMap.range g = W.map f := by
    ext v; simp [g, Submodule.mem_map]
  have e : W ≃ₗ[𝕜] W.map f := (LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hrange)
  exact e.finrank_eq.symm

theorem eig₀_le_of_subspace {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card m)) (t : ℝ)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (hdim : Fintype.card m - k.val ≤ Module.finrank 𝕜 W)
    (hle : ∀ x ∈ W, RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) ≤ t * ‖x‖ ^ 2) :
    hA.eigenvalues₀ k ≤ t := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let s : Finset (Fin (Fintype.card m)) := Finset.univ.filter (fun j => j ≤ k)
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 m) := Submodule.span 𝕜 (b '' (s : Set _))
  have hV_dim : Module.finrank 𝕜 V = k.val + 1 := by
    have hcard : s.card = k.val + 1 := by
      have hs : s = Finset.Iic k := by ext j; simp [s]
      rw [hs, Fin.card_Iic]
    have hli : LinearIndependent 𝕜 (fun j : s => b j.val) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : V = Submodule.span 𝕜 (Set.range (fun j : s => b j.val)) := by
      dsimp only [V]; congr 1; ext x; simp
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  have hinf_pos : 0 < Module.finrank 𝕜 (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
    have hsup : Module.finrank 𝕜 (W ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) ≤ Fintype.card m := by
      calc
        Module.finrank 𝕜 (W ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) ≤
            Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := Submodule.finrank_le _
        _ = Fintype.card m := finrank_euclideanSpace
    omega
  have hne_bot : (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨x, hxWV, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hxW : x ∈ W := hxWV.1
  have hxV : x ∈ V := hxWV.2
  have hrepr_zero : ∀ j : Fin (Fintype.card m), k < j → (b.repr x).ofLp j = 0 := by
    intro j hj
    have hmem : ∀ y ∈ V, (b.repr y).ofLp j = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, hi, rfl⟩
        have hij : j ≠ i := by
          simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ne_of_gt (lt_of_le_of_lt hi hj)
        simp [OrthonormalBasis.repr_self, EuclideanSpace.single, hij]
      · simp
      · intro a c _ _ ha hc; simp [ha, hc]
      · intro r a _ ha; simp [ha]
    exact hmem x hxV
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j : Fin (Fintype.card m), ‖(b.repr x).ofLp j‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hlow : hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤
      RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) := by
    rw [quadForm_eq_eigenvalues₀_sum hA x, hnorm_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hjk : j ≤ k
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hjk) (sq_nonneg _)
    · have hjgt : k < j := lt_of_not_ge hjk
      rw [hrepr_zero j hjgt]; simp
  have hup := hle x hxW
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  nlinarith

theorem le_eig₀_of_subspace {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card m)) (t : ℝ)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (hdim : k.val + 1 ≤ Module.finrank 𝕜 W)
    (hge : ∀ x ∈ W, t * ‖x‖ ^ 2 ≤ RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp))) :
    t ≤ hA.eigenvalues₀ k := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let s : Finset (Fin (Fintype.card m)) := Finset.univ.filter (fun j => k ≤ j)
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 m) := Submodule.span 𝕜 (b '' (s : Set _))
  have hV_dim : Module.finrank 𝕜 V = Fintype.card m - k.val := by
    have hcard : s.card = Fintype.card m - k.val := by
      have hs : s = Finset.Ici k := by ext j; simp [s]
      rw [hs, Fin.card_Ici]
    have hli : LinearIndependent 𝕜 (fun j : s => b j.val) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : V = Submodule.span 𝕜 (Set.range (fun j : s => b j.val)) := by
      dsimp only [V]; congr 1; ext x; simp
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  have hinf_pos : 0 < Module.finrank 𝕜 (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
    have hsup : Module.finrank 𝕜 (W ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) ≤ Fintype.card m := by
      calc
        Module.finrank 𝕜 (W ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) ≤
            Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := Submodule.finrank_le _
        _ = Fintype.card m := finrank_euclideanSpace
    omega
  have hne_bot : (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 m)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨x, hxWV, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hxW : x ∈ W := hxWV.1
  have hxV : x ∈ V := hxWV.2
  have hrepr_zero : ∀ j : Fin (Fintype.card m), j < k → (b.repr x).ofLp j = 0 := by
    intro j hj
    have hmem : ∀ y ∈ V, (b.repr y).ofLp j = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, hi, rfl⟩
        have hij : j ≠ i := by
          simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ne_of_lt (lt_of_lt_of_le hj hi)
        simp [OrthonormalBasis.repr_self, EuclideanSpace.single, hij]
      · simp
      · intro a c _ _ ha hc; simp [ha, hc]
      · intro r a _ ha; simp [ha]
    exact hmem x hxV
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j : Fin (Fintype.card m), ‖(b.repr x).ofLp j‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hup : RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) ≤
      hA.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [quadForm_eq_eigenvalues₀_sum hA x, hnorm_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hkj : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hkj) (sq_nonneg _)
    · have hjlt : j < k := lt_of_not_ge hkj
      rw [hrepr_zero j hjlt]; simp
  have hlow := hge x hxW
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  nlinarith

theorem exists_subspace_eigAsc_le {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (r : Fin (Fintype.card m)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 m),
      Module.finrank 𝕜 W = r.val + 1 ∧
      ∀ x ∈ W, RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) ≤ eigAsc hA r * ‖x‖ ^ 2 := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let s : Finset (Fin (Fintype.card m)) := Finset.univ.filter (fun j => r.rev ≤ j)
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 m) := Submodule.span 𝕜 (b '' (s : Set _))
  have hW_dim : Module.finrank 𝕜 W = r.val + 1 := by
    have hcard : s.card = r.val + 1 := by
      have hs : s = Finset.Ici r.rev := by ext j; simp [s]
      rw [hs, Fin.card_Ici, Fin.val_rev]
      omega
    have hli : LinearIndependent 𝕜 (fun j : s => b j.val) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan : W = Submodule.span 𝕜 (Set.range (fun j : s => b j.val)) := by
      dsimp only [W]; congr 1; ext x; simp
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  refine ⟨W, hW_dim, fun x hxW => ?_⟩
  have hrepr_zero : ∀ j : Fin (Fintype.card m), j < r.rev → (b.repr x).ofLp j = 0 := by
    intro j hj
    have hmem : ∀ y ∈ W, (b.repr y).ofLp j = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, hi, rfl⟩
        have hij : j ≠ i := by
          simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ne_of_lt (lt_of_lt_of_le hj hi)
        simp [OrthonormalBasis.repr_self, EuclideanSpace.single, hij]
      · simp
      · intro a c _ _ ha hc; simp [ha, hc]
      · intro c a _ ha; simp [ha]
    exact hmem x hxW
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j : Fin (Fintype.card m), ‖(b.repr x).ofLp j‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [quadForm_eq_eigenvalues₀_sum hA x, hnorm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hkj : r.rev ≤ j
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hkj) (sq_nonneg _)
  · have hjlt : j < r.rev := lt_of_not_ge hkj
    rw [hrepr_zero j hjlt]; simp

theorem eigAsc_le_of_subspace {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (r : Fin (Fintype.card m)) (t : ℝ)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 m))
    (hdim : r.val + 1 ≤ Module.finrank 𝕜 W)
    (hle : ∀ x ∈ W, RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) ≤ t * ‖x‖ ^ 2) :
    eigAsc hA r ≤ t := by
  apply eig₀_le_of_subspace hA r.rev t W _ hle
  rw [Fin.val_rev]
  omega

theorem eigAsc_mono_of_quad_le {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ x : EuclideanSpace 𝕜 m,
      RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) ≤
        RCLike.re (dotProduct (star x.ofLp) (B.mulVec x.ofLp)))
    (r : Fin (Fintype.card m)) :
    eigAsc hA r ≤ eigAsc hB r := by
  obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hB r
  exact eigAsc_le_of_subspace hA r (eigAsc hB r) W (le_of_eq hdim.symm)
    (fun x hx => le_trans (hle x) (hW x hx))

theorem eigAsc_add_bounds {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (cmin cmax : ℝ)
    (hB_bounds : ∀ x : EuclideanSpace 𝕜 m,
      cmin * ‖x‖ ^ 2 ≤ RCLike.re (dotProduct (star x.ofLp) (B.mulVec x.ofLp)) ∧
        RCLike.re (dotProduct (star x.ofLp) (B.mulVec x.ofLp)) ≤ cmax * ‖x‖ ^ 2)
    (r : Fin (Fintype.card m)) :
    eigAsc hA r + cmin ≤ eigAsc (hA.add hB) r ∧ eigAsc (hA.add hB) r ≤ eigAsc hA r + cmax := by
  have hsplit : ∀ x : EuclideanSpace 𝕜 m,
      RCLike.re (dotProduct (star x.ofLp) ((A + B).mulVec x.ofLp)) =
        RCLike.re (dotProduct (star x.ofLp) (A.mulVec x.ofLp)) +
        RCLike.re (dotProduct (star x.ofLp) (B.mulVec x.ofLp)) := by
    intro x
    rw [Matrix.add_mulVec, dotProduct_add, map_add]
  constructor
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le (hA.add hB) r
    have h1 : eigAsc hA r ≤ eigAsc (hA.add hB) r - cmin := by
      apply eigAsc_le_of_subspace hA r (eigAsc (hA.add hB) r - cmin) W (le_of_eq hdim.symm)
      intro x hx
      have hWx := hW x hx
      rw [hsplit x] at hWx
      linarith [(hB_bounds x).1]
    linarith
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hA r
    apply eigAsc_le_of_subspace (hA.add hB) r (eigAsc hA r + cmax) W (le_of_eq hdim.symm)
    intro x hx
    rw [hsplit x]
    linarith [hW x hx, (hB_bounds x).2]

theorem eigAsc_submatrix_equiv {𝕜 : Type*} [RCLike 𝕜] {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix m₂ m₂ 𝕜} (hA : A.IsHermitian) (e : m₁ ≃ m₂)
    (hAe : (A.submatrix e e).IsHermitian) (r : Fin (Fintype.card m₁)) :
    eigAsc hAe r = eigAsc hA (Fin.cast (Fintype.card_congr e) r) := by
  let φ : EuclideanSpace 𝕜 m₁ →ₗ[𝕜] EuclideanSpace 𝕜 m₂ :=
    { toFun := fun x => WithLp.toLp 2 (fun j => x.ofLp (e.symm j))
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    ext i
    have := congrArg (fun v : EuclideanSpace 𝕜 m₂ => v.ofLp (e i)) hxy
    simpa [φ] using this
  have hφ_norm : ∀ x : EuclideanSpace 𝕜 m₁, ‖φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hφ_quad : ∀ x : EuclideanSpace 𝕜 m₁,
      dotProduct (star (φ x).ofLp) (A.mulVec (φ x).ofLp) =
        dotProduct (star x.ofLp) ((A.submatrix e e).mulVec x.ofLp) := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hφi : (φ x).ofLp (e i) = x.ofLp i := by simp [φ]
    rw [hφi]
    congr 1
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hφj : (φ x).ofLp (e j) = x.ofLp j := by simp [φ]
    rw [hφj]
  let ψ : EuclideanSpace 𝕜 m₂ →ₗ[𝕜] EuclideanSpace 𝕜 m₁ :=
    { toFun := fun y => WithLp.toLp 2 (fun i => y.ofLp (e i))
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    ext j
    have := congrArg (fun v : EuclideanSpace 𝕜 m₁ => v.ofLp (e.symm j)) hxy
    simpa [ψ] using this
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by ext j; simp [φ, ψ]
  apply le_antisymm
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hA (Fin.cast (Fintype.card_congr e) r)
    apply eigAsc_le_of_subspace hAe r _ (W.map ψ)
    · rw [finrank_map_of_injective ψ hψ_inj W, hdim]; simp
    · rintro _ ⟨y, hyW, rfl⟩
      have h1 := hW y hyW
      rw [← hφψ y, hφ_quad, hφ_norm] at h1
      exact h1
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hAe r
    apply eigAsc_le_of_subspace hA (Fin.cast (Fintype.card_congr e) r) _ (W.map φ)
    · rw [finrank_map_of_injective φ hφ_inj W, hdim]; simp
    · rintro _ ⟨x, hxW, rfl⟩
      rw [hφ_quad, hφ_norm]
      exact hW x hxW

def IsHermitianPSD {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m]
    (A : Matrix m m 𝕜) : Prop :=
  A.IsHermitian ∧ ∀ x : m → 𝕜, 0 ≤ RCLike.re (dotProduct (star x) (A.mulVec x))

theorem posSemidef_to_isHermitianPSD {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hPSD : A.PosSemidef) : IsHermitianPSD A := by
  refine ⟨hPSD.isHermitian, fun x => ?_⟩
  simpa using hPSD.dotProduct_mulVec_nonneg x

theorem eigAsc_nonneg_of_isHermitianPSD {𝕜 : Type*} [RCLike 𝕜] {m : Type*}
    [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hPSD : IsHermitianPSD A) (r : Fin (Fintype.card m)) :
    0 ≤ eigAsc hPSD.1 r := by
  exact le_eig₀_of_subspace hPSD.1 r.rev 0 ⊤
    (by rw [finrank_top, finrank_euclideanSpace]; omega)
    (fun x _ => by simp only [zero_mul]; exact hPSD.2 x.ofLp)

theorem eigAsc_pos_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hPD : A.PosDef) (r : Fin (Fintype.card m)) :
    0 < eigAsc hPD.isHermitian r := by
  have hall := hPD.isHermitian.posDef_iff_eigenvalues_pos.mp hPD
  have hmem : eigAsc hPD.isHermitian r ∈ Set.range hPD.isHermitian.eigenvalues := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    refine ⟨e r.rev, ?_⟩
    simp [eigAsc, Matrix.IsHermitian.eigenvalues, e]
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact hall i

theorem cauchy_interlacing {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (β : Finset (Fin n)) (hSub : (subMat A βᶜ βᶜ).IsHermitian)
    (r : Fin (Fintype.card {i : Fin n // i ∈ βᶜ})) :
    eigAsc hA ⟨r.val, by
      have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} ≤ n := by
        rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ _) (by simp)
      simp only [Fintype.card_fin]; omega⟩ ≤ eigAsc hSub r ∧
    eigAsc hSub r ≤ eigAsc hA ⟨r.val + β.card, by
      have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} + β.card = n := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
        have hle : β.card ≤ n := by simpa using Finset.card_le_univ β
        omega
      simp only [Fintype.card_fin]; omega⟩ := by
  let ι : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ} →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    { toFun := fun y => WithLp.toLp 2 (fun i => if hi : i ∈ βᶜ then y.ofLp ⟨i, hi⟩ else 0)
      map_add' := fun y₁ y₂ => by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c y => by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hι_mem : ∀ (y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}) (i : {i : Fin n // i ∈ βᶜ}),
      (ι y).ofLp i.val = y.ofLp i := fun y i => by
    change (if hi : i.val ∈ βᶜ then y.ofLp ⟨i.val, hi⟩ else 0) = y.ofLp i
    split_ifs with h
    · rfl
    · exact absurd i.property h
  have hι_nmem : ∀ (y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}) (i : Fin n),
      i ∉ βᶜ → (ι y).ofLp i = 0 := fun y i hi => by
    change (if h : i ∈ βᶜ then y.ofLp ⟨i, h⟩ else 0) = 0
    split_ifs; rfl
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ hEq
    ext i
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) => v.ofLp i.val) hEq
    rwa [hι_mem, hι_mem] at h1
  have hι_norm : ∀ y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}, ‖ι y‖ ^ 2 = ‖y‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ βᶜ)]
    · rw [← Finset.sum_coe_sort (s := βᶜ) (f := fun i => ‖(ι y).ofLp i‖ ^ 2)]
      exact Finset.sum_congr rfl fun i _ => by rw [hι_mem]
    · intro i _ hi; rw [hι_nmem y i hi]; simp
  have hι_quad : ∀ y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ},
      dotProduct (star (ι y).ofLp) (A.mulVec (ι y).ofLp) =
        dotProduct (star y.ofLp) ((subMat A βᶜ βᶜ).mulVec y.ofLp) := by
    intro y
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, subMat, Matrix.submatrix_apply]
    have hinner : ∀ i : {i : Fin n // i ∈ βᶜ},
        ∑ j : Fin n, A i.val j * (ι y).ofLp j =
          ∑ j : {j : Fin n // j ∈ βᶜ}, A i.val j.val * y.ofLp j := by
      intro i
      rw [← Finset.sum_subset (Finset.subset_univ βᶜ)]
      · rw [← Finset.sum_coe_sort (s := βᶜ) (f := fun j => A i.val j * (ι y).ofLp j)]
        exact Finset.sum_congr rfl fun j _ => by rw [hι_mem]
      · intro j _ hj; rw [hι_nmem y j hj, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ βᶜ)]
    · rw [← Finset.sum_coe_sort (s := βᶜ) (f := fun i => star ((ι y).ofLp i) * ∑ j, A i j * (ι y).ofLp j)]
      exact Finset.sum_congr rfl fun i _ => by rw [hι_mem, hinner]
    · intro i _ hi; rw [hι_nmem y i hi, star_zero, zero_mul]
  constructor
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hSub r
    apply eigAsc_le_of_subspace hA _ (eigAsc hSub r) (W.map ι)
    · rw [finrank_map_of_injective ι hι_inj W, hdim]
    · rintro _ ⟨y, hyW, rfl⟩
      rw [hι_quad, hι_norm]
      exact hW y hyW
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hA ⟨r.val + β.card, by
      have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} + β.card = n := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
        have hle : β.card ≤ n := by simpa using Finset.card_le_univ β
        omega
      simp only [Fintype.card_fin]; omega⟩
    let U : Submodule 𝕜 (EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}) := W.comap ι
    have hU_map : U.map ι = W ⊓ LinearMap.range ι := by
      ext x
      simp only [U, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_range]
      constructor
      · rintro ⟨y, hyW, rfl⟩; exact ⟨hyW, y, rfl⟩
      · rintro ⟨hxW, y, rfl⟩; exact ⟨y, hxW, rfl⟩
    have hU_dim : r.val + 1 ≤ Module.finrank 𝕜 U := by
      have h1 : Module.finrank 𝕜 U = Module.finrank 𝕜 (W ⊓ LinearMap.range ι : Submodule 𝕜 _) := by
        rw [← hU_map, finrank_map_of_injective ι hι_inj U]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range ι)
      have hrange_dim : Module.finrank 𝕜 (LinearMap.range ι) = Fintype.card {i : Fin n // i ∈ βᶜ} := by
        have hr : LinearMap.range ι = (⊤ : Submodule 𝕜 _).map ι := by simp
        rw [hr, finrank_map_of_injective ι hι_inj ⊤, finrank_top, finrank_euclideanSpace]
      have hsup : Module.finrank 𝕜 (W ⊔ LinearMap.range ι : Submodule 𝕜 _) ≤ n := by
        calc
          Module.finrank 𝕜 (W ⊔ LinearMap.range ι : Submodule 𝕜 _) ≤
              Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) := Submodule.finrank_le _
          _ = n := by rw [finrank_euclideanSpace, Fintype.card_fin]
      have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} + β.card = n := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
        have hle : β.card ≤ n := by simpa using Finset.card_le_univ β
        omega
      simp only at hdim
      rw [h1]
      omega
    apply eigAsc_le_of_subspace hSub r _ U hU_dim
    intro y hyU
    have hWy := hW (ι y) hyU
    rw [hι_quad, hι_norm] at hWy
    exact hWy

theorem schur_interlacing {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hPSD : IsHermitianPSD A)
    (β : Finset (Fin n)) (hβ_inv : IsUnit (subMat A β β).det)
    (r : Fin (Fintype.card {i : Fin n // i ∈ βᶜ})) :
    let S : Matrix {i : Fin n // i ∈ βᶜ} {j : Fin n // j ∈ βᶜ} 𝕜 :=
      subMat A βᶜ βᶜ - subMat A βᶜ β * (subMat A β β)⁻¹ * subMat A β βᶜ
    ∃ (hS : S.IsHermitian) (hSub : (subMat A βᶜ βᶜ).IsHermitian),
      eigAsc hPSD.1 ⟨r.val, by
        have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} ≤ n := by
          rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ _) (by simp)
        simp only [Fintype.card_fin]; omega⟩ ≤ eigAsc hS r ∧
      eigAsc hS r ≤ eigAsc hSub r ∧
      eigAsc hSub r ≤ eigAsc hPSD.1 ⟨r.val + β.card, by
        have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} + β.card = n := by
          rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
          have hle : β.card ≤ n := by simpa using Finset.card_le_univ β
          omega
        simp only [Fintype.card_fin]; omega⟩ := by
  intro S
  have hA := hPSD.1
  have hSub : (subMat A βᶜ βᶜ).IsHermitian := by
    ext i j; exact congrFun (congrFun hA i.val) j.val
  have hBB_herm : (subMat A β β).IsHermitian := by
    ext i j; exact congrFun (congrFun hA i.val) j.val
  have hBA_conj : (subMat A βᶜ β).conjTranspose = subMat A β βᶜ := by
    ext i j; exact congrFun (congrFun hA i.val) j.val
  have hAB_conj : (subMat A β βᶜ).conjTranspose = subMat A βᶜ β := by
    ext i j; exact congrFun (congrFun hA i.val) j.val
  have hBB_psd : IsHermitianPSD (subMat A β β) := by
    refine ⟨hBB_herm, fun y => ?_⟩
    let x : Fin n → 𝕜 := fun i => if hi : i ∈ β then y ⟨i, hi⟩ else 0
    have hx_m : ∀ i : {i : Fin n // i ∈ β}, x i.val = y i := fun i => by
      change (if hi : i.val ∈ β then y ⟨i.val, hi⟩ else 0) = y i
      split_ifs with h
      · rfl
      · exact absurd i.property h
    have hx_nm : ∀ i : Fin n, i ∉ β → x i = 0 := fun i hi => by
      change (if h : i ∈ β then y ⟨i, h⟩ else 0) = 0
      split_ifs
      rfl
    have hq : dotProduct (star y) ((subMat A β β).mulVec y) = dotProduct (star x) (A.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, subMat, Matrix.submatrix_apply]
      have h1 : ∀ i : {i : Fin n // i ∈ β},
          ∑ j : {j : Fin n // j ∈ β}, A i.val j.val * y j = ∑ j : Fin n, A i.val j * x j := by
        intro i
        symm
        rw [← Finset.sum_subset (Finset.subset_univ β)]
        · rw [← Finset.sum_coe_sort (s := β) (f := fun j => A i.val j * x j)]
          exact Finset.sum_congr rfl fun j _ => by rw [hx_m]
        · intro j _ hj; rw [hx_nm j hj, mul_zero]
      simp_rw [h1]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ β)]
      · rw [← Finset.sum_coe_sort (s := β) (f := fun i => star (x i) * ∑ j, A i j * x j)]
        exact Finset.sum_congr rfl fun i _ => by rw [hx_m]
      · intro i _ hi; rw [hx_nm i hi, star_zero, zero_mul]
    rw [hq]
    exact hPSD.2 x
  have hBB_inv_herm : (subMat A β β)⁻¹.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_nonsing_inv, hBB_herm]
  have hBB_inv_psd : IsHermitianPSD (subMat A β β)⁻¹ := by
    refine ⟨hBB_inv_herm, fun v => ?_⟩
    let w := (subMat A β β)⁻¹.mulVec v
    have hvw : (subMat A β β).mulVec w = v := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hβ_inv, Matrix.one_mulVec]
    have hquad : dotProduct (star v) ((subMat A β β)⁻¹.mulVec v) =
        dotProduct (star w) ((subMat A β β).mulVec w) := by
      change dotProduct (star v) w = _
      rw [← hvw]
      have hstar_mv : star ((subMat A β β).mulVec w) = Matrix.vecMul (star w) (subMat A β β) := by
        ext j
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => ?_
        have hji : star (subMat A β β j i) = subMat A β β i j := by
          have := congrFun (congrFun hBB_herm i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji, mul_comm]
      rw [hstar_mv, ← Matrix.dotProduct_mulVec]
    rw [hquad]
    exact hBB_psd.2 w
  have hS_herm : S.IsHermitian := by
    unfold Matrix.IsHermitian S
    rw [Matrix.conjTranspose_sub, hSub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hAB_conj, hBB_inv_herm, hBA_conj, Matrix.mul_assoc]
  let φ : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ} →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    { toFun := fun y =>
        let z : {j : Fin n // j ∈ β} → 𝕜 := -((subMat A β β)⁻¹ * subMat A β βᶜ).mulVec y.ofLp
        WithLp.toLp 2 (fun i => if hi : i ∈ βᶜ then y.ofLp ⟨i, hi⟩ else z ⟨i, by
          simpa using hi⟩)
      map_add' := fun y₁ y₂ => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs
        · rfl
        · simp [Matrix.mulVec_add]; ring
      map_smul' := fun c y => by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs
        · rfl
        · simp [Matrix.mulVec_smul] }
  have hφ_bc : ∀ (y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}) (i : {i : Fin n // i ∈ βᶜ}),
      (φ y).ofLp i.val = y.ofLp i := fun y i => by
    change (if hi : i.val ∈ βᶜ then y.ofLp ⟨i.val, hi⟩ else _) = y.ofLp i
    split_ifs with h
    · rfl
    · exact absurd i.property h
  have hφ_b : ∀ (y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}) (j : {j : Fin n // j ∈ β}),
      (φ y).ofLp j.val = (-((subMat A β β)⁻¹ * subMat A β βᶜ).mulVec y.ofLp) j := fun y j => by
    change (if hi : j.val ∈ βᶜ then _ else _) = _
    split_ifs with h
    · exact absurd j.property (Finset.mem_compl.mp h)
    · rfl
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ hEq
    ext i
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) => v.ofLp i.val) hEq
    rwa [hφ_bc, hφ_bc] at h1
  have hφ_norm_ge : ∀ y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ}, ‖y‖ ^ 2 ≤ ‖φ y‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ i : Fin n, ‖(φ y).ofLp i‖ ^ 2 =
        (∑ i : {i : Fin n // i ∈ βᶜ}, ‖(φ y).ofLp i.val‖ ^ 2) +
        (∑ j : {j : Fin n // j ∈ β}, ‖(φ y).ofLp j.val‖ ^ 2) := by
      rw [Finset.sum_coe_sort (s := βᶜ) (f := fun i => ‖(φ y).ofLp i‖ ^ 2),
        Finset.sum_coe_sort (s := β) (f := fun i => ‖(φ y).ofLp i‖ ^ 2), add_comm]
      exact (Finset.sum_add_sum_compl β (fun i => ‖(φ y).ofLp i‖ ^ 2)).symm
    rw [hsplit]
    have h1 : ∑ i : {i : Fin n // i ∈ βᶜ}, ‖(φ y).ofLp i.val‖ ^ 2 =
        ∑ i : {i : Fin n // i ∈ βᶜ}, ‖y.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hφ_bc]
    rw [h1]
    have h2 : 0 ≤ ∑ j : {j : Fin n // j ∈ β}, ‖(φ y).ofLp j.val‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hφ_quad : ∀ y : EuclideanSpace 𝕜 {i : Fin n // i ∈ βᶜ},
      dotProduct (star (φ y).ofLp) (A.mulVec (φ y).ofLp) =
        dotProduct (star y.ofLp) (S.mulVec y.ofLp) := by
    intro y
    let z : {j : Fin n // j ∈ β} → 𝕜 := -((subMat A β β)⁻¹ * subMat A β βᶜ).mulVec y.ofLp
    have hsum_split : ∀ f : Fin n → 𝕜,
        (∑ k : Fin n, f k) =
          (∑ i : {i : Fin n // i ∈ βᶜ}, f i.val) + (∑ j : {j : Fin n // j ∈ β}, f j.val) := by
      intro f
      rw [Finset.sum_coe_sort (s := βᶜ), Finset.sum_coe_sort (s := β), add_comm]
      exact (Finset.sum_add_sum_compl β f).symm
    have hAx_b : ∀ j : {j : Fin n // j ∈ β}, (A.mulVec (φ y).ofLp) j.val = 0 := by
      intro j
      have hs : (A.mulVec (φ y).ofLp) j.val =
          ((subMat A β βᶜ).mulVec y.ofLp) j + ((subMat A β β).mulVec z) j := by
        simp only [Matrix.mulVec, dotProduct, subMat, Matrix.submatrix_apply]
        rw [hsum_split]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by rw [hφ_bc]
        · exact Finset.sum_congr rfl fun k _ => by rw [hφ_b]
      rw [hs]
      have hBz : (subMat A β β).mulVec z = -((subMat A β βᶜ).mulVec y.ofLp) := by
        dsimp [z]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hβ_inv, Matrix.one_mul]
      rw [hBz, Pi.neg_apply, add_neg_cancel]
    have hAx_bc : ∀ i : {i : Fin n // i ∈ βᶜ},
        (A.mulVec (φ y).ofLp) i.val = (S.mulVec y.ofLp) i := by
      intro i
      have hs : (A.mulVec (φ y).ofLp) i.val =
          ((subMat A βᶜ βᶜ).mulVec y.ofLp) i + ((subMat A βᶜ β).mulVec z) i := by
        simp only [Matrix.mulVec, dotProduct, subMat, Matrix.submatrix_apply]
        rw [hsum_split]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => by rw [hφ_bc]
        · exact Finset.sum_congr rfl fun k _ => by rw [hφ_b]
      rw [hs]
      have hAz : (subMat A βᶜ β).mulVec z =
          -((subMat A βᶜ β * (subMat A β β)⁻¹ * subMat A β βᶜ).mulVec y.ofLp) := by
        dsimp [z]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [hAz, Pi.neg_apply, ← sub_eq_add_neg]
      change ((subMat A βᶜ βᶜ).mulVec y.ofLp -
        (subMat A βᶜ β * (subMat A β β)⁻¹ * subMat A β βᶜ).mulVec y.ofLp) i = _
      rw [← Matrix.sub_mulVec]
    simp only [dotProduct]
    rw [hsum_split]
    have hzero : ∑ j : {j : Fin n // j ∈ β}, star (φ y).ofLp j.val * (A.mulVec (φ y).ofLp) j.val = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hAx_b j, mul_zero]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Pi.star_apply, hφ_bc, hAx_bc]
  have hS_psd : IsHermitianPSD S := by
    refine ⟨hS_herm, fun y => ?_⟩
    have hq := hφ_quad (WithLp.toLp 2 y)
    rw [← hq]
    exact hPSD.2 (φ (WithLp.toLp 2 y)).ofLp
  refine ⟨hS_herm, hSub, ?_, ?_, (cauchy_interlacing hA β hSub r).2⟩
  · obtain ⟨W, hdim, hW⟩ := exists_subspace_eigAsc_le hS_herm r
    have hnn : 0 ≤ eigAsc hS_herm r := eigAsc_nonneg_of_isHermitianPSD hS_psd r
    apply eigAsc_le_of_subspace hA _ (eigAsc hS_herm r) (W.map φ)
    · rw [finrank_map_of_injective φ hφ_inj W, hdim]
    · rintro _ ⟨y, hyW, rfl⟩
      rw [hφ_quad y]
      exact le_trans (hW y hyW) (mul_le_mul_of_nonneg_left (hφ_norm_ge y) hnn)
  · apply eigAsc_mono_of_quad_le hS_herm hSub
    intro y
    have hdiff : dotProduct (star y.ofLp) ((subMat A βᶜ βᶜ).mulVec y.ofLp) -
        dotProduct (star y.ofLp) (S.mulVec y.ofLp) =
        dotProduct (star ((subMat A β βᶜ).mulVec y.ofLp))
          ((subMat A β β)⁻¹.mulVec ((subMat A β βᶜ).mulVec y.ofLp)) := by
      have h1 : dotProduct (star y.ofLp) ((subMat A βᶜ βᶜ).mulVec y.ofLp) -
          dotProduct (star y.ofLp) (S.mulVec y.ofLp) =
          dotProduct (star y.ofLp) ((subMat A βᶜ β * (subMat A β β)⁻¹ * subMat A β βᶜ).mulVec y.ofLp) := by
        dsimp only [S]
        rw [Matrix.sub_mulVec, dotProduct_sub]
        ring
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec]
      have hstar : Matrix.vecMul (star y.ofLp) (subMat A βᶜ β) =
          star ((subMat A β βᶜ).mulVec y.ofLp) := by
        ext j
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconj : star (subMat A β βᶜ j i) = subMat A βᶜ β i j := by
          have := congrFun (congrFun hAB_conj i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hconj, mul_comm]
      rw [hstar]
    have hnn := hBB_inv_psd.2 ((subMat A β βᶜ).mulVec y.ofLp)
    have hre : RCLike.re (dotProduct (star y.ofLp) ((subMat A βᶜ βᶜ).mulVec y.ofLp)) -
        RCLike.re (dotProduct (star y.ofLp) (S.mulVec y.ofLp)) =
        RCLike.re (dotProduct (star ((subMat A β βᶜ).mulVec y.ofLp))
          ((subMat A β β)⁻¹.mulVec ((subMat A β βᶜ).mulVec y.ofLp))) := by
      rw [← map_sub, hdiff]
    linarith

/-! ### Lemma 3.1(2) and Theorem 3.5: Spectral Properties of Augmented and Kron-Reduced Laplacians -/

theorem diag_quadForm_bounds {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (d : m → ℝ) (x : EuclideanSpace ℝ m) :
    Finset.univ.inf' Finset.univ_nonempty d * ‖x‖ ^ 2 ≤
      RCLike.re (dotProduct (star x.ofLp) ((Matrix.diagonal d).mulVec x.ofLp)) ∧
    RCLike.re (dotProduct (star x.ofLp) ((Matrix.diagonal d).mulVec x.ofLp)) ≤
      Finset.univ.sup' Finset.univ_nonempty d * ‖x‖ ^ 2 := by
  have hq : RCLike.re (dotProduct (star x.ofLp) ((Matrix.diagonal d).mulVec x.ofLp)) =
      ∑ i : m, d i * ‖x.ofLp i‖ ^ 2 := by
    simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec_diagonal,
      Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)
  · apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)

theorem augmentedLaplacian_spectral_interlacing {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) :
    let hQ : Q.IsHermitian := isSymm_to_isHermitian hIrr.1.1
    let hQhat : (augmentedLaplacian Q).IsHermitian :=
      isSymm_to_isHermitian (augmentedLaplacian_isLoopless Q hIrr.1).1.1
    eigAsc hQhat ⟨0, by simp⟩ = 0 ∧
    0 < eigAsc hQ ⟨0, by simpa using hn⟩ ∧
    (∀ r : Fin n,
      eigAsc hQhat ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ ≤ eigAsc hQ ⟨r.val, by simp⟩ ∧
      eigAsc hQ ⟨r.val, by simp⟩ ≤ eigAsc hQhat ⟨r.val + 1, by simp only [Fintype.card_fin]; omega⟩) := by
  intro hQ hQhat
  have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
  have hAugPSD : IsHermitianPSD (augmentedLaplacian Q) :=
    posSemidef_to_isHermitianPSD (loopyLaplacian_posSemidef _ hAugLL.1)
  have hEig0_ge : 0 ≤ eigAsc hQhat ⟨0, by simp⟩ :=
    eigAsc_nonneg_of_isHermitianPSD hAugPSD ⟨0, by simp⟩
  have hEig0_le : eigAsc hQhat ⟨0, by simp⟩ ≤ 0 := by
    let ones : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hones_ne : ones ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v.ofLp (Fin.last n)) h0
      exact one_ne_zero this
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Submodule.span ℝ {ones}
    have hW_dim : Module.finrank ℝ W = 1 := finrank_span_singleton hones_ne
    apply eigAsc_le_of_subspace hQhat ⟨0, by simp⟩ 0 W (by simp [hW_dim])
    intro x hxW
    rw [Submodule.mem_span_singleton] at hxW
    obtain ⟨c, rfl⟩ := hxW
    have hmul : (augmentedLaplacian Q).mulVec (c • ones).ofLp = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, ones, mul_one,
        Pi.zero_apply]
      have hfac : ∑ j : Fin (n + 1), augmentedLaplacian Q i j * c =
          (∑ j : Fin (n + 1), augmentedLaplacian Q i j) * c := (Finset.sum_mul _ _ _).symm
      rw [hfac, hAugLL.2 i, zero_mul]
    rw [hmul, dotProduct_zero, map_zero, zero_mul]
  have hEig0 : eigAsc hQhat ⟨0, by simp⟩ = 0 := le_antisymm hEig0_le hEig0_ge
  have hEig1_pos : 0 < eigAsc hQ ⟨0, by simpa using hn⟩ :=
    eigAsc_pos_of_posDef (strictlyLoopy_posDef Q hIrr hSL) ⟨0, by simpa using hn⟩
  refine ⟨hEig0, hEig1_pos, fun r => ?_⟩
  let β : Finset (Fin (n + 1)) := {Fin.last n}
  have hβ_card : β.card = 1 := Finset.card_singleton _
  let e : Fin n ≃ {i : Fin (n + 1) // i ∈ βᶜ} :=
    { toFun := fun i => ⟨Fin.castSucc i, by simp [β, Fin.castSucc_ne_last]⟩
      invFun := fun x => ⟨x.val.val, by
        have hx : x.val ≠ Fin.last n := by
          have hnm := Finset.mem_compl.mp x.property
          simpa [β] using hnm
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.val.isLt) (fun heq => hx (Fin.ext heq))⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun x => by ext; rfl }
  have hSubHerm : (subMat (augmentedLaplacian Q) βᶜ βᶜ).IsHermitian := by
    ext a b; exact congrFun (congrFun hQhat a.val) b.val
  have hSubEq : (subMat (augmentedLaplacian Q) βᶜ βᶜ).submatrix e e = Q := by
    ext i j; simp [subMat, e, augmentedLaplacian]
  have hcard_e : Fintype.card {i : Fin (n + 1) // i ∈ βᶜ} = n := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hr_eq : eigAsc hQ ⟨r.val, by simp⟩ = eigAsc hSubHerm ⟨r.val, by omega⟩ := by
    have h1 := eigAsc_submatrix_equiv hSubHerm e (hSubEq.symm ▸ hQ) ⟨r.val, by simp⟩
    have h2 : eigAsc (hSubEq.symm ▸ hQ) ⟨r.val, by simp⟩ = eigAsc hQ ⟨r.val, by simp⟩ := by
      congr 1
    rw [← h2, h1]; congr 1
  rw [hr_eq]
  have hci := cauchy_interlacing hQhat β hSubHerm ⟨r.val, by omega⟩
  refine ⟨?_, ?_⟩
  · convert hci.1 using 1
  · convert hci.2 using 2; ext; simp [hβ_card]
theorem kronRed_spectral_interlacing {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    let hQ : Q.IsHermitian := isSymm_to_isHermitian hIrr.1.1
    let hRed : (kronRed h Q).IsHermitian :=
      isSymm_to_isHermitian (kronRed_isLoopyLaplacian h hk Q hIrr).1
    let hAA : (blockAA h Q).IsHermitian := isSymm_to_isHermitian (by
      ext i j; exact congrFun (congrFun hIrr.1.1 (boundaryEmbed h i)) (boundaryEmbed h j))
    ∀ r : Fin k,
      eigAsc hQ ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ ≤ eigAsc hRed ⟨r.val, by simp⟩ ∧
      eigAsc hRed ⟨r.val, by simp⟩ ≤ eigAsc hAA ⟨r.val, by simp⟩ ∧
      eigAsc hAA ⟨r.val, by simp⟩ ≤
        eigAsc hQ ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩ := by
  intro hQ hRed hAA r
  let β : Finset (Fin n) := (initFinset h)ᶜ
  have hPSD : IsHermitianPSD Q := posSemidef_to_isHermitianPSD (loopyLaplacian_posSemidef Q hIrr.1)
  have hβ_inv : IsUnit (subMat Q β β).det :=
    subMat_compl_det_isUnit Q hIrr (initFinset h) (initFinset_nonempty h hk)
  let e : Fin k ≃ {i : Fin n // i ∈ βᶜ} :=
    (boundaryEquiv h).trans (Equiv.subtypeEquivRight fun i => by simp [β])
  have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} = k := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hβ_card : β.card = n - k := by
    have h1 : (initFinset h).card = k := by
      rw [← Fintype.card_coe, ← Fintype.card_congr (boundaryEquiv h), Fintype.card_fin]
    have h2 : β.card = n - (initFinset h).card := by
      simp only [β, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨hS, hSub, h1, h2, h3⟩ := schur_interlacing hPSD β hβ_inv ⟨r.val, by omega⟩
  have hS_eq : (subMat Q βᶜ βᶜ - subMat Q βᶜ β * (subMat Q β β)⁻¹ * subMat Q β βᶜ).submatrix e e =
      kronRed h Q := by
    rw [kronRed_eq_submatrix_schurComp h hk Q hIrr]
    ext i j
    simp only [Matrix.submatrix_apply, schurComp, Matrix.sub_apply]
    congr 1
  have hSub_eq : (subMat Q βᶜ βᶜ).submatrix e e = blockAA h Q := by
    ext i j; rfl
  have heigS : eigAsc hRed ⟨r.val, by simp⟩ = eigAsc hS ⟨r.val, by omega⟩ := by
    have h' := eigAsc_submatrix_equiv hS e (hS_eq.symm ▸ hRed) ⟨r.val, by simp⟩
    have h'' : eigAsc (hS_eq.symm ▸ hRed) ⟨r.val, by simp⟩ = eigAsc hRed ⟨r.val, by simp⟩ := by
      congr 1
    rw [← h'', h']; congr 1
  have heigSub : eigAsc hAA ⟨r.val, by simp⟩ = eigAsc hSub ⟨r.val, by omega⟩ := by
    have h' := eigAsc_submatrix_equiv hSub e (hSub_eq.symm ▸ hAA) ⟨r.val, by simp⟩
    have h'' : eigAsc (hSub_eq.symm ▸ hAA) ⟨r.val, by simp⟩ = eigAsc hAA ⟨r.val, by simp⟩ := by
      congr 1
    rw [← h'', h']; congr 1
  rw [heigS, heigSub]
  refine ⟨?_, h2, ?_⟩
  · convert h1 using 1
  · convert h3 using 2; ext; simp [hβ_card]
theorem kronRed_selfLoop_spectral_bounds {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) :
    let hL : (looplessOf Q).IsHermitian :=
      isSymm_to_isHermitian (looplessOf_isLoopless Q hIrr.1).1.1
    let hLred : (looplessOf (kronRed h Q)).IsHermitian :=
      isSymm_to_isHermitian (looplessOf_isLoopless _ (kronRed_isLoopyLaplacian h hk Q hIrr)).1.1
    ∀ (r : Fin k) (hk_ne : (Finset.univ : Finset (Fin k)).Nonempty)
      (hn_ne : (Finset.univ : Finset (Fin n)).Nonempty),
      eigAsc hLred ⟨r.val, by simp⟩ +
        Finset.univ.sup' hk_ne (fun i : Fin k => adjOf (kronRed h Q) i i) ≥
      eigAsc hL ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ +
        Finset.univ.inf' hn_ne (fun i : Fin n => adjOf Q i i) ∧
      eigAsc hLred ⟨r.val, by simp⟩ +
        Finset.univ.inf' hk_ne (fun i : Fin k => adjOf (kronRed h Q) i i) ≤
      eigAsc hL ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩ +
        Finset.univ.sup' hn_ne (fun i : Fin n => adjOf Q i i) := by
  intro hL hLred r hk_ne hn_ne
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le hk h⟩⟩
  let hQ : Q.IsHermitian := isSymm_to_isHermitian hIrr.1.1
  let hRed : (kronRed h Q).IsHermitian :=
    isSymm_to_isHermitian (kronRed_isLoopyLaplacian h hk Q hIrr).1
  let dQ : Fin n → ℝ := fun i => adjOf Q i i
  let dRed : Fin k → ℝ := fun i => adjOf (kronRed h Q) i i
  have hQ_eq : looplessOf Q + Matrix.diagonal dQ = Q := by
    ext i j; simp [looplessOf, dQ, adjOf, Matrix.diagonal]
  have hRed_eq : looplessOf (kronRed h Q) + Matrix.diagonal dRed = kronRed h Q := by
    ext i j; simp [looplessOf, dRed, adjOf, Matrix.diagonal]
  have hDQ_herm : (Matrix.diagonal dQ).IsHermitian :=
    isSymm_to_isHermitian (Matrix.diagonal_transpose dQ)
  have hDRed_herm : (Matrix.diagonal dRed).IsHermitian :=
    isSymm_to_isHermitian (Matrix.diagonal_transpose dRed)
  have hW_Q_low := (eigAsc_add_bounds hL hDQ_herm
    (Finset.univ.inf' hn_ne dQ) (Finset.univ.sup' hn_ne dQ)
    (diag_quadForm_bounds dQ) ⟨r.val, by simp only [Fintype.card_fin]; omega⟩).1
  have hW_Q_high := (eigAsc_add_bounds hL hDQ_herm
    (Finset.univ.inf' hn_ne dQ) (Finset.univ.sup' hn_ne dQ)
    (diag_quadForm_bounds dQ) ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩).2
  have hW_Red := eigAsc_add_bounds hLred hDRed_herm
    (Finset.univ.inf' hk_ne dRed) (Finset.univ.sup' hk_ne dRed)
    (diag_quadForm_bounds dRed) ⟨r.val, by simp⟩
  have hQ_eig_low : eigAsc (hL.add hDQ_herm) ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ =
      eigAsc hQ ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ := by congr 1
  have hQ_eig_high : eigAsc (hL.add hDQ_herm)
      ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩ =
      eigAsc hQ ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩ := by congr 1
  have hRed_eig : eigAsc (hLred.add hDRed_herm) ⟨r.val, by simp⟩ =
      eigAsc hRed ⟨r.val, by simp⟩ := by congr 1
  have hInt := kronRed_spectral_interlacing h hk Q hIrr r
  rw [hQ_eig_low] at hW_Q_low
  rw [hQ_eig_high] at hW_Q_high
  rw [hRed_eig] at hW_Red
  constructor
  · linarith [hW_Q_low, hInt.1, hW_Red.2]
  · linarith [hW_Red.1, hInt.2.1, hInt.2.2, hW_Q_high]

/-! ### Lemma 3.8: Sherman-Morrison Formula (Complex and Real) -/

theorem smGeneral (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) (hAB : IsUnit (A + B).det) :
    (A + B)⁻¹ = A⁻¹ - A⁻¹ * (1 + B * A⁻¹)⁻¹ * B * A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hQ' : (A + B)⁻¹ * (A + B) = 1 := Matrix.nonsing_inv_mul (A + B) hAB
  have hC : 1 + B * A⁻¹ = (A + B) * A⁻¹ := by
    rw [Matrix.add_mul, hAA]
  have h1 : (A * (A + B)⁻¹) * (1 + B * A⁻¹) = 1 := by
    have e : (A * (A + B)⁻¹) * (1 + B * A⁻¹) = A * ((A + B)⁻¹ * ((A + B) * A⁻¹)) := by
      rw [hC, Matrix.mul_assoc]
    rw [e, Matrix.nonsing_inv_mul_cancel_left (A + B) A⁻¹ hAB, hAA]
  have hCinv : (1 + B * A⁻¹)⁻¹ = A * (A + B)⁻¹ := Matrix.inv_eq_left_inv h1
  have h2 : A⁻¹ * (A * (A + B)⁻¹) = (A + B)⁻¹ :=
    Matrix.nonsing_inv_mul_cancel_left A (A + B)⁻¹ hA
  have h3 : (A + B)⁻¹ * (1 + B * A⁻¹) = A⁻¹ := by
    rw [hC, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have h4 : (A + B)⁻¹ + (A + B)⁻¹ * B * A⁻¹ = A⁻¹ := by
    have hh := h3
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc] at hh
    exact hh
  rw [hCinv, h2, eq_sub_iff_add_eq]
  exact h4

theorem smRankOne (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (d : ℂ) (u v : Fin n → ℂ)
    (hA : IsUnit A.det) (hAB : IsUnit (A + d • Matrix.vecMulVec u v).det) :
    (A + d • Matrix.vecMulVec u v)⁻¹
      = A⁻¹ - (d / (1 + d * dotProduct v (A⁻¹.mulVec u))) •
          Matrix.vecMulVec (A⁻¹.mulVec u) (Matrix.vecMul v A⁻¹) := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  set w : Fin n → ℂ := A⁻¹.mulVec u with hw
  set z : Fin n → ℂ := Matrix.vecMul v A⁻¹ with hz
  set k : ℂ := dotProduct v w with hk
  have hAw : A.mulVec w = u := by
    rw [hw, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have huu : (1 + d * k) • u = u + (d * k) • u := by
    rw [add_smul, one_smul]
  have hmu : 1 + d * k ≠ 0 := by
    intro h0
    have hwne : w ≠ 0 := by
      intro hw0
      have hk0 : k = 0 := by rw [hk, hw0]; simp
      rw [hk0, mul_zero, add_zero] at h0
      exact one_ne_zero h0
    have hR : (Matrix.vecMulVec u v).mulVec w = k • u := by
      rw [Matrix.vecMulVec_mulVec, ← hk]
      simp
    have hMw : (A + d • Matrix.vecMulVec u v).mulVec w = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hR, smul_smul, hAw, ← huu, h0, zero_smul]
    have hMu : IsUnit (A + d • Matrix.vecMulVec u v) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hAB
    have hinj := (Matrix.mulVec_injective_iff_isUnit (A := A + d • Matrix.vecMulVec u v)).mpr hMu
    exact hwne (hinj (by rw [hMw, Matrix.mulVec_zero]))
  have h1 : A⁻¹ * Matrix.vecMulVec u v = Matrix.vecMulVec w v := by
    rw [Matrix.mul_vecMulVec, hw]
  have h3 : Matrix.vecMulVec w z * A = Matrix.vecMulVec w v := by
    rw [Matrix.vecMulVec_mul, hz, Matrix.vecMul_vecMul, hAA', Matrix.vecMul_one]
  have h4 : Matrix.vecMulVec w z * Matrix.vecMulVec u v = k • Matrix.vecMulVec w v := by
    rw [Matrix.vecMulVec_mul, Matrix.vecMul_vecMul, h1, Matrix.vecMul_vecMulVec, hk,
      Matrix.vecMulVec_smul]
  have e2 : d / (1 + d * k) + d / (1 + d * k) * (d * k) = d := by
    field_simp
  have hY : (A⁻¹ - (d / (1 + d * k)) • Matrix.vecMulVec w z) *
      (A + d • Matrix.vecMulVec u v) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hAA', h1, h3, h4]
    simp only [smul_smul]
    rw [← add_smul, e2, add_sub_cancel_right]
  exact Matrix.inv_eq_left_inv hY

theorem smRankOneReal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (d : ℝ) (u v : m → ℝ)
    (hA : IsUnit A.det) (hAB : IsUnit (A + d • Matrix.vecMulVec u v).det) :
    (A + d • Matrix.vecMulVec u v)⁻¹ =
      A⁻¹ - (d / (1 + d * dotProduct v (A⁻¹.mulVec u))) •
        Matrix.vecMulVec (A⁻¹.mulVec u) (Matrix.vecMul v A⁻¹) := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  set w : m → ℝ := A⁻¹.mulVec u with hw
  set z : m → ℝ := Matrix.vecMul v A⁻¹ with hz
  set k : ℝ := dotProduct v w with hk
  have hAw : A.mulVec w = u := by
    rw [hw, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have huu : (1 + d * k) • u = u + (d * k) • u := by
    rw [add_smul, one_smul]
  have hmu : 1 + d * k ≠ 0 := by
    intro h0
    have hwne : w ≠ 0 := by
      intro hw0
      have hk0 : k = 0 := by rw [hk, hw0]; simp
      rw [hk0, mul_zero, add_zero] at h0
      exact one_ne_zero h0
    have hR : (Matrix.vecMulVec u v).mulVec w = k • u := by
      rw [Matrix.vecMulVec_mulVec, ← hk]; simp
    have hMw : (A + d • Matrix.vecMulVec u v).mulVec w = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hR, smul_smul, hAw, ← huu, h0, zero_smul]
    have hMu : IsUnit (A + d • Matrix.vecMulVec u v) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hAB
    have hinj := (Matrix.mulVec_injective_iff_isUnit (A := A + d • Matrix.vecMulVec u v)).mpr hMu
    exact hwne (hinj (by rw [hMw, Matrix.mulVec_zero]))
  have h1 : A⁻¹ * Matrix.vecMulVec u v = Matrix.vecMulVec w v := by
    rw [Matrix.mul_vecMulVec, hw]
  have h3 : Matrix.vecMulVec w z * A = Matrix.vecMulVec w v := by
    rw [Matrix.vecMulVec_mul, hz, Matrix.vecMul_vecMul, hAA', Matrix.vecMul_one]
  have h4 : Matrix.vecMulVec w z * Matrix.vecMulVec u v = k • Matrix.vecMulVec w v := by
    rw [Matrix.vecMulVec_mul, Matrix.vecMul_vecMul, h1, Matrix.vecMul_vecMulVec, hk,
      Matrix.vecMulVec_smul]
  have e2 : d / (1 + d * k) + d / (1 + d * k) * (d * k) = d := by
    field_simp
  have hY : (A⁻¹ - (d / (1 + d * k)) • Matrix.vecMulVec w z) *
      (A + d • Matrix.vecMulVec u v) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hAA', h1, h3, h4]
    simp only [smul_smul]
    rw [← add_smul, e2, add_sub_cancel_right]
  exact Matrix.inv_eq_left_inv hY

/-! ### Moore-Penrose Pseudoinverse and Effective Resistance -/

def IsMoorePenrose {m : Type*} [Fintype m] [DecidableEq m] (A X : Matrix m m ℝ) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X).transpose = A * X ∧ (X * A).transpose = X * A

noncomputable def moorePenrose {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    Matrix m m ℝ := by
  classical
  exact if h : ∃ X, IsMoorePenrose A X then Classical.choose h else 0
noncomputable def effRes {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) (i j : m) : ℝ :=
  let v : m → ℝ := Pi.single i 1 - Pi.single j 1
  dotProduct v ((moorePenrose Q).mulVec v)

def onesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ => 1)

theorem moorePenrose_unique {m : Type*} [Fintype m] [DecidableEq m]
    {A X Y : Matrix m m ℝ} (hX : IsMoorePenrose A X) (hY : IsMoorePenrose A Y) :
    X = Y := by
  have h1 : X = X * A * Y := by
    calc
      X = X * A * X := hX.2.1.symm
      _ = X * (A * X) := by rw [Matrix.mul_assoc]
      _ = X * (A * X).transpose := by rw [hX.2.2.1]
      _ = X * X.transpose * A.transpose := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * X.transpose * (A * Y * A).transpose := by rw [hY.1]
      _ = X * X.transpose * (A.transpose * (A * Y).transpose) := by
            rw [Matrix.transpose_mul]
      _ = X * (X.transpose * A.transpose) * (A * Y) := by
            rw [hY.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = X * (A * X).transpose * (A * Y) := by rw [← Matrix.transpose_mul]
      _ = X * (A * X) * (A * Y) := by rw [hX.2.2.1]
      _ = X * (A * X * A) * Y := by simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [hX.1]
  have h2 : Y = X * A * Y := by
    calc
      Y = Y * A * Y := hY.2.1.symm
      _ = (Y * A).transpose * Y := by rw [hY.2.2.2]
      _ = A.transpose * Y.transpose * Y := by rw [Matrix.transpose_mul]
      _ = (A * (X * A)).transpose * Y.transpose * Y := by rw [← Matrix.mul_assoc, hX.1]
      _ = ((X * A).transpose * A.transpose) * Y.transpose * Y := by rw [Matrix.transpose_mul]
      _ = (X * A) * (A.transpose * Y.transpose) * Y := by
            rw [hX.2.2.2]; simp only [Matrix.mul_assoc]
      _ = (X * A) * (Y * A).transpose * Y := by rw [← Matrix.transpose_mul]
      _ = (X * A) * (Y * A) * Y := by rw [hY.2.2.2]
      _ = X * A * (Y * A * Y) := by simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [hY.2.1]
  exact h1.trans h2.symm
theorem moorePenrose_eq_of_is {m : Type*} [Fintype m] [DecidableEq m]
    {A X : Matrix m m ℝ} (hX : IsMoorePenrose A X) :
    moorePenrose A = X := by
  have hex : ∃ Y, IsMoorePenrose A Y := ⟨X, hX⟩
  unfold moorePenrose
  split_ifs
  exact moorePenrose_unique (Classical.choose_spec hex) hX
theorem isMoorePenrose_inv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : IsUnit A.det) :
    IsMoorePenrose A A⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  · rw [Matrix.mul_nonsing_inv A hA, Matrix.transpose_one]
  · rw [Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]

theorem moorePenrose_eq_inv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : IsUnit A.det) :
    moorePenrose A = A⁻¹ :=
  moorePenrose_eq_of_is (isMoorePenrose_inv A hA)

theorem isMoorePenrose_symm {m : Type*} [Fintype m] [DecidableEq m]
    {A X : Matrix m m ℝ} (hSym : A.IsSymm) (hX : IsMoorePenrose A X) :
    X.IsSymm := by
  have hXT : IsMoorePenrose A X.transpose := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := congrArg Matrix.transpose hX.1
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hSym, ← Matrix.mul_assoc] at h1
      exact h1
    · have h1 := congrArg Matrix.transpose hX.2.1
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hSym, ← Matrix.mul_assoc] at h1
      exact h1
    · have h1 : A * X.transpose = (X * A).transpose := by rw [Matrix.transpose_mul, hSym]
      rw [h1, Matrix.transpose_transpose, hX.2.2.2]
    · have h1 : X.transpose * A = (A * X).transpose := by rw [Matrix.transpose_mul, hSym]
      rw [h1, Matrix.transpose_transpose, hX.2.2.1]
  exact moorePenrose_unique hXT hX
theorem isMoorePenrose_comm_swap {m : Type*} [Fintype m] [DecidableEq m]
    {A X : Matrix m m ℝ} (hX : IsMoorePenrose A X) :
    IsMoorePenrose X A :=
  ⟨hX.2.1, hX.1, hX.2.2.2, hX.2.2.1⟩

theorem onesMat_isSymm (n : ℕ) : (onesMat n).IsSymm := by
  ext i j; rfl

theorem onesMat_mul_onesMat (n : ℕ) : onesMat n * onesMat n = (n : ℝ) • onesMat n := by
  ext i j
  simp [onesMat, Matrix.mul_apply]

theorem loopless_mul_onesMat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hLL : IsLooplessLaplacian L) :
    L * onesMat n = 0 := by
  ext i j
  simp only [Matrix.mul_apply, onesMat, Matrix.of_apply, mul_one, Matrix.zero_apply]
  exact hLL.2 i

theorem onesMat_mul_loopless {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hLL : IsLooplessLaplacian L) :
    onesMat n * L = 0 := by
  have h1 := congrArg Matrix.transpose (loopless_mul_onesMat L hLL)
  rw [Matrix.transpose_mul, onesMat_isSymm n, hLL.1.1, Matrix.transpose_zero] at h1
  exact h1

theorem onesMat_mulVec_single_sub {n : ℕ} (i j : Fin n) :
    (onesMat n).mulVec (Pi.single i (1 : ℝ) - Pi.single j 1) = 0 := by
  funext r
  simp [Matrix.mulVec, dotProduct, onesMat, Pi.single_apply]

theorem loopless_shift_posDef {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian L) (δ : ℝ) (hδ : 0 < δ) :
    (L + (δ / (n : ℝ)) • onesMat n).PosDef := by
  have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr hIrr.2.nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSym : (L + (δ / (n : ℝ)) • onesMat n).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_add, Matrix.transpose_smul, hIrr.1.1, onesMat_isSymm n]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_to_isHermitian hSym, fun x hx => ?_⟩
  have hq : dotProduct x ((L + (δ / (n : ℝ)) • onesMat n).mulVec x) =
      dotProduct x (L.mulVec x) + (δ / (n : ℝ)) * (∑ i : Fin n, x i) ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    have hJ : dotProduct x ((onesMat n).mulVec x) = (∑ i : Fin n, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, onesMat, Matrix.of_apply, one_mul, sq]
      rw [Finset.sum_mul]
    rw [hJ]
  have h1 : 0 ≤ dotProduct x (L.mulVec x) := quadForm_loopy_nonneg L hIrr.1 x
  have h2 : 0 ≤ (δ / (n : ℝ)) * (∑ i : Fin n, x i) ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt hδ) (le_of_lt hn_pos)) (sq_nonneg _)
  simp only [star_trivial]
  rw [hq]
  refine lt_of_le_of_ne (by linarith) ?_
  intro heq
  have hL0 : dotProduct x (L.mulVec x) = 0 := by linarith
  have hS0 : (δ / (n : ℝ)) * (∑ i : Fin n, x i) ^ 2 = 0 := by linarith
  have hconst := quadForm_irreducible_const L hIrr x hL0
  have hsum0 : ∑ i : Fin n, x i = 0 := by
    rcases mul_eq_zero.mp hS0 with hcoef | hsq
    · exact absurd hcoef (ne_of_gt (div_pos hδ hn_pos))
    · exact sq_eq_zero_iff.mp hsq
  apply hx
  funext i
  have hsi : ∑ j : Fin n, x j = (n : ℝ) * x i := by
    have : ∑ j : Fin n, x j = ∑ _j : Fin n, x i :=
      Finset.sum_congr rfl fun j _ => hconst j i
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsi] at hsum0
  rcases mul_eq_zero.mp hsum0 with hn0 | hxi0
  · linarith
  · exact hxi0

theorem loopless_moorePenrose_props {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian L) (hLL : IsLooplessLaplacian L) :
    IsMoorePenrose L (moorePenrose L) ∧
    (moorePenrose L).IsSymm ∧
    L * moorePenrose L = 1 - ((1 : ℝ) / n) • onesMat n ∧
    moorePenrose L * L = 1 - ((1 : ℝ) / n) • onesMat n ∧
    moorePenrose L * onesMat n = 0 ∧
    onesMat n * moorePenrose L = 0 := by
  have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr hIrr.2.nonempty
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  let J := onesMat n
  let M := L + ((1 : ℝ) / n) • J
  have hMPD : M.PosDef := loopless_shift_posDef L hIrr 1 one_pos
  have hMUnit : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (hMPD.posSemidef.posDef_iff_isUnit.mp hMPD)
  have hLJ : L * J = 0 := loopless_mul_onesMat L hLL
  have hJL : J * L = 0 := onesMat_mul_loopless L hLL
  have hJJ : J * J = (n : ℝ) • J := onesMat_mul_onesMat n
  have hMJ : M * J = J := by
    dsimp [M]
    rw [Matrix.add_mul, hLJ, zero_add, Matrix.smul_mul, hJJ, smul_smul]
    simp [hn_ne]
  have hJM : J * M = J := by
    dsimp [M]
    rw [Matrix.mul_add, hJL, zero_add, Matrix.mul_smul, hJJ, smul_smul]
    simp [hn_ne]
  have hMinvJ : M⁻¹ * J = J := by
    calc
      M⁻¹ * J = M⁻¹ * (M * J) := by rw [hMJ]
      _ = (M⁻¹ * M) * J := by rw [Matrix.mul_assoc]
      _ = J := by rw [Matrix.nonsing_inv_mul M hMUnit, Matrix.one_mul]
  have hJMinv : J * M⁻¹ = J := by
    calc
      J * M⁻¹ = (J * M) * M⁻¹ := by rw [hJM]
      _ = J * (M * M⁻¹) := by rw [Matrix.mul_assoc]
      _ = J := by rw [Matrix.mul_nonsing_inv M hMUnit, Matrix.mul_one]
  let X := M⁻¹ - ((1 : ℝ) / n) • J
  have hLX : L * X = 1 - ((1 : ℝ) / n) • J := by
    have hL : L = M - ((1 : ℝ) / n) • J := by dsimp [M]; abel
    rw [hL]
    dsimp [X]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_nonsing_inv M hMUnit,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      hMJ, hJMinv, hJJ, smul_smul]
    have hc : (1 : ℝ) / n * (1 / n) * n = (1 : ℝ) / n := by field_simp [hn_ne]
    rw [smul_smul, hc]
    abel
  have hXL : X * L = 1 - ((1 : ℝ) / n) • J := by
    have hL : L = M - ((1 : ℝ) / n) • J := by dsimp [M]; abel
    rw [hL]
    dsimp [X]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.nonsing_inv_mul M hMUnit,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      hJM, hMinvJ, hJJ, smul_smul]
    have hc : (1 : ℝ) / n * (1 / n) * n = (1 : ℝ) / n := by field_simp [hn_ne]
    rw [smul_smul, hc]
    abel
  have hXJ : X * J = 0 := by
    dsimp [X]
    rw [Matrix.sub_mul, hMinvJ, Matrix.smul_mul, hJJ, smul_smul]
    simp [hn_ne]
  have hJX : J * X = 0 := by
    dsimp [X]
    rw [Matrix.mul_sub, hJMinv, Matrix.mul_smul, hJJ, smul_smul]
    simp [hn_ne]
  have hMP : IsMoorePenrose L X := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLX, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJL, smul_zero, sub_zero]
    · rw [hXL, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJX, smul_zero, sub_zero]
    · rw [hLX, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, onesMat_isSymm n]
    · rw [hXL, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, onesMat_isSymm n]
  have hEq : moorePenrose L = X := moorePenrose_eq_of_is hMP
  rw [hEq]
  exact ⟨hMP, isMoorePenrose_symm hIrr.1.1 hMP, hLX, hXL, hXJ, hJX⟩

/-! ### Lemma 3.10: Shift and Grounded Formulas for Effective Resistance -/

theorem loopless_shift_inv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian L) (hLL : IsLooplessLaplacian L) (δ : ℝ) (hδ : δ ≠ 0) :
    IsUnit (L + (δ / (n : ℝ)) • onesMat n).det ∧
    (L + (δ / (n : ℝ)) • onesMat n)⁻¹ = moorePenrose L + (1 / (δ * (n : ℝ))) • onesMat n := by
  have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr hIrr.2.nonempty
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have ⟨_, _, hLX, hXL, _, hJX⟩ := loopless_moorePenrose_props L hIrr hLL
  have hLJ : L * onesMat n = 0 := loopless_mul_onesMat L hLL
  have hJJ : onesMat n * onesMat n = (n : ℝ) • onesMat n := onesMat_mul_onesMat n
  have hprod : (L + (δ / (n : ℝ)) • onesMat n) *
      (moorePenrose L + (1 / (δ * (n : ℝ))) • onesMat n) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, hLX, hLJ, hJX, hJJ, smul_zero, smul_zero, add_zero,
      zero_add, smul_smul, smul_smul]
    have hc : δ / (n : ℝ) * (1 / (δ * (n : ℝ))) * (n : ℝ) = 1 / (n : ℝ) := by
      field_simp [hδ, hn_ne]
    rw [hc, sub_add_cancel]
  have hdet : IsUnit (L + (δ / (n : ℝ)) • onesMat n).det := by
    have hd : (L + (δ / (n : ℝ)) • onesMat n).det *
        (moorePenrose L + (1 / (δ * (n : ℝ))) • onesMat n).det = 1 := by
      rw [← Matrix.det_mul, hprod, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hd
  exact ⟨hdet, Matrix.inv_eq_right_inv hprod⟩

theorem dirichlet_inv_eq_pinv {m : ℕ} (_hm : 0 < m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hIrr : IsIrreducibleLaplacian L) (hLL : IsLooplessLaplacian L) :
    let L0 : Matrix (Fin m) (Fin m) ℝ := L.submatrix Fin.castSucc Fin.castSucc
    IsUnit L0.det ∧
    ∀ i j : Fin m,
      L0⁻¹ i j =
        moorePenrose L (Fin.castSucc i) (Fin.castSucc j) -
        moorePenrose L (Fin.castSucc i) (Fin.last m) -
        moorePenrose L (Fin.last m) (Fin.castSucc j) +
        moorePenrose L (Fin.last m) (Fin.last m) := by
  intro L0
  have hL0_eq : L0 = blockAA (Nat.le_succ m) L := by
    ext i j; rfl
  let α : Finset (Fin (m + 1)) := {Fin.last m}
  have hα : α.Nonempty := ⟨Fin.last m, Finset.mem_singleton_self _⟩
  let e : Fin m ≃ {i : Fin (m + 1) // i ∈ αᶜ} :=
    { toFun := fun i => ⟨Fin.castSucc i, by simp [α, Fin.castSucc_ne_last]⟩
      invFun := fun x => ⟨x.val.val, by
        have hx : x.val ≠ Fin.last m := by simpa [α] using Finset.mem_compl.mp x.property
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.val.isLt) (fun heq => hx (Fin.ext heq))⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun x => by ext; rfl }
  have hSub : L0 = (subMat L αᶜ αᶜ).submatrix e e := by
    ext i j; rfl
  have hUnit : IsUnit L0.det := by
    rw [hSub]
    exact submatrix_equiv_det_isUnit _ e (subMat_compl_det_isUnit L hIrr α hα)
  have ⟨_, _, hLX, _, _, _⟩ := loopless_moorePenrose_props L hIrr hLL
  refine ⟨hUnit, fun i j => ?_⟩
  let rhs : Fin (m + 1) → ℝ := Pi.single (Fin.castSucc j) 1 - Pi.single (Fin.last m) 1
  let u : Fin (m + 1) → ℝ := (moorePenrose L).mulVec rhs
  have hLu : L.mulVec u = rhs := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, hLX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      onesMat_mulVec_single_sub, smul_zero, sub_zero]
  let v : Fin m → ℝ := fun r => u (Fin.castSucc r) - u (Fin.last m)
  have hL0v : L0.mulVec v = Pi.single j 1 := by
    funext r
    have hrow : ∑ t : Fin (m + 1), L (Fin.castSucc r) t * u t = rhs (Fin.castSucc r) :=
      congrFun hLu (Fin.castSucc r)
    rw [Fin.sum_univ_castSucc] at hrow
    have hsum0 : ∑ t : Fin (m + 1), L (Fin.castSucc r) t = 0 := hLL.2 (Fin.castSucc r)
    rw [Fin.sum_univ_castSucc] at hsum0
    have hL0r : (L0.mulVec v) r =
        (∑ t : Fin m, L (Fin.castSucc r) (Fin.castSucc t) * u (Fin.castSucc t)) -
        (∑ t : Fin m, L (Fin.castSucc r) (Fin.castSucc t)) * u (Fin.last m) := by
      simp only [Matrix.mulVec, dotProduct, L0, Matrix.submatrix_apply, v, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_mul]
    have hmul0 : (∑ t : Fin m, L (Fin.castSucc r) (Fin.castSucc t)) * u (Fin.last m) =
        -(L (Fin.castSucc r) (Fin.last m) * u (Fin.last m)) := by
      have : ∑ t : Fin m, L (Fin.castSucc r) (Fin.castSucc t) =
          -L (Fin.castSucc r) (Fin.last m) := by linarith
      rw [this]; ring
    have hrhs : rhs (Fin.castSucc r) = (Pi.single j (1 : ℝ) : Fin m → ℝ) r := by
      simp only [rhs, Pi.sub_apply, Pi.single_apply, Fin.castSucc_ne_last, ↓reduceIte, sub_zero]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne : Fin.castSucc r ≠ Fin.castSucc j := fun heq => hrj (Fin.castSucc_injective m heq)
        simp [hrj, hne]
    rw [hL0r, hmul0, ← hrhs]
    linarith
  have hv_eq : v = L0⁻¹.mulVec (Pi.single j 1) := by
    have := congrArg L0⁻¹.mulVec hL0v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L0 hUnit, Matrix.one_mulVec] at this
    exact this
  have hvi : v i = L0⁻¹ i j := by
    have := congrFun hv_eq i
    simpa [Matrix.mulVec_single] using this
  have hui : u (Fin.castSucc i) =
      moorePenrose L (Fin.castSucc i) (Fin.castSucc j) -
        moorePenrose L (Fin.castSucc i) (Fin.last m) := by
    simp [u, rhs, Matrix.mulVec_sub, Matrix.mulVec_single]
  have hul : u (Fin.last m) =
      moorePenrose L (Fin.last m) (Fin.castSucc j) -
        moorePenrose L (Fin.last m) (Fin.last m) := by
    simp [u, rhs, Matrix.mulVec_sub, Matrix.mulVec_single]
  have : v i = u (Fin.castSucc i) - u (Fin.last m) := rfl
  rw [← hvi, this, hui, hul]
  ring

theorem effRes_expand {m : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m m ℝ) (hSym : (moorePenrose Q).IsSymm) (i j : m) :
    effRes Q i j = moorePenrose Q i i + moorePenrose Q j j - 2 * moorePenrose Q i j := by
  have hs : moorePenrose Q j i = moorePenrose Q i j := congrFun (congrFun hSym i) j
  simp only [effRes, Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub, sub_dotProduct,
    single_dotProduct, one_mul, Matrix.col_apply, hs]
  ring
theorem effRes_kronRed_invariant {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q) (i j : Fin k) :
    effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = effRes (kronRed h Q) i j := by
  have hRedIrr := kronRed_irreducible h hk Q hIrr
  have hUnitBB := blockBB_det_isUnit h hk Q hIrr
  let xFull : Fin n → ℝ := Pi.single (boundaryEmbed h i) 1 - Pi.single (boundaryEmbed h j) 1
  let xRed : Fin k → ℝ := Pi.single i 1 - Pi.single j 1
  have hQ_solve : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hMIrr : IsIrreducibleLaplacian M) (a b : Fin n),
      M.mulVec ((moorePenrose M).mulVec (Pi.single a 1 - Pi.single b 1)) =
        Pi.single a 1 - Pi.single b 1 := by
    intro M hMIrr a b
    by_cases hSL : IsStrictlyLoopyLaplacian M
    · have hPD := strictlyLoopy_posDef M hMIrr hSL
      have hU : IsUnit M.det :=
        (Matrix.isUnit_iff_isUnit_det M).mp (hPD.posSemidef.posDef_iff_isUnit.mp hPD)
      rw [moorePenrose_eq_inv M hU, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hU,
        Matrix.one_mulVec]
    · have hLL : IsLooplessLaplacian M := by
        refine ⟨hMIrr.1, fun r => ?_⟩
        refine le_antisymm ?_ (hMIrr.1.2.2 r)
        by_contra hpos; push Not at hpos
        exact hSL ⟨hMIrr.1, r, hpos⟩
      have ⟨_, _, hMX, _, _, _⟩ := loopless_moorePenrose_props M hMIrr hLL
      rw [Matrix.mulVec_mulVec, hMX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        onesMat_mulVec_single_sub, smul_zero, sub_zero]
  have hRed_solve : (kronRed h Q).mulVec ((moorePenrose (kronRed h Q)).mulVec xRed) = xRed := by
    by_cases hSL : IsStrictlyLoopyLaplacian (kronRed h Q)
    · have hPD := strictlyLoopy_posDef _ hRedIrr hSL
      have hU : IsUnit (kronRed h Q).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hPD.posSemidef.posDef_iff_isUnit.mp hPD)
      rw [moorePenrose_eq_inv _ hU, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
        Matrix.one_mulVec]
    · have hLL : IsLooplessLaplacian (kronRed h Q) := by
        refine ⟨hRedIrr.1, fun r => ?_⟩
        refine le_antisymm ?_ (hRedIrr.1.2.2 r)
        by_contra hpos; push Not at hpos
        exact hSL ⟨hRedIrr.1, r, hpos⟩
      have ⟨_, _, hMX, _, _, _⟩ := loopless_moorePenrose_props _ hRedIrr hLL
      rw [Matrix.mulVec_mulVec, hMX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        onesMat_mulVec_single_sub, smul_zero, sub_zero]
  let vFull : Fin n → ℝ := (moorePenrose Q).mulVec xFull
  have hQv : Q.mulVec vFull = xFull := hQ_solve Q hIrr (boundaryEmbed h i) (boundaryEmbed h j)
  let vA : Fin k → ℝ := fun r => vFull (boundaryEmbed h r)
  let vB : Fin (n - k) → ℝ := fun r => vFull (interiorEmbed h r)
  have hsplit_sum : ∀ f : Fin n → ℝ,
      (∑ t : Fin n, f t) =
        (∑ r : Fin k, f (boundaryEmbed h r)) + (∑ r : Fin (n - k), f (interiorEmbed h r)) := by
    intro f
    rw [sum_fin_split (initFinset h) f,
      ← Fintype.sum_equiv (boundaryEquiv h) _ _ fun _ => rfl,
      ← Fintype.sum_equiv (interiorEquiv h) _ _ fun _ => rfl]
    rfl
  have hEqB : (blockBA h Q).mulVec vA + (blockBB h Q).mulVec vB = 0 := by
    funext r
    have h0 := congrFun hQv (interiorEmbed h r)
    have hrhs : xFull (interiorEmbed h r) = 0 := by
      have h1 : interiorEmbed h r ≠ boundaryEmbed h i := by
        intro heq; have hv := congrArg Fin.val heq
        simp only [boundaryEmbed, interiorEmbed] at hv; omega
      have h2 : interiorEmbed h r ≠ boundaryEmbed h j := by
        intro heq; have hv := congrArg Fin.val heq
        simp only [boundaryEmbed, interiorEmbed] at hv; omega
      simp [xFull, h1, h2]
    rw [hrhs] at h0
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, blockBA, blockBB,
      Matrix.submatrix_apply, vA, vB] at h0 ⊢
    rw [← hsplit_sum (fun t => Q (interiorEmbed h r) t * vFull t)]
    exact h0
  have hEqA : (blockAA h Q).mulVec vA + (blockAB h Q).mulVec vB = xRed := by
    funext r
    have h0 := congrFun hQv (boundaryEmbed h r)
    have hrhs : xFull (boundaryEmbed h r) = xRed r := by
      have hri : boundaryEmbed h r = boundaryEmbed h i ↔ r = i :=
        ⟨fun heq => Fin.ext (by simpa [boundaryEmbed] using congrArg Fin.val heq), fun heq => by rw [heq]⟩
      have hrj : boundaryEmbed h r = boundaryEmbed h j ↔ r = j :=
        ⟨fun heq => Fin.ext (by simpa [boundaryEmbed] using congrArg Fin.val heq), fun heq => by rw [heq]⟩
      simp [xFull, xRed, Pi.single_apply, hri, hrj]
    rw [hrhs] at h0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, blockAA, blockAB,
      Matrix.submatrix_apply, vA, vB] at h0 ⊢
    rw [← hsplit_sum (fun t => Q (boundaryEmbed h r) t * vFull t)]
    exact h0
  have hvB : vB = -((blockBB h Q)⁻¹ * blockBA h Q).mulVec vA := by
    have h1 : (blockBB h Q).mulVec vB = -((blockBA h Q).mulVec vA) :=
      eq_neg_of_add_eq_zero_right hEqB
    have h2 := congrArg (blockBB h Q)⁻¹.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnitBB, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h2
    exact h2
  have hQred_vA : (kronRed h Q).mulVec vA = xRed := by
    rw [← hEqA, hvB, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    unfold kronRed
    rw [Matrix.sub_mulVec, sub_eq_add_neg]
  let uA : Fin k → ℝ := (moorePenrose (kronRed h Q)).mulVec xRed
  have hdiff_zero : (kronRed h Q).mulVec (vA - uA) = 0 := by
    rw [Matrix.mulVec_sub, hQred_vA, hRed_solve, sub_self]
  have hconst : ∀ a b : Fin k, (vA - uA) a = (vA - uA) b :=
    quadForm_irreducible_const (kronRed h Q) hRedIrr (vA - uA) (by rw [hdiff_zero, dotProduct_zero])
  have hdot_eq : dotProduct xRed vA = dotProduct xRed uA := by
    have h0 : dotProduct xRed (vA - uA) = 0 := by
      simp only [xRed, sub_dotProduct, single_dotProduct, one_mul]
      linarith [hconst i j]
    rw [dotProduct_sub] at h0
    linarith
  have hFull_eq : dotProduct xFull vFull = dotProduct xRed vA := by
    simp only [xFull, xRed, sub_dotProduct, single_dotProduct, one_mul, vA]
  exact hFull_eq.trans hdot_eq

theorem effRes_augmented_invariant {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) (i j : Fin n) :
    let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
    dotProduct v (Q⁻¹.mulVec v) = effRes (augmentedLaplacian Q) (Fin.castSucc i) (Fin.castSucc j) := by
  intro v
  have hAugIrr := augmentedLaplacian_isIrreducible Q hIrr hSL
  have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
  have ⟨_, hAugSym, _, _, _, _⟩ := loopless_moorePenrose_props _ hAugIrr hAugLL
  have ⟨_, hDir⟩ := dirichlet_inv_eq_pinv hn (augmentedLaplacian Q) hAugIrr hAugLL
  have hSubQ : (augmentedLaplacian Q).submatrix Fin.castSucc Fin.castSucc = Q := by
    ext a b; simp [augmentedLaplacian]
  rw [hSubQ] at hDir
  have hQSym : Q⁻¹.IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hIrr.1.1]
  have hLHS : dotProduct v (Q⁻¹.mulVec v) = Q⁻¹ i i + Q⁻¹ j j - 2 * Q⁻¹ i j := by
    have hs : Q⁻¹ j i = Q⁻¹ i j := congrFun (congrFun hQSym i) j
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub, sub_dotProduct,
      single_dotProduct, one_mul, Matrix.col_apply, hs]
    ring
  rw [hLHS, effRes_expand _ hAugSym, hDir i i, hDir j j, hDir i j]
  have hs1 : moorePenrose (augmentedLaplacian Q) (Fin.last n) (Fin.castSucc i) =
      moorePenrose (augmentedLaplacian Q) (Fin.castSucc i) (Fin.last n) :=
    congrFun (congrFun hAugSym (Fin.castSucc i)) (Fin.last n)
  have hs2 : moorePenrose (augmentedLaplacian Q) (Fin.last n) (Fin.castSucc j) =
      moorePenrose (augmentedLaplacian Q) (Fin.castSucc j) (Fin.last n) :=
    congrFun (congrFun hAugSym (Fin.castSucc j)) (Fin.last n)
  linarith

theorem effRes_strictlyLoopy_le_loopless {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) (i j : Fin n) :
    effRes Q i j ≤ effRes (looplessOf Q) i j := by
  let L := looplessOf Q
  have hLIrr := looplessOf_irreducible Q hIrr
  have hLLL := looplessOf_isLoopless Q hIrr.1
  have hQPD := strictlyLoopy_posDef Q hIrr hSL
  have hQUnit : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp (hQPD.posSemidef.posDef_iff_isUnit.mp hQPD)
  have ⟨_, _, hLX, _, _, _⟩ := loopless_moorePenrose_props L hLIrr hLLL
  let x : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  let v : Fin n → ℝ := Q⁻¹.mulVec x
  let u : Fin n → ℝ := (moorePenrose L).mulVec x
  have hQv : Q.mulVec v = x := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQUnit, Matrix.one_mulVec]
  have hLu : L.mulVec u = x := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, hLX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      onesMat_mulVec_single_sub, smul_zero, sub_zero]
  have hLHS : effRes Q i j = dotProduct v (Q.mulVec v) := by
    simp only [effRes, moorePenrose_eq_inv Q hQUnit]
    rw [hQv, dotProduct_comm]
  have hRHS : effRes L i j = dotProduct u (L.mulVec u) := by
    simp only [effRes]
    rw [hLu, dotProduct_comm]
  rw [hLHS, hRHS]
  let a := dotProduct v (L.mulVec v)
  let b := dotProduct v (L.mulVec u)
  let c := dotProduct u (L.mulVec u)
  have hb_eq : dotProduct v (Q.mulVec v) = b := by
    dsimp [b]; rw [hQv, hLu]
  rw [hb_eq]
  have ha_nn : 0 ≤ a := quadForm_loopy_nonneg L hLIrr.1 v
  have hc_nn : 0 ≤ c := quadForm_loopy_nonneg L hLIrr.1 u
  have ha_le_b : a ≤ b := by
    rw [← hb_eq]
    have hdiff : dotProduct v (Q.mulVec v) - dotProduct v (L.mulVec v) =
        ∑ r : Fin n, (∑ s : Fin n, Q r s) * (v r) ^ 2 := by
      have hQL : Q - L = Matrix.diagonal (fun r => ∑ s : Fin n, Q r s) := by
        ext r s; simp [L, looplessOf, Matrix.diagonal]
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, hQL]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hnn : 0 ≤ ∑ r : Fin n, (∑ s : Fin n, Q r s) * (v r) ^ 2 :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hIrr.1.2.2 r) (sq_nonneg _)
    linarith
  have hsymL : dotProduct u (L.mulVec v) = b := by
    dsimp [b]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLIrr.1.1, dotProduct_comm]
  have hCS : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · have hLv0 : L.mulVec v = 0 := by
        have hPSD := loopyLaplacian_posSemidef L hLIrr.1
        exact (hPSD.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa using ha0)
      have hb0 : b = 0 := by
        rw [← hsymL, hLv0, dotProduct_zero]
      rw [ha0, hb0]; norm_num
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      let z : Fin n → ℝ := b • v - a • u
      have hz_nn : 0 ≤ dotProduct z (L.mulVec z) := quadForm_loopy_nonneg L hLIrr.1 z
      have hz_exp : dotProduct z (L.mulVec z) = a * (a * c - b ^ 2) := by
        dsimp [z]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
          sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul]
        dsimp only [a, b, c] at hsymL ⊢
        rw [hsymL]
        ring
      rw [hz_exp] at hz_nn
      have h1 : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hz_nn ha_pos
      linarith
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hb0 : b = 0 := by
      rw [← ha0, zero_mul] at hCS
      exact sq_eq_zero_iff.mp (le_antisymm hCS (sq_nonneg b))
    linarith
  · have h1 : a * b ≤ b ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ha_le_b (le_trans ha_nn ha_le_b)
    exact le_of_mul_le_mul_left (le_trans h1 hCS) ha_pos

/-! ### Lemma 3.11: Impedance and Effective Resistance Matrix -/

theorem loopless_pinv_from_effRes {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian L) (hLL : IsLooplessLaplacian L) (i j : Fin n) :
    moorePenrose L i j =
      -(1 / 2 : ℝ) * (effRes L i j -
        (1 / (n : ℝ)) * ∑ k : Fin n, (effRes L i k + effRes L j k) +
        (1 / ((n : ℝ) ^ 2)) * ∑ k : Fin n, ∑ l : Fin n, effRes L k l) := by
  have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr hIrr.2.nonempty
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have ⟨_, hSym, _, _, hXJ, _⟩ := loopless_moorePenrose_props L hIrr hLL
  have hrow0 : ∀ a : Fin n, ∑ k : Fin n, moorePenrose L a k = 0 := by
    intro a
    have h0 := congrFun (congrFun hXJ a) a
    simpa [Matrix.mul_apply, onesMat] using h0
  let P := moorePenrose L
  let T : ℝ := ∑ k : Fin n, P k k
  have hsum_row : ∀ a : Fin n, ∑ k : Fin n, effRes L a k = (n : ℝ) * P a a + T := by
    intro a
    simp_rw [effRes_expand L hSym]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hrow0 a, mul_zero, sub_zero]
    rfl
  have hsum_all : ∑ k : Fin n, ∑ l : Fin n, effRes L k l = 2 * (n : ℝ) * T := by
    simp_rw [hsum_row, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [T]; ring
  have hsum_pair : ∑ k : Fin n, (effRes L i k + effRes L j k) =
      (n : ℝ) * P i i + (n : ℝ) * P j j + 2 * T := by
    rw [Finset.sum_add_distrib, hsum_row i, hsum_row j]; ring
  rw [effRes_expand L hSym i j, hsum_pair, hsum_all]
  change P i j = _
  field_simp [hn_ne]
  ring

theorem strictlyLoopy_inv_from_effRes {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) (i j : Fin n) :
    Q⁻¹ i j =
      (1 / 2 : ℝ) * (effRes (augmentedLaplacian Q) (Fin.castSucc i) (Fin.last n) +
        effRes (augmentedLaplacian Q) (Fin.castSucc j) (Fin.last n) -
        effRes (augmentedLaplacian Q) (Fin.castSucc i) (Fin.castSucc j)) := by
  have hAugIrr := augmentedLaplacian_isIrreducible Q hIrr hSL
  have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
  have ⟨_, hAugSym, _, _, _, _⟩ := loopless_moorePenrose_props _ hAugIrr hAugLL
  have ⟨_, hDir⟩ := dirichlet_inv_eq_pinv hn (augmentedLaplacian Q) hAugIrr hAugLL
  have hSubQ : (augmentedLaplacian Q).submatrix Fin.castSucc Fin.castSucc = Q := by
    ext a b; simp [augmentedLaplacian]
  rw [hSubQ] at hDir
  rw [hDir i j, effRes_expand _ hAugSym, effRes_expand _ hAugSym, effRes_expand _ hAugSym]
  have hs : moorePenrose (augmentedLaplacian Q) (Fin.last n) (Fin.castSucc j) =
      moorePenrose (augmentedLaplacian Q) (Fin.castSucc j) (Fin.last n) :=
    congrFun (congrFun hAugSym (Fin.castSucc j)) (Fin.last n)
  linarith

/-! ### Lemma 3.14: Uniform Laplacian Matrices and their Inverses -/

def uniformLaplacian (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) +
    b • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem completeL_mul_self (n : ℕ) :
    ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) *
      ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) =
    (n : ℝ) • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    onesMat_mul_onesMat n, smul_smul, smul_sub, smul_smul]
  abel
theorem uniformLaplacian_loopless_pinv (n : ℕ) (a : ℝ) (ha : 0 < a) :
    let Q := uniformLaplacian n a 0
    moorePenrose Q = (1 / ((n : ℝ) ^ 2 * a ^ 2)) • Q ∧
    moorePenrose Q = (1 / ((n : ℝ) ^ 2 * a)) •
      ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) := by
  intro Q
  by_cases hn0 : n = 0
  · subst hn0
    constructor <;> (ext i j; exact Fin.elim0 i)
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have ha_ne : a ≠ 0 := ne_of_gt ha
    let M : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n
    have hMM : M * M = (n : ℝ) • M := completeL_mul_self n
    have hMsym : M.IsSymm := by
      unfold Matrix.IsSymm M
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, onesMat_isSymm n]
    have hQ : Q = a • M := by simp [Q, uniformLaplacian, M]
    let X : Matrix (Fin n) (Fin n) ℝ := (1 / ((n : ℝ) ^ 2 * a)) • M
    have hQX : Q * X = ((1 : ℝ) / n) • M := by
      rw [hQ]; dsimp [X]
      rw [Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
      congr 1; field_simp [hn_ne, ha_ne]
    have hXQ : X * Q = ((1 : ℝ) / n) • M := by
      rw [hQ]; dsimp [X]
      rw [Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
      congr 1; field_simp [hn_ne, ha_ne]
    have hMP : IsMoorePenrose Q X := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hQX, hQ, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
        congr 1; field_simp [hn_ne]
      · rw [hXQ]; dsimp [X]
        rw [Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
        congr 1; field_simp [hn_ne, ha_ne]
      · rw [hQX, Matrix.transpose_smul, hMsym]
      · rw [hXQ, Matrix.transpose_smul, hMsym]
    have hEq : moorePenrose Q = X := moorePenrose_eq_of_is hMP
    have hX2 : X = (1 / ((n : ℝ) ^ 2 * a ^ 2)) • Q := by
      rw [hQ]; dsimp [X]; rw [smul_smul]
      congr 1; field_simp [hn_ne, ha_ne]
    exact ⟨hEq.trans hX2, hEq⟩

theorem uniformLaplacian_loopy_inv (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let Q := uniformLaplacian n a b
    IsUnit Q.det ∧
    Q⁻¹ = -(a / (b * (a * (n : ℝ) + b))) •
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) +
      (1 / b) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    (∀ i j : Fin n, 0 < Q⁻¹ i j) := by
  intro Q
  have hden : a * (n : ℝ) + b ≠ 0 := by
    have : 0 ≤ a * (n : ℝ) := mul_nonneg (le_of_lt ha) (Nat.cast_nonneg n)
    linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb
  let M : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n
  have hMM : M * M = (n : ℝ) • M := completeL_mul_self n
  let X : Matrix (Fin n) (Fin n) ℝ :=
    -(a / (b * (a * (n : ℝ) + b))) • M + (1 / b) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hQX : Q * X = 1 := by
    change (a • M + b • 1) * (-(a / (b * (a * (n : ℝ) + b))) • M + (1 / b) • 1) = 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hMM, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
    simp only [smul_smul]
    have hcoeffM :
        a * (-(a / (b * (a * (n : ℝ) + b))) * (n : ℝ)) + a * (1 / b) +
          b * -(a / (b * (a * (n : ℝ) + b))) = 0 := by
      field_simp [hb_ne, hden]; ring
    have hcoeffI : b * (1 / b) = 1 := by field_simp [hb_ne]
    calc
      (a * (-(a / (b * (a * (n : ℝ) + b))) * (n : ℝ))) • M + (a * (1 / b)) • M +
          ((b * -(a / (b * (a * (n : ℝ) + b)))) • M + (b * (1 / b)) • (1 : Matrix (Fin n) (Fin n) ℝ))
        = (a * (-(a / (b * (a * (n : ℝ) + b))) * (n : ℝ)) + a * (1 / b) +
            b * -(a / (b * (a * (n : ℝ) + b)))) • M +
          (b * (1 / b)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [add_smul, add_smul]; abel
      _ = 1 := by rw [hcoeffM, hcoeffI, zero_smul, zero_add, one_smul]
  have hUnit : IsUnit Q.det := by
    have hd : Q.det * X.det = 1 := by rw [← Matrix.det_mul, hQX, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hd
  have hInv : Q⁻¹ = X := Matrix.inv_eq_right_inv hQX
  refine ⟨hUnit, hInv, fun i j => ?_⟩
  rw [hInv]
  have hden_pos : 0 < b * (a * (n : ℝ) + b) :=
    mul_pos hb (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  by_cases hij : i = j
  · subst hij
    simp only [X, M, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
    have heq : -(a / (b * (a * (n : ℝ) + b))) * ((n : ℝ) - 1) + 1 / b =
        (a + b) / (b * (a * (n : ℝ) + b)) := by
      field_simp [hb_ne, hden]; ring
    rw [heq]
    exact div_pos (by linarith) hden_pos
  · simp only [X, M, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      onesMat, Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub, add_zero]
    have heq : -(a / (b * (a * (n : ℝ) + b))) * -1 = a / (b * (a * (n : ℝ) + b)) := by ring
    rw [heq]
    exact div_pos ha hden_pos

theorem uniformLaplacian_augmented_pinv (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let Q := uniformLaplacian n a b
    let d : ℝ := 1 / (b * ((n : ℝ) + 1) ^ 2)
    let c : ℝ := -d * (a - ((n : ℝ) + 2) * b) / (a * (n : ℝ) + b)
    moorePenrose (augmentedLaplacian Q) = augmentedLaplacian (uniformLaplacian n c d) := by
  intro Q d c
  have hden : a * (n : ℝ) + b ≠ 0 := by
    have : 0 ≤ a * (n : ℝ) := mul_nonneg (le_of_lt ha) (Nat.cast_nonneg n)
    linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hQrow : ∀ i : Fin n, adjOf Q i i = b := by
    intro i
    simp only [adjOf, ↓reduceIte, Q, uniformLaplacian, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, onesMat, Matrix.of_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hXrow : ∀ i : Fin n, adjOf (uniformLaplacian n c d) i i = d := by
    intro i
    simp only [adjOf, ↓reduceIte, uniformLaplacian, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, onesMat, Matrix.of_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  let Qhat := augmentedLaplacian Q
  let Xhat := augmentedLaplacian (uniformLaplacian n c d)
  have hQhat_sym : Qhat.IsSymm := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · rfl
    · simp [Qhat, augmentedLaplacian]
    · simp [Qhat, augmentedLaplacian]
    · simp only [Qhat, Matrix.transpose_apply, augmentedLaplacian_castSucc_castSucc, Q,
        uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        onesMat, Matrix.of_apply, eq_comm]
  have hXhat_sym : Xhat.IsSymm := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · rfl
    · simp [Xhat, augmentedLaplacian]
    · simp [Xhat, augmentedLaplacian]
    · simp only [Xhat, Matrix.transpose_apply, augmentedLaplacian_castSucc_castSucc,
        uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        onesMat, Matrix.of_apply, eq_comm]
  have hQhat_J : Qhat * onesMat (n + 1) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, onesMat, Matrix.of_apply, mul_one, Matrix.zero_apply]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [Qhat, augmentedLaplacian_last_castSucc, augmentedLaplacian_last_last]
    · simp [Qhat, augmentedLaplacian_castSucc_castSucc, augmentedLaplacian_castSucc_last, adjOf]
  have hXhat_J : Xhat * onesMat (n + 1) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, onesMat, Matrix.of_apply, mul_one, Matrix.zero_apply]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [Xhat, augmentedLaplacian_last_castSucc, augmentedLaplacian_last_last]
    · simp [Xhat, augmentedLaplacian_castSucc_castSucc, augmentedLaplacian_castSucc_last, adjOf]
  have hJ_Qhat : onesMat (n + 1) * Qhat = 0 := by
    have := congrArg Matrix.transpose hQhat_J
    rw [Matrix.transpose_mul, onesMat_isSymm, hQhat_sym, Matrix.transpose_zero] at this
    exact this
  have hJ_Xhat : onesMat (n + 1) * Xhat = 0 := by
    have := congrArg Matrix.transpose hXhat_J
    rw [Matrix.transpose_mul, onesMat_isSymm, hXhat_sym, Matrix.transpose_zero] at this
    exact this
  have hQX : Qhat * Xhat = 1 - (1 / ((n : ℝ) + 1)) • onesMat (n + 1) := by
    have hcoeff1 : (a * c * (n : ℝ) + a * d + b * c - b * d) = 1 / ((n : ℝ) + 1) := by
      dsimp [c, d]; field_simp [hb_ne, hden, hn1_ne]; ring
    have hcoeff2 : ((n : ℝ) + 1) * b * d = 1 / ((n : ℝ) + 1) := by
      dsimp [d]; field_simp [hb_ne, hn1_ne]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, onesMat, Matrix.of_apply,
      smul_eq_mul, mul_one]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Qhat, Xhat, augmentedLaplacian_last_castSucc, augmentedLaplacian_castSucc_last,
          augmentedLaplacian_last_last, hQrow, hXrow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq]
        dsimp [d]; field_simp [hb_ne, hn1_ne]; ring
      · simp only [Qhat, Xhat, augmentedLaplacian_last_castSucc, augmentedLaplacian_last_last,
          augmentedLaplacian_castSucc_castSucc, hQrow, hXrow,
          Matrix.one_apply_ne (Fin.castSucc_ne_last j').symm, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hsum : ∑ k : Fin n, -b * uniformLaplacian n c d k j' = -b * d := by
          rw [← Finset.mul_sum]
          have hcol : ∑ k : Fin n, uniformLaplacian n c d k j' = d := by
            have hsym : ∀ k, uniformLaplacian n c d k j' = uniformLaplacian n c d j' k := fun k => by
              simp [uniformLaplacian, Matrix.one_apply, onesMat, eq_comm]
            simp_rw [hsym]
            simpa [adjOf] using hXrow j'
          rw [hcol]
        rw [hsum]
        dsimp [d]; field_simp [hb_ne, hn1_ne]; ring
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Qhat, Xhat, augmentedLaplacian_castSucc_castSucc, augmentedLaplacian_castSucc_last,
          augmentedLaplacian_last_last, hQrow, hXrow, Matrix.one_apply_ne (Fin.castSucc_ne_last i'),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum : ∑ k : Fin n, Q i' k * -d = b * -d := by
          rw [← Finset.sum_mul]
          have : ∑ k : Fin n, Q i' k = b := by simpa [adjOf] using hQrow i'
          rw [this]
        rw [hsum]
        dsimp [d]; field_simp [hb_ne, hn1_ne]; ring
      · simp only [Qhat, Xhat, augmentedLaplacian_castSucc_castSucc, augmentedLaplacian_castSucc_last,
          augmentedLaplacian_last_castSucc, hQrow, hXrow]
        have hmulQ : ∑ k : Fin n, Q i' k * uniformLaplacian n c d k j' =
            (Q * uniformLaplacian n c d) i' j' := rfl
        rw [hmulQ]
        let M : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n
        have hMM : M * M = (n : ℝ) • M := completeL_mul_self n
        have hprod : Q * uniformLaplacian n c d =
            (a * c * (n : ℝ) + a * d + b * c) • M + (b * d) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          change (a • M + b • 1) * (c • M + d • 1) = _
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, hMM, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
          simp only [smul_smul]
          rw [add_smul, add_smul]
          have h1 : (a * (c * (n : ℝ))) • M = (a * c * (n : ℝ)) • M := by ring_nf
          rw [h1]; abel
        rw [hprod]
        simp only [Matrix.add_apply, Matrix.smul_apply, M, Matrix.sub_apply, onesMat,
          Matrix.of_apply, smul_eq_mul]
        by_cases hij : i' = j'
        · subst hij
          simp only [Matrix.one_apply_eq, mul_one]
          dsimp [c, d]; field_simp [hb_ne, hden, hn1_ne]; ring
        · have hne : Fin.castSucc i' ≠ Fin.castSucc j' := fun h => hij (Fin.castSucc_injective n h)
          simp only [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne, mul_zero, zero_sub]
          dsimp [c, d]; field_simp [hb_ne, hden, hn1_ne]; ring
  have hXQ : Xhat * Qhat = 1 - (1 / ((n : ℝ) + 1)) • onesMat (n + 1) := by
    have := congrArg Matrix.transpose hQX
    rw [Matrix.transpose_mul, hQhat_sym, hXhat_sym, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, onesMat_isSymm] at this
    exact this
  have hMP : IsMoorePenrose Qhat Xhat := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQX, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJ_Qhat, smul_zero, sub_zero]
    · rw [hXQ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJ_Xhat, smul_zero, sub_zero]
    · rw [hQX, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, onesMat_isSymm]
    · rw [hXQ, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, onesMat_isSymm]
  exact moorePenrose_eq_of_is hMP

/-! ### Theorem 3.12: Equivalence of Uniformity in Effective Resistance and Kron Reduction -/

theorem uniform_loopless_equiv {k n : ℕ} (h : k ≤ n) (hk2 : 2 ≤ k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hLL : IsLooplessLaplacian Q) :
    ((∃ r > 0, ∀ i j : Fin k, i ≠ j → effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = r) ↔
      (∃ a > 0, ∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a)) ∧
    (∀ r > 0, ∀ a > 0,
      (∀ i j : Fin k, i ≠ j → effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = r) →
      (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) →
      r = 2 / ((k : ℝ) * a)) := by
  have hk : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRedIrr := kronRed_irreducible h hk Q hIrr
  have hRedLL := kronRed_isLooplessLaplacian h hk Q hIrr hLL
  have hinv_res : ∀ i j : Fin k, effRes Q (boundaryEmbed h i) (boundaryEmbed h j) =
      effRes (kronRed h Q) i j := fun i j => effRes_kronRed_invariant h hk Q hIrr i j
  have h2_to_1 : ∀ a > 0, (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) →
      ∀ i j : Fin k, i ≠ j →
        effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = 2 / ((k : ℝ) * a) := by
    intro a ha hAdj i j hij
    have hQred_eq : kronRed h Q = uniformLaplacian k a 0 := by
      ext u v
      by_cases huv : u = v
      · subst huv
        have hrow := hRedLL.2 u
        have hsum_off : ∑ w ∈ Finset.univ.erase u, kronRed h Q u w = -(((k : ℝ) - 1) * a) := by
          have hterm : ∀ w ∈ Finset.univ.erase u, kronRed h Q u w = -a := by
            intro w hw
            have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
            have h1 := hAdj u w hne
            simp only [adjOf, hne, ↓reduceIte] at h1
            linarith
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
          ring
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hsum_off] at hrow
        simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, onesMat, Matrix.of_apply, smul_eq_mul, mul_one, add_zero]
        linarith
      · have h1 := hAdj u v huv
        simp only [adjOf, huv, ↓reduceIte] at h1
        simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_ne huv, onesMat, Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub,
          add_zero]
        linarith
    rw [hinv_res i j, hQred_eq]
    have ⟨_, hpinv⟩ := uniformLaplacian_loopless_pinv k a ha
    have hSym : (moorePenrose (uniformLaplacian k a 0)).IsSymm := by
      rw [hpinv]
      unfold Matrix.IsSymm
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        onesMat_isSymm k]
    rw [effRes_expand _ hSym i j, hpinv]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne hij,
      onesMat, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, zero_sub]
    field_simp [hk_ne, ne_of_gt ha]
    ring
  have h1_to_2 : ∀ r > 0,
      (∀ i j : Fin k, i ≠ j → effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = r) →
      ∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = 2 / ((k : ℝ) * r) := by
    intro r hr hRes
    have hRedRes : ∀ u v : Fin k, u ≠ v → effRes (kronRed h Q) u v = r := fun u v huv => by
      rw [← hinv_res u v]; exact hRes u v huv
    have hRedRes0 : ∀ u : Fin k, effRes (kronRed h Q) u u = 0 := fun u => by simp [effRes]
    have hsum_row : ∀ u : Fin k, ∑ w : Fin k, effRes (kronRed h Q) u w = ((k : ℝ) - 1) * r := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hRedRes0 u, zero_add]
      have hterm : ∀ w ∈ Finset.univ.erase u, effRes (kronRed h Q) u w = r :=
        fun w hw => hRedRes u w (Finset.ne_of_mem_erase hw).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_all : ∑ u : Fin k, ∑ w : Fin k, effRes (kronRed h Q) u w =
        (k : ℝ) * ((k : ℝ) - 1) * r := by
      simp_rw [hsum_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hPinv_eq : moorePenrose (kronRed h Q) =
        uniformLaplacian k (r / (2 * (k : ℝ))) 0 := by
      ext u v
      rw [loopless_pinv_from_effRes (kronRed h Q) hRedIrr hRedLL u v,
        Finset.sum_add_distrib, hsum_row u, hsum_row v, hsum_all]
      by_cases huv : u = v
      · subst huv
        rw [hRedRes0 u]
        simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, onesMat, Matrix.of_apply, smul_eq_mul, mul_one, add_zero]
        field_simp [hk_ne]; ring
      · rw [hRedRes u v huv]
        simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_ne huv, onesMat, Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub,
          add_zero]
        field_simp [hk_ne]; ring
    have ha_pos : 0 < 2 / ((k : ℝ) * r) := by positivity
    have hQred_eq : kronRed h Q = uniformLaplacian k (2 / ((k : ℝ) * r)) 0 := by
      have ⟨hMP1, _, _, _, _, _⟩ := loopless_moorePenrose_props (kronRed h Q) hRedIrr hRedLL
      have hMP_swap : IsMoorePenrose (moorePenrose (kronRed h Q)) (kronRed h Q) :=
        isMoorePenrose_comm_swap hMP1
      have hQ1 : kronRed h Q = moorePenrose (moorePenrose (kronRed h Q)) :=
        (moorePenrose_eq_of_is hMP_swap).symm
      rw [hQ1, hPinv_eq]
      have ⟨_, hpinv2⟩ := uniformLaplacian_loopless_pinv k (r / (2 * (k : ℝ))) (by positivity)
      rw [hpinv2]
      ext u v
      simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, onesMat, Matrix.of_apply, smul_eq_mul, zero_mul, add_zero]
      have hc : 1 / ((k : ℝ) ^ 2 * (r / (2 * (k : ℝ)))) = 2 / ((k : ℝ) * r) := by
        field_simp [hk_ne, ne_of_gt hr]
      rw [hc]
    intro i j hij
    rw [hQred_eq]
    simp only [adjOf, hij, ↓reduceIte, uniformLaplacian, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_ne hij, onesMat, Matrix.of_apply, smul_eq_mul,
      mul_zero, zero_sub, add_zero]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, hr, hRes⟩
    exact ⟨2 / ((k : ℝ) * r), by positivity, h1_to_2 r hr hRes⟩
  · rintro ⟨a, ha, hAdj⟩
    exact ⟨2 / ((k : ℝ) * a), by positivity, h2_to_1 a ha hAdj⟩
  · intro r hr a ha hRes hAdj
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    have h1 := hRes ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have h2 := h2_to_1 a ha hAdj ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    linarith

theorem uniform_strictlyLoopy_equiv {k n : ℕ} (h : k ≤ n) (hk2 : 2 ≤ k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (hSL : IsStrictlyLoopyLaplacian Q) :
    (((∃ r > 0, ∀ i j : Fin k, i ≠ j →
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
          (Fin.castSucc (boundaryEmbed h j)) = r) ∧
      (∃ g > 0, ∀ i : Fin k,
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) = g)) ↔
      (∃ a > 0, ∃ b ≥ 0,
        (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) ∧
        (∀ i : Fin k, adjOf (kronRed h Q) i i = b))) ∧
    (∀ r > 0, ∀ g > 0, ∀ a > 0, ∀ b ≥ 0,
      (∀ i j : Fin k, i ≠ j →
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
          (Fin.castSucc (boundaryEmbed h j)) = r) →
      (∀ i : Fin k,
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) = g) →
      (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) →
      (∀ i : Fin k, adjOf (kronRed h Q) i i = b) →
      r = 2 / ((k : ℝ) * a + b) ∧ g = (a + b) / (b * (a * (k : ℝ) + b))) := by
  have hk : 0 < k := by omega
  have hn : 0 < n := lt_of_lt_of_le hk h
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRedIrr := kronRed_irreducible h hk Q hIrr
  have hRedSL := kronRed_isStrictlyLoopyLaplacian h hk Q hIrr hSL
  have hRedPD := strictlyLoopy_posDef _ hRedIrr hRedSL
  have hRedUnit : IsUnit (kronRed h Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hRedPD.posSemidef.posDef_iff_isUnit.mp hRedPD)
  have hAugIrr := augmentedLaplacian_isIrreducible Q hIrr hSL
  have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
  have hRedAugIrr := augmentedLaplacian_isIrreducible _ hRedIrr hRedSL
  have hRedAugLL := augmentedLaplacian_isLoopless _ hRedIrr.1
  -- Effective resistance invariance between Q_hat and (Q_red)_hat on boundary + ground
  have hRes_ij : ∀ i j : Fin k,
      effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
        (Fin.castSucc (boundaryEmbed h j)) =
      effRes (augmentedLaplacian (kronRed h Q)) (Fin.castSucc i) (Fin.castSucc j) := by
    intro i j
    have h1 := effRes_augmented_invariant hn Q hIrr hSL (boundaryEmbed h i) (boundaryEmbed h j)
    have h2 := effRes_augmented_invariant hk (kronRed h Q) hRedIrr hRedSL i j
    have hQPD := strictlyLoopy_posDef Q hIrr hSL
    have hQUnit : IsUnit Q.det :=
      (Matrix.isUnit_iff_isUnit_det Q).mp (hQPD.posSemidef.posDef_iff_isUnit.mp hQPD)
    have h3 := effRes_kronRed_invariant h hk Q hIrr i j
    rw [← h1, ← h2]
    simpa only [effRes, moorePenrose_eq_inv Q hQUnit, moorePenrose_eq_inv _ hRedUnit] using h3
  have hRes_ig : ∀ i : Fin k,
      effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) =
      effRes (augmentedLaplacian (kronRed h Q)) (Fin.castSucc i) (Fin.last k) := by
    intro i
    -- Use invariance on the augmented graph via schurComp / kronRedAug
    let Qhat := augmentedLaplacian Q
    have hComm := augmentedLaplacian_kronRed_comm h Q hIrr hSL
    have hBne : (augBoundaryFinset h).Nonempty := ⟨Fin.last n, by simp [augBoundaryFinset]⟩
    have hUnitInt := subMat_compl_det_isUnit Qhat hAugIrr (augBoundaryFinset h) hBne
    let xFull : Fin (n + 1) → ℝ :=
      Pi.single (Fin.castSucc (boundaryEmbed h i)) 1 - Pi.single (Fin.last n) 1
    let xRed : Fin (k + 1) → ℝ := Pi.single (Fin.castSucc i) 1 - Pi.single (Fin.last k) 1
    have ⟨_, _, hQhatX, _, _, _⟩ := loopless_moorePenrose_props Qhat hAugIrr hAugLL
    have ⟨_, _, hRedHatX, _, _, _⟩ := loopless_moorePenrose_props (augmentedLaplacian (kronRed h Q))
      hRedAugIrr hRedAugLL
    let vFull := (moorePenrose Qhat).mulVec xFull
    have hQv : Qhat.mulVec vFull = xFull := by
      dsimp [vFull]
      rw [Matrix.mulVec_mulVec, hQhatX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        onesMat_mulVec_single_sub, smul_zero, sub_zero]
    let vA : {a : Fin (n + 1) // a ∈ augBoundaryFinset h} → ℝ := fun a => vFull a.val
    let vB : {b : Fin (n + 1) // b ∈ (augBoundaryFinset h)ᶜ} → ℝ := fun b => vFull b.val
    have hEqB : (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)).mulVec vA +
        (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ).mulVec vB = 0 := by
      funext b
      have h0 := congrFun hQv b.val
      have hrhs : xFull b.val = 0 := by
        have hb := Finset.mem_compl.mp b.property
        have hm1 : Fin.castSucc (boundaryEmbed h i) ∈ augBoundaryFinset h := by
          have := (augBoundaryEquiv h (Fin.castSucc i)).property
          simpa [augBoundaryEquiv] using this
        have hm2 : Fin.last n ∈ augBoundaryFinset h := by
          have := (augBoundaryEquiv h (Fin.last k)).property
          simpa [augBoundaryEquiv] using this
        have h1 : b.val ≠ Fin.castSucc (boundaryEmbed h i) := fun heq => hb (heq ▸ hm1)
        have h2 : b.val ≠ Fin.last n := fun heq => hb (heq ▸ hm2)
        simp [xFull, h1, h2]
      rw [hrhs] at h0
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, subMat,
        Matrix.submatrix_apply, vA, vB] at h0 ⊢
      rw [← sum_fin_split (augBoundaryFinset h) (fun t => Qhat b.val t * vFull t)]
      exact h0
    have hvB : vB = -((subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹ *
        subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)).mulVec vA := by
      have h1 := eq_neg_of_add_eq_zero_right hEqB
      have h2 := congrArg (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnitInt, Matrix.one_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h2
      exact h2
    let vRed : Fin (k + 1) → ℝ := fun r => vA (augBoundaryEquiv h r)
    have hRed_eq : (augmentedLaplacian (kronRed h Q)).mulVec vRed = xRed := by
      rw [← hComm]
      funext r
      have h0 := congrFun hQv (augBoundaryEquiv h r).val
      have hrhs : xFull (augBoundaryEquiv h r).val = xRed r := by
        have hEq1 : (augBoundaryEquiv h (Fin.castSucc i)).val = Fin.castSucc (boundaryEmbed h i) := by
          simp [augBoundaryEquiv]
        have hEq2 : (augBoundaryEquiv h (Fin.last k)).val = Fin.last n := by
          simp [augBoundaryEquiv]
        have h1 : (augBoundaryEquiv h r).val = Fin.castSucc (boundaryEmbed h i) ↔ r = Fin.castSucc i := by
          rw [← hEq1]
          exact ⟨fun heq => (augBoundaryEquiv h).injective (Subtype.ext heq), fun heq => by rw [heq]⟩
        have h2 : (augBoundaryEquiv h r).val = Fin.last n ↔ r = Fin.last k := by
          rw [← hEq2]
          exact ⟨fun heq => (augBoundaryEquiv h).injective (Subtype.ext heq), fun heq => by rw [heq]⟩
        simp [xFull, xRed, Pi.single_apply, h1, h2]
      rw [hrhs] at h0
      have hSchur_vA : ((schurComp Qhat (augBoundaryFinset h)).mulVec vA) (augBoundaryEquiv h r) =
          xRed r := by
        have hsum : ((subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)).mulVec vA +
            (subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)ᶜ).mulVec vB)
              (augBoundaryEquiv h r) = xRed r := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subMat, Matrix.submatrix_apply, vA, vB]
          rw [← sum_fin_split (augBoundaryFinset h) (fun t => Qhat (augBoundaryEquiv h r).val t * vFull t)]
          exact h0
        rw [hvB, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hsum
        have hsub_eq : (subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)).mulVec vA +
            -(subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)ᶜ *
              (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹ *
              subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)).mulVec vA =
            (schurComp Qhat (augBoundaryFinset h)).mulVec vA := by
          rw [← sub_eq_add_neg, ← Matrix.sub_mulVec]; rfl
        rwa [hsub_eq] at hsum
      have hsub_mv : ((kronRedAug h Q).mulVec vRed) r =
          ((schurComp Qhat (augBoundaryFinset h)).mulVec vA) (augBoundaryEquiv h r) := by
        simp only [kronRedAug, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, vRed]
        exact Fintype.sum_equiv (augBoundaryEquiv h) _ _ fun _ => rfl
      rw [hsub_mv, hSchur_vA]
    let uRed := (moorePenrose (augmentedLaplacian (kronRed h Q))).mulVec xRed
    have hRu : (augmentedLaplacian (kronRed h Q)).mulVec uRed = xRed := by
      dsimp [uRed]
      rw [Matrix.mulVec_mulVec, hRedHatX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        onesMat_mulVec_single_sub, smul_zero, sub_zero]
    have hdiff0 : (augmentedLaplacian (kronRed h Q)).mulVec (vRed - uRed) = 0 := by
      rw [Matrix.mulVec_sub, hRed_eq, hRu, sub_self]
    have hconst := quadForm_irreducible_const _ hRedAugIrr (vRed - uRed)
      (by rw [hdiff0, dotProduct_zero])
    have hdot1 : dotProduct xRed vRed = dotProduct xRed uRed := by
      have h0 : dotProduct xRed (vRed - uRed) = 0 := by
        simp only [xRed, sub_dotProduct, single_dotProduct, one_mul]
        linarith [hconst (Fin.castSucc i) (Fin.last k)]
      rw [dotProduct_sub] at h0; linarith
    have hdot2 : dotProduct xFull vFull = dotProduct xRed vRed := by
      simp [xFull, xRed, sub_dotProduct, single_dotProduct, vRed, vA, augBoundaryEquiv]
    exact hdot2.trans hdot1
  have h4_to_3 : ∀ a > 0, ∀ b ≥ 0,
      (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) →
      (∀ i : Fin k, adjOf (kronRed h Q) i i = b) →
      0 < b ∧
      (∀ i j : Fin k, i ≠ j →
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
          (Fin.castSucc (boundaryEmbed h j)) = 2 / ((k : ℝ) * a + b)) ∧
      (∀ i : Fin k,
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) =
          (a + b) / (b * (a * (k : ℝ) + b))) := by
    intro a ha b hb hAdj hDiag
    have hb_pos : 0 < b := by
      obtain ⟨i0, hi0⟩ := hRedSL.2
      have h1 := hDiag i0
      simp only [adjOf, ↓reduceIte] at h1
      linarith
    have hQred_eq : kronRed h Q = uniformLaplacian k a b := by
      ext u v
      by_cases huv : u = v
      · subst huv
        have hrow : ∑ w : Fin k, kronRed h Q u w = b := by simpa [adjOf] using hDiag u
        have hsum_off : ∑ w ∈ Finset.univ.erase u, kronRed h Q u w = -(((k : ℝ) - 1) * a) := by
          have hterm : ∀ w ∈ Finset.univ.erase u, kronRed h Q u w = -a := by
            intro w hw
            have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
            have h1 := hAdj u w hne
            simp only [adjOf, hne, ↓reduceIte] at h1
            linarith
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
          ring
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hsum_off] at hrow
        simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
        linarith
      · have h1 := hAdj u v huv
        simp only [adjOf, huv, ↓reduceIte] at h1
        simp only [uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_ne huv, onesMat, Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub,
          add_zero]
        linarith
    have hden_ne : a * (k : ℝ) + b ≠ 0 := by positivity
    have hden_ne' : (k : ℝ) * a + b ≠ 0 := by positivity
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨hb_pos, ?_, ?_⟩
    · intro i j hij
      rw [hRes_ij i j, ← effRes_augmented_invariant hk (kronRed h Q) hRedIrr hRedSL i j, hQred_eq]
      have ⟨hU, hInv, _⟩ := uniformLaplacian_loopy_inv k a b ha hb_pos
      have hSym : (uniformLaplacian k a b)⁻¹.IsSymm := by
        unfold Matrix.IsSymm
        rw [Matrix.transpose_nonsing_inv, ← hQred_eq, hRedIrr.1.1]
      have hExp : dotProduct (Pi.single i (1 : ℝ) - Pi.single j 1)
          ((uniformLaplacian k a b)⁻¹.mulVec (Pi.single i 1 - Pi.single j 1)) =
          (uniformLaplacian k a b)⁻¹ i i + (uniformLaplacian k a b)⁻¹ j j -
            2 * (uniformLaplacian k a b)⁻¹ i j := by
        have hs : (uniformLaplacian k a b)⁻¹ j i = (uniformLaplacian k a b)⁻¹ i j :=
          congrFun (congrFun hSym i) j
        simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub, sub_dotProduct,
          single_dotProduct, one_mul, Matrix.col_apply, hs]
        ring
      rw [hExp, hInv]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne hij, onesMat, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, zero_sub,
        add_zero]
      field_simp [hb_ne, hden_ne, hden_ne']; ring
    · intro i
      rw [hRes_ig i, hQred_eq]
      have hPinv := uniformLaplacian_augmented_pinv k a b ha hb_pos
      dsimp only at hPinv
      have ⟨_, hAugSym, _, _, _, _⟩ := loopless_moorePenrose_props _
        (hQred_eq ▸ hRedAugIrr) (hQred_eq ▸ hRedAugLL)
      rw [effRes_expand _ hAugSym (Fin.castSucc i) (Fin.last k), hPinv,
        augmentedLaplacian_castSucc_castSucc, augmentedLaplacian_last_last,
        augmentedLaplacian_castSucc_last]
      have hXrow : ∀ (c' d' : ℝ) (u : Fin k), adjOf (uniformLaplacian k c' d') u u = d' := fun c' d' u => by
        simp only [adjOf, ↓reduceIte, uniformLaplacian, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.one_apply, onesMat, Matrix.of_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      simp_rw [hXrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        uniformLaplacian, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply_eq, onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
      field_simp [hb_ne, hden_ne, hk1_ne]; ring
  have h3_to_4 : ∀ r > 0, ∀ g > 0,
      (∀ i j : Fin k, i ≠ j →
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
          (Fin.castSucc (boundaryEmbed h j)) = r) →
      (∀ i : Fin k,
        effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) = g) →
      ∃ a > 0, ∃ b ≥ 0,
        (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) ∧
        (∀ i : Fin k, adjOf (kronRed h Q) i i = b) := by
    intro r hr g hg hRes hG
    -- Compute (kronRed h Q)⁻¹ explicitly via Lemma 3.11(2)
    have hInv_entry : ∀ i j : Fin k,
        (kronRed h Q)⁻¹ i j = if i = j then g else g - r / 2 := by
      intro i j
      rw [strictlyLoopy_inv_from_effRes hk (kronRed h Q) hRedIrr hRedSL i j,
        ← hRes_ig i, ← hRes_ig j, ← hRes_ij i j, hG i, hG j]
      by_cases hij : i = j
      · subst hij
        have h0 : effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
            (Fin.castSucc (boundaryEmbed h i)) = 0 := by simp [effRes]
        rw [h0]; simp; ring
      · rw [hRes i j hij]; simp [hij]; ring
    -- Write (kronRed h Q)⁻¹ = α • 1 + β • J with α = r / 2, β = g - r / 2
    let αc : ℝ := r / 2
    let βc : ℝ := g - r / 2
    have hInv_eq : (kronRed h Q)⁻¹ =
        αc • (1 : Matrix (Fin k) (Fin k) ℝ) + βc • onesMat k := by
      ext i j
      rw [hInv_entry i j]
      by_cases hij : i = j
      · subst hij
        simp [αc, βc, Matrix.one_apply_eq, onesMat]
      · simp [αc, βc, Matrix.one_apply_ne hij, onesMat, hij]
    have hα_ne : αc ≠ 0 := by dsimp [αc]; linarith
    have hsum_ne : αc + (k : ℝ) * βc ≠ 0 := by
      intro h0
      -- If αc + k * βc = 0 then (kronRed h Q)⁻¹ * ones = 0, contradicting invertibility
      have hmul0 : (kronRed h Q)⁻¹.mulVec (fun _ => (1 : ℝ)) = 0 := by
        funext i
        rw [hInv_eq]
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          onesMat, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
        linarith
      have h1 : (fun _ : Fin k => (1 : ℝ)) = 0 := by
        have := congrArg (kronRed h Q).mulVec hmul0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRedUnit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      exact one_ne_zero (congrFun h1 ⟨0, hk⟩)
    let x1 : ℝ := 1 / αc
    let y1 : ℝ := -βc / (αc * (αc + (k : ℝ) * βc))
    have hProd : (x1 • (1 : Matrix (Fin k) (Fin k) ℝ) + y1 • onesMat k) * (kronRed h Q)⁻¹ = 1 := by
      rw [hInv_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, onesMat_mul_onesMat k]
      simp only [smul_smul]
      have hcI : x1 * αc = 1 := by dsimp [x1]; field_simp [hα_ne]
      have hcJ : x1 * βc + y1 * αc + y1 * (βc * (k : ℝ)) = 0 := by
        have hy : y1 * (αc + (k : ℝ) * βc) = -βc / αc := by
          dsimp [y1]
          rw [div_mul_eq_div_div, div_mul_cancel₀ _ hsum_ne]
        have hsub : x1 * βc + y1 * αc + y1 * (βc * (k : ℝ)) =
            x1 * βc + y1 * (αc + (k : ℝ) * βc) := by ring
        rw [hsub, hy]
        dsimp [x1]
        ring
      calc
        (x1 * αc) • (1 : Matrix (Fin k) (Fin k) ℝ) + (x1 * βc) • onesMat k +
            ((y1 * αc) • onesMat k + (y1 * (βc * (k : ℝ))) • onesMat k)
          = (x1 * αc) • (1 : Matrix (Fin k) (Fin k) ℝ) +
            (x1 * βc + y1 * αc + y1 * (βc * (k : ℝ))) • onesMat k := by
            rw [add_smul, add_smul]; abel
        _ = 1 := by rw [hcI, hcJ, one_smul, zero_smul, add_zero]
    have hQred_form : kronRed h Q =
        x1 • (1 : Matrix (Fin k) (Fin k) ℝ) + y1 • onesMat k := by
      calc
        kronRed h Q = 1 * kronRed h Q := (Matrix.one_mul _).symm
        _ = (x1 • (1 : Matrix (Fin k) (Fin k) ℝ) + y1 • onesMat k) * (kronRed h Q)⁻¹ *
            kronRed h Q := by rw [hProd]
        _ = x1 • (1 : Matrix (Fin k) (Fin k) ℝ) + y1 • onesMat k := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRedUnit, Matrix.mul_one]
    let a : ℝ := -y1
    let b : ℝ := x1 + (k : ℝ) * y1
    have hAdj : ∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a := by
      intro i j hij
      simp only [adjOf, hij, ↓reduceIte, hQred_form, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, onesMat, Matrix.of_apply, smul_eq_mul, mul_zero, zero_add,
        mul_one, a]
    have hDiag : ∀ i : Fin k, adjOf (kronRed h Q) i i = b := by
      intro i
      simp only [adjOf, ↓reduceIte, hQred_form, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, onesMat, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
    have ha_pos : 0 < a := by
      -- Since kronRed h Q is connected on k ≥ 2 nodes, node 0 has some neighbor j ≠ 0
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this
      obtain ⟨w⟩ := hRedIrr.2 ⟨0, by omega⟩ ⟨1, by omega⟩
      obtain ⟨u, hadj, _, _⟩ := walk_ne_decompose h01 w
      have h1 := hAdj ⟨0, by omega⟩ u hadj.1
      simp only [adjOf, hadj.1, ↓reduceIte] at h1
      linarith [hadj.2.1]
    have hb_nn : 0 ≤ b := by
      rw [← hDiag ⟨0, hk⟩]
      simpa [adjOf] using hRedIrr.1.2.2 ⟨0, hk⟩
    exact ⟨a, ha_pos, b, hb_nn, hAdj, hDiag⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨r, hr, hRes⟩, ⟨g, hg, hG⟩⟩
    exact h3_to_4 r hr g hg hRes hG
  · rintro ⟨a, ha, b, hb, hAdj, hDiag⟩
    obtain ⟨hb_pos, hRes, hG⟩ := h4_to_3 a ha b hb hAdj hDiag
    exact ⟨⟨2 / ((k : ℝ) * a + b), by positivity, hRes⟩,
      ⟨(a + b) / (b * (a * (k : ℝ) + b)), by positivity, hG⟩⟩
  · intro r hr g hg a ha b hb hRes hG hAdj hDiag
    obtain ⟨_, hRes', hG'⟩ := h4_to_3 a ha b hb hAdj hDiag
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    exact ⟨(hRes ⟨0, by omega⟩ ⟨1, by omega⟩ h01).symm.trans (hRes' ⟨0, by omega⟩ ⟨1, by omega⟩ h01),
      (hG ⟨0, hk⟩).symm.trans (hG' ⟨0, hk⟩)⟩

/-! ### Theorem 3.15: Perturbation of the Interior Network -/

theorem perturbation_kronRed {k n : ℕ} (h : k ≤ n) (hk : 0 < k)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (i j : Fin (n - k)) (Δ : ℝ)
    (hPertIrr : IsIrreducibleLaplacian
      (Q + Δ • Matrix.vecMulVec
        (Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1)
        (Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1))) :
    let u : Fin (n - k) → ℝ := Pi.single i 1 - Pi.single j 1
    let w : Fin n → ℝ := Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1
    let Qtilde := Q + Δ • Matrix.vecMulVec w w
    let Rint : ℝ := dotProduct u ((blockBB h Q)⁻¹.mulVec u)
    0 ≤ Rint ∧
    kronRed h Qtilde = kronRed h Q +
      (Δ / (1 + Δ * Rint)) • Matrix.vecMulVec ((kronAc h Q).mulVec u) ((kronAc h Q).mulVec u) := by
  intro u w Qtilde Rint
  have hUnitBB := blockBB_det_isUnit h hk Q hIrr
  have hUnitBBt := blockBB_det_isUnit h hk Qtilde hPertIrr
  have hBB_PD : (blockBB h Q).PosDef := by
    have h1 := subMat_compl_posDef Q hIrr (initFinset h) (initFinset_nonempty h hk)
    rw [blockBB_eq_submatrix]
    rw [Matrix.posDef_iff_dotProduct_mulVec] at h1 ⊢
    refine ⟨?_, fun y hy => ?_⟩
    · ext a b; exact congrFun (congrFun h1.1 (interiorEquiv h a)) (interiorEquiv h b)
    · let y' : {x : Fin n // x ∈ (initFinset h)ᶜ} → ℝ := fun x => y ((interiorEquiv h).symm x)
      have hy' : y' ≠ 0 := by
        intro h0; apply hy; funext a
        have := congrFun h0 (interiorEquiv h a)
        simpa [y'] using this
      have hq : dotProduct (star y) (((subMat Q (initFinset h)ᶜ (initFinset h)ᶜ).submatrix
          (interiorEquiv h) (interiorEquiv h)).mulVec y) =
          dotProduct (star y') ((subMat Q (initFinset h)ᶜ (initFinset h)ᶜ).mulVec y') := by
        simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, star_trivial]
        rw [← Fintype.sum_equiv (interiorEquiv h) _ _ fun _ => rfl]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : y' (interiorEquiv h a) = y a := by simp [y']
        rw [ha]; congr 1
        rw [← Fintype.sum_equiv (interiorEquiv h) _ _ fun _ => rfl]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : y' (interiorEquiv h b) = y b := by simp [y']
        rw [hb]
      rw [hq]; exact h1.2 hy'
  have hRint_nn : 0 ≤ Rint := by
    simpa [Rint] using hBB_PD.inv.posSemidef.dotProduct_mulVec_nonneg u
  have hw_bdry : ∀ a : Fin k, w (boundaryEmbed h a) = 0 := by
    intro a
    have h1 : boundaryEmbed h a ≠ interiorEmbed h i := by
      intro heq; have hv := congrArg Fin.val heq
      simp only [boundaryEmbed, interiorEmbed] at hv; omega
    have h2 : boundaryEmbed h a ≠ interiorEmbed h j := by
      intro heq; have hv := congrArg Fin.val heq
      simp only [boundaryEmbed, interiorEmbed] at hv; omega
    simp [w, h1, h2]
  have hw_int : ∀ a : Fin (n - k), w (interiorEmbed h a) = u a := by
    intro a
    have h1 : interiorEmbed h a = interiorEmbed h i ↔ a = i :=
      ⟨fun heq => Fin.ext (by have := congrArg Fin.val heq; simp only [interiorEmbed] at this; omega),
        fun heq => by rw [heq]⟩
    have h2 : interiorEmbed h a = interiorEmbed h j ↔ a = j :=
      ⟨fun heq => Fin.ext (by have := congrArg Fin.val heq; simp only [interiorEmbed] at this; omega),
        fun heq => by rw [heq]⟩
    simp [w, u, Pi.single_apply, h1, h2]
  have hAA : blockAA h Qtilde = blockAA h Q := by
    ext a b; simp [blockAA, Qtilde, Matrix.vecMulVec_apply, hw_bdry]
  have hAB : blockAB h Qtilde = blockAB h Q := by
    ext a b; simp [blockAB, Qtilde, Matrix.vecMulVec_apply, hw_bdry]
  have hBA : blockBA h Qtilde = blockBA h Q := by
    ext a b; simp [blockBA, Qtilde, Matrix.vecMulVec_apply, hw_bdry]
  have hBB : blockBB h Qtilde = blockBB h Q + Δ • Matrix.vecMulVec u u := by
    ext a b; simp [blockBB, Qtilde, Matrix.vecMulVec_apply, hw_int]
  have hSM := smRankOneReal (blockBB h Q) Δ u u hUnitBB (hBB ▸ hUnitBBt)
  have hSymBB : (blockBB h Q)⁻¹.IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext a b; exact congrFun (congrFun hIrr.1.1 (interiorEmbed h a)) (interiorEmbed h b)
  have hBAT : (blockBA h Q).transpose = blockAB h Q := by
    ext a b; exact congrFun (congrFun hIrr.1.1 (boundaryEmbed h a)) (interiorEmbed h b)
  refine ⟨hRint_nn, ?_⟩
  unfold kronRed
  rw [hAA, hAB, hBA, hBB, hSM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hTerm : blockAB h Q *
      Matrix.vecMulVec ((blockBB h Q)⁻¹.mulVec u) (Matrix.vecMul u (blockBB h Q)⁻¹) *
      blockBA h Q =
      Matrix.vecMulVec ((kronAc h Q).mulVec u) ((kronAc h Q).mulVec u) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    have hL : (blockAB h Q).mulVec ((blockBB h Q)⁻¹.mulVec u) = -((kronAc h Q).mulVec u) := by
      unfold kronAc
      rw [Matrix.mulVec_mulVec, Matrix.neg_mulVec, neg_neg]
    have hR : Matrix.vecMul (Matrix.vecMul u (blockBB h Q)⁻¹) (blockBA h Q) =
        -((kronAc h Q).mulVec u) := by
      rw [Matrix.vecMul_vecMul, ← Matrix.mulVec_transpose, Matrix.transpose_mul, hBAT, hSymBB]
      unfold kronAc
      rw [Matrix.neg_mulVec, neg_neg]
    rw [hL, hR]
    ext a b
    simp [Matrix.vecMulVec_apply]
  rw [hTerm]
  change blockAA h Q - (blockAB h Q * (blockBB h Q)⁻¹ * blockBA h Q -
    (Δ / (1 + Δ * Rint)) • Matrix.vecMulVec ((kronAc h Q).mulVec u) ((kronAc h Q).mulVec u)) = _
  abel

theorem perturbation_effRes {k n : ℕ} (h : k ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hIrr : IsIrreducibleLaplacian Q)
    (i j : Fin (n - k)) (Δ : ℝ)
    (hPertIrr : IsIrreducibleLaplacian
      (Q + Δ • Matrix.vecMulVec
        (Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1)
        (Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1)))
    (p q : Fin n) :
    let w : Fin n → ℝ := Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1
    let Qtilde := Q + Δ • Matrix.vecMulVec w w
    let v : Fin n → ℝ := Pi.single p 1 - Pi.single q 1
    effRes Qtilde p q = effRes Q p q -
      (Δ / (1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j))) *
        (dotProduct v ((moorePenrose Q).mulVec w)) ^ 2 ∧
    (0 < Δ → effRes Qtilde p q ≤ effRes Q p q) ∧
    (Δ < 0 → effRes Qtilde p q ≥ effRes Q p q) := by
  intro w Qtilde v
  have hRowW : ∀ r : Fin n, ∑ t : Fin n, (Δ • Matrix.vecMulVec w w) r t = 0 := by
    intro r
    have hfac : ∑ t : Fin n, (Δ • Matrix.vecMulVec w w) r t = (Δ * w r) * ∑ t : Fin n, w t := by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hw0 : ∑ t : Fin n, w t = 0 := by
      simp [w, Finset.sum_sub_distrib]
    rw [hfac, hw0, mul_zero]
  have hRowEq : ∀ r : Fin n, ∑ t : Fin n, Qtilde r t = ∑ t : Fin n, Q r t := by
    intro r
    simp only [Qtilde, Matrix.add_apply, Finset.sum_add_distrib, hRowW r, add_zero]
  -- Reduce both cases (strictly loopy and loop-less) to a common PD matrix A and Atilde = A + Δ w wᵀ
  have hCommon : ∀ (A : Matrix (Fin n) (Fin n) ℝ),
      A.PosDef → (A + Δ • Matrix.vecMulVec w w).PosDef →
      effRes Q p q = dotProduct v (A⁻¹.mulVec v) →
      effRes Qtilde p q = dotProduct v ((A + Δ • Matrix.vecMulVec w w)⁻¹.mulVec v) →
      effRes Q (interiorEmbed h i) (interiorEmbed h j) = dotProduct w (A⁻¹.mulVec w) →
      dotProduct v ((moorePenrose Q).mulVec w) = dotProduct v (A⁻¹.mulVec w) →
      effRes Qtilde p q = effRes Q p q -
        (Δ / (1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j))) *
          (dotProduct v ((moorePenrose Q).mulVec w)) ^ 2 ∧
      (0 < Δ → effRes Qtilde p q ≤ effRes Q p q) ∧
      (Δ < 0 → effRes Qtilde p q ≥ effRes Q p q) := by
    intro A hAPD hAtPD hRQ hRQt hRw hvw
    have hAUnit : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det A).mp (hAPD.posSemidef.posDef_iff_isUnit.mp hAPD)
    have hAtUnit : IsUnit (A + Δ • Matrix.vecMulVec w w).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hAtPD.posSemidef.posDef_iff_isUnit.mp hAtPD)
    have hSM := smRankOneReal A Δ w w hAUnit hAtUnit
    have hASym : A⁻¹.IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_nonsing_inv]
      congr 1
      ext a b; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAPD.isHermitian a) b
    have hvecMul : Matrix.vecMul w A⁻¹ = A⁻¹.mulVec w := by
      rw [← Matrix.mulVec_transpose, hASym]
    have hvv_mv : ∀ u1 u2 x : Fin n → ℝ,
        (Matrix.vecMulVec u1 u2).mulVec x = (dotProduct u2 x) • u1 := by
      intro u1 u2 x
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hform : effRes Qtilde p q = effRes Q p q -
        (Δ / (1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j))) *
          (dotProduct v ((moorePenrose Q).mulVec w)) ^ 2 := by
      rw [hRQt, hSM, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, ← hRQ, ← hRw, hvw, hvecMul, hvv_mv, dotProduct_smul, smul_eq_mul]
      have hcomm : dotProduct (A⁻¹.mulVec w) v = dotProduct v (A⁻¹.mulVec w) := dotProduct_comm _ _
      rw [hcomm]; ring
    have hden_pos : 0 < 1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j) := by
      rw [hRw]
      by_cases hw0 : w = 0
      · rw [hw0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]; norm_num
      · let z := A⁻¹.mulVec w
        have hzne : z ≠ 0 := by
          intro hz0
          have := congrArg A.mulVec hz0
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAUnit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
          exact hw0 this
        have hRpos : 0 < dotProduct w z := by
          simpa [z] using hAPD.inv.dotProduct_mulVec_pos hw0
        have hz_pos : 0 < dotProduct z ((A + Δ • Matrix.vecMulVec w w).mulVec z) := by
          simpa using hAtPD.dotProduct_mulVec_pos hzne
        have hAz : A.mulVec z = w := by
          dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAUnit, Matrix.one_mulVec]
        have hquad : dotProduct z ((A + Δ • Matrix.vecMulVec w w).mulVec z) =
            dotProduct w z * (1 + Δ * dotProduct w z) := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, hAz, hvv_mv,
            dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            dotProduct_comm z w]
          ring
        rw [hquad] at hz_pos
        exact pos_of_mul_pos_right hz_pos (le_of_lt hRpos)
    refine ⟨hform, fun hpos => ?_, fun hneg => ?_⟩
    · have hterm : 0 ≤ (Δ / (1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j))) *
          (dotProduct v ((moorePenrose Q).mulVec w)) ^ 2 :=
        mul_nonneg (div_nonneg (le_of_lt hpos) (le_of_lt hden_pos)) (sq_nonneg _)
      linarith
    · have hterm : (Δ / (1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j))) *
          (dotProduct v ((moorePenrose Q).mulVec w)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) (le_of_lt hden_pos))
          (sq_nonneg _)
      linarith
  by_cases hSL : IsStrictlyLoopyLaplacian Q
  · have hSLt : IsStrictlyLoopyLaplacian Qtilde := by
      refine ⟨hPertIrr.1, ?_⟩
      obtain ⟨r, hr⟩ := hSL.2
      exact ⟨r, by rwa [hRowEq r]⟩
    have hQPD := strictlyLoopy_posDef Q hIrr hSL
    have hQtPD := strictlyLoopy_posDef Qtilde hPertIrr hSLt
    have hQUnit : IsUnit Q.det :=
      (Matrix.isUnit_iff_isUnit_det Q).mp (hQPD.posSemidef.posDef_iff_isUnit.mp hQPD)
    have hQtUnit : IsUnit Qtilde.det :=
      (Matrix.isUnit_iff_isUnit_det Qtilde).mp (hQtPD.posSemidef.posDef_iff_isUnit.mp hQtPD)
    exact hCommon Q hQPD hQtPD
      (by simp [effRes, moorePenrose_eq_inv Q hQUnit, v])
      (by simp [effRes, moorePenrose_eq_inv Qtilde hQtUnit, Qtilde, v])
      (by simp [effRes, moorePenrose_eq_inv Q hQUnit, w])
      (by rw [moorePenrose_eq_inv Q hQUnit])
  · have hLL : IsLooplessLaplacian Q := by
      refine ⟨hIrr.1, fun r => le_antisymm ?_ (hIrr.1.2.2 r)⟩
      by_contra hpos; push Not at hpos; exact hSL ⟨hIrr.1, r, hpos⟩
    have hLLt : IsLooplessLaplacian Qtilde := ⟨hPertIrr.1, fun r => by rw [hRowEq r, hLL.2 r]⟩
    let A := Q + ((1 : ℝ) / (n : ℝ)) • onesMat n
    have hAPD := loopless_shift_posDef Q hIrr 1 one_pos
    have hAt_eq : A + Δ • Matrix.vecMulVec w w = Qtilde + ((1 : ℝ) / (n : ℝ)) • onesMat n := by
      dsimp [A, Qtilde]; abel
    have hAtPD : (A + Δ • Matrix.vecMulVec w w).PosDef := by
      rw [hAt_eq]; exact loopless_shift_posDef Qtilde hPertIrr 1 one_pos
    have hAinv := (loopless_shift_inv Q hIrr hLL 1 one_ne_zero).2
    have hAtinv := (loopless_shift_inv Qtilde hPertIrr hLLt 1 one_ne_zero).2
    have hJ_v : (onesMat n).mulVec v = 0 := onesMat_mulVec_single_sub p q
    have hJ_w : (onesMat n).mulVec w = 0 := onesMat_mulVec_single_sub (interiorEmbed h i) (interiorEmbed h j)
    apply hCommon A hAPD hAtPD
    · simp only [effRes, v]
      rw [hAinv, Matrix.add_mulVec, Matrix.smul_mulVec, hJ_v, smul_zero, add_zero]
    · simp only [effRes, v]
      rw [hAt_eq, hAtinv, Matrix.add_mulVec, Matrix.smul_mulVec, hJ_v, smul_zero, add_zero]
    · simp only [effRes, w]
      rw [hAinv, Matrix.add_mulVec, Matrix.smul_mulVec, hJ_w, smul_zero, add_zero]
    · rw [hAinv, Matrix.add_mulVec, Matrix.smul_mulVec, hJ_w, smul_zero, add_zero]

/-! ### Formalized Claims (All 14 Theorems and Lemmas of arXiv 1102.2950) -/

/-- Lemma 2.1 (Structural Properties of Kron Reduction): for a symmetric irreducible loopy
Laplacian matrix Q of order n and a proper subset alpha of I_n with |alpha| >= 2:
(1) Q(alpha, alpha) is nonsingular so Q_red = Q / Q(alpha, alpha) is well defined;
(2) Q_red preserves the classes of symmetric loopy, strictly loopy, and loop-less Laplacians;
(3) the accompanying matrix Q_ac = -Q[alpha, alpha) Q(alpha, alpha)^{-1} is entrywise nonnegative,
entrywise positive if the interior subgraph is connected and every boundary node is adjacent to
at least one interior node, and column stochastic if Q is loop-less. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)),
    IsIrreducibleLaplacian Q →
    α ≠ Finset.univ →
    2 ≤ α.card →
    IsUnit (subMat Q αᶜ αᶜ).det ∧
    IsLoopyLaplacian (schurComp Q α) ∧
    (IsStrictlyLoopyLaplacian Q → IsStrictlyLoopyLaplacian (schurComp Q α)) ∧
    (IsLooplessLaplacian Q → IsLooplessLaplacian (schurComp Q α)) ∧
    (∀ i j, 0 ≤ acMat Q α i j) ∧
    ((graphOf (subMat Q αᶜ αᶜ)).Connected →
      (∀ i : {i : Fin n // i ∈ α}, ∃ j : {j : Fin n // j ∈ αᶜ}, (graphOf Q).Adj i.val j.val) →
      ∀ i j, 0 < acMat Q α i j) ∧
    (IsLooplessLaplacian Q →
      ∀ j : {j : Fin n // j ∈ αᶜ}, ∑ i : {i : Fin n // i ∈ α}, acMat Q α i j = 1)

theorem prove_claim_1 : claim_1 := by
  intro n Q α hIrr _ hα2
  have hα : α.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨subMat_compl_det_isUnit Q hIrr α hα,
    schurComp_isLoopyLaplacian Q hIrr α hα,
    fun hSL => schurComp_isStrictlyLoopyLaplacian Q hIrr hSL α hα,
    fun hLL => schurComp_isLooplessLaplacian Q hIrr hLL α hα,
    acMat_nonneg Q hIrr α hα,
    fun hInt hBdry => acMat_pos Q hIrr α hα hInt hBdry,
    fun hLL => acMat_colStochastic Q hIrr hLL α hα⟩

/-- Lemma 3.1 (Properties of augmented Laplacian): for a symmetric irreducible strictly loopy
Laplacian Q of order n and boundary nodes alpha = I_k with 2 <= k < n:
(1) the augmented Laplacian Q_hat is an irreducible symmetric loop-less Laplacian;
(2) the ascending eigenvalues of Q and Q_hat interlace with 0 = lambda_1(Q_hat) < lambda_1(Q)
and lambda_r(Q_hat) <= lambda_r(Q) <= lambda_{r+1}(Q_hat) for all r in I_n;
(3) Kron reduction of the interior nodes commutes with augmentation. -/
def claim_2 : Prop :=
  ∀ (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q) (_hSL : IsStrictlyLoopyLaplacian Q),
    IsIrreducibleLaplacian (augmentedLaplacian Q) ∧
    IsLooplessLaplacian (augmentedLaplacian Q) ∧
    (let hQ : Q.IsHermitian := isSymm_to_isHermitian hIrr.1.1
     let hQhat : (augmentedLaplacian Q).IsHermitian :=
       isSymm_to_isHermitian (augmentedLaplacian_isLoopless Q hIrr.1).1.1
     eigAsc hQhat ⟨0, by simp⟩ = 0 ∧
     0 < eigAsc hQ ⟨0, by simp only [Fintype.card_fin]; omega⟩ ∧
     (∀ r : Fin n,
       eigAsc hQhat ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ ≤
         eigAsc hQ ⟨r.val, by simp⟩ ∧
       eigAsc hQ ⟨r.val, by simp⟩ ≤
         eigAsc hQhat ⟨r.val + 1, by simp only [Fintype.card_fin]; omega⟩)) ∧
    kronRedAug (le_of_lt hkn) Q = augmentedLaplacian (kronRed (le_of_lt hkn) Q)

theorem prove_claim_2 : claim_2 := by
  intro n k hk2 hkn Q hIrr hSL
  have hn : 0 < n := by omega
  have hSpec := augmentedLaplacian_spectral_interlacing hn Q hIrr hSL
  exact ⟨augmentedLaplacian_isIrreducible Q hIrr hSL,
    augmentedLaplacian_isLoopless Q hIrr.1,
    ⟨hSpec.1, hSpec.2.1, hSpec.2.2⟩,
    augmentedLaplacian_kronRed_comm (le_of_lt hkn) Q hIrr hSL⟩

/-- Lemma 3.3 (Properties of iterative Kron reduction): for a symmetric irreducible loopy
Laplacian Q of order n and boundary nodes alpha = I_k with 2 <= k < n:
(1) every iterative Kron reduction step l in {1, ..., n - k} has nonzero (positive) pivot and
preserves the classes of loopy, strictly loopy, and loop-less Laplacians;
(2) Q_red equals Q^{n - k};
(3) the i-th row sum of Q^l equals A^l_{ii} and satisfies the piecewise update formula (3.5). -/
def claim_3 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    (∀ (ℓ : ℕ) (_hℓ1 : 1 ≤ ℓ) (_hℓ2 : ℓ ≤ n - k),
      (0 < iterKron (ℓ - 1) Q ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩) ∧
      IsLoopyLaplacian (iterKron ℓ Q) ∧
      (IsStrictlyLoopyLaplacian Q → IsStrictlyLoopyLaplacian (iterKron ℓ Q)) ∧
      (IsLooplessLaplacian Q → IsLooplessLaplacian (iterKron ℓ Q))) ∧
    (kronRed (le_of_lt hkn) Q =
      (iterKron (n - k) Q).submatrix
        (Fin.cast (show k = n - (n - k) by omega))
        (Fin.cast (show k = n - (n - k) by omega))) ∧
    (∀ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ n - k) (i : Fin (n - ℓ)),
      let Qprev : Matrix (Fin ((n - ℓ) + 1)) (Fin ((n - ℓ) + 1)) ℝ :=
        (iterKron (ℓ - 1) Q).submatrix
          (Fin.cast (show (n - ℓ) + 1 = n - (ℓ - 1) by omega))
          (Fin.cast (show (n - ℓ) + 1 = n - (ℓ - 1) by omega))
      let Qcur : Matrix (Fin (n - ℓ)) (Fin (n - ℓ)) ℝ := iterKron ℓ Q
      (∑ j : Fin (n - ℓ), Qcur i j = adjOf Qcur i i) ∧
      (adjOf Qprev (Fin.last (n - ℓ)) (Fin.last (n - ℓ)) = 0 →
        adjOf Qcur i i = adjOf Qprev (Fin.castSucc i) (Fin.castSucc i)) ∧
      (0 < adjOf Qprev (Fin.last (n - ℓ)) (Fin.last (n - ℓ)) →
        adjOf Qcur i i =
          adjOf Qprev (Fin.castSucc i) (Fin.castSucc i) +
            adjOf Qprev (Fin.castSucc i) (Fin.last (n - ℓ)) *
              (1 - looplessOf Qprev (Fin.last (n - ℓ)) (Fin.last (n - ℓ)) /
                (looplessOf Qprev (Fin.last (n - ℓ)) (Fin.last (n - ℓ)) +
                  adjOf Qprev (Fin.last (n - ℓ)) (Fin.last (n - ℓ))))))

theorem prove_claim_3 : claim_3 := by
  intro n k hk2 hkn Q hIrr
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ1 hℓ2
    have hlt_prev : ℓ - 1 < n := by omega
    have hlt_cur : ℓ < n := by omega
    have hprevIrr := iterKron_irreducible (ℓ - 1) n hlt_prev Q hIrr
    let e : Fin ((n - ℓ) + 1) ≃ Fin (n - (ℓ - 1)) :=
      (Fin.castOrderIso (show (n - ℓ) + 1 = n - (ℓ - 1) by omega)).toEquiv
    have hcastIrr := isIrreducibleLaplacian_submatrix _ e hprevIrr
    have hpiv := oneStepKron_pivot_pos (show 0 < n - ℓ by omega) _ hcastIrr
    have hpiv' : 0 < iterKron (ℓ - 1) Q ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩ := by
      have he : e (Fin.last (n - ℓ)) = ⟨n - ℓ, by omega⟩ := by ext; simp [e]
      simpa [Matrix.submatrix_apply, he] using hpiv
    exact ⟨hpiv',
      (iterKron_irreducible ℓ n hlt_cur Q hIrr).1,
      fun hSL => iterKron_isStrictlyLoopy ℓ n hlt_cur Q hIrr hSL,
      fun hLL => iterKron_isLoopless ℓ n hlt_cur Q hIrr hLL⟩
  · have h1 := iterKron_eq_kronRed (n - k) n (by omega) Q hIrr
    rw [h1]
    exact (kronRed_cast (show k = n - (n - k) by omega) (le_of_lt hkn)
      (Nat.sub_le n (n - k)) Q).symm
  · intro ℓ hℓ1 hℓ2 i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    have hlt_prev : m < n := by omega
    have hprevIrr := iterKron_irreducible m n hlt_prev Q hIrr
    let e : Fin ((n - (m + 1)) + 1) ≃ Fin (n - m) :=
      (Fin.castOrderIso (show (n - (m + 1)) + 1 = n - m by omega)).toEquiv
    have hcastIrr := isIrreducibleLaplacian_submatrix _ e hprevIrr
    have hpiv := oneStepKron_pivot_pos (show 0 < n - (m + 1) by omega) _ hcastIrr
    have hstep := iterKron_step_eq m hlt_prev Q
    dsimp only
    rw [hstep]
    exact oneStepKron_rowSum _ hpiv i

/-- Theorem 3.4 (Topological Properties of Kron Reduction): for a symmetric irreducible loopy
Laplacian Q of order n and boundary nodes alpha = I_k with 2 <= k < n:
(1) distinct boundary nodes i, j are adjacent in G_red iff there is a path from i to j in G
with all vertices in {i, j} union (I_n \ alpha);
(2) a boundary node i has a self-loop in G_red iff there is a path from i to the grounded node
n + 1 in G_hat whose non-grounded vertices lie in {i} union (I_n \ alpha), and equivalently iff
i has a self-loop in G or there is a path in G from i to a loopy interior node j whose vertices
lie in {i, j} union (I_n \ alpha);
(3) if a subset beta of interior nodes induces a connected subgraph of G, then all boundary nodes
adjacent to beta form a clique in G_red, and if some node in beta has a self-loop in G, then all
boundary nodes adjacent to beta have self-loops in G_red. -/
def claim_4 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    (∀ i j : Fin k, i ≠ j →
      ((graphOf (kronRed (le_of_lt hkn) Q)).Adj i j ↔
        ∃ p : (graphOf Q).Walk (boundaryEmbed (le_of_lt hkn) i) (boundaryEmbed (le_of_lt hkn) j),
          p.IsPath ∧
          ∀ v ∈ p.support, v = boundaryEmbed (le_of_lt hkn) i ∨
            v = boundaryEmbed (le_of_lt hkn) j ∨ k ≤ v.val)) ∧
    (∀ i : Fin k,
      (0 < adjOf (kronRed (le_of_lt hkn) Q) i i ↔
        ∃ p : (graphOf (augmentedLaplacian Q)).Walk
            (Fin.castSucc (boundaryEmbed (le_of_lt hkn) i)) (Fin.last n),
          p.IsPath ∧
          ∀ v ∈ p.support, v = Fin.castSucc (boundaryEmbed (le_of_lt hkn) i) ∨
            v = Fin.last n ∨
            ∃ j : Fin (n - k), v = Fin.castSucc (interiorEmbed (le_of_lt hkn) j)) ∧
      (0 < adjOf (kronRed (le_of_lt hkn) Q) i i ↔
        0 < adjOf Q (boundaryEmbed (le_of_lt hkn) i) (boundaryEmbed (le_of_lt hkn) i) ∨
          ∃ j : Fin (n - k),
            0 < adjOf Q (interiorEmbed (le_of_lt hkn) j) (interiorEmbed (le_of_lt hkn) j) ∧
            ∃ p : (graphOf Q).Walk (boundaryEmbed (le_of_lt hkn) i) (interiorEmbed (le_of_lt hkn) j),
              p.IsPath ∧
              ∀ v ∈ p.support, v = boundaryEmbed (le_of_lt hkn) i ∨
                v = interiorEmbed (le_of_lt hkn) j ∨ k ≤ v.val)) ∧
    (∀ (β : Finset (Fin (n - k))),
      (∀ u ∈ β, ∀ v ∈ β,
        ∃ w : (graphOf Q).Walk (interiorEmbed (le_of_lt hkn) u) (interiorEmbed (le_of_lt hkn) v),
          ∀ x ∈ w.support, ∃ m ∈ β, x = interiorEmbed (le_of_lt hkn) m) →
      (∀ i j : Fin k, i ≠ j →
        (∃ u ∈ β, (graphOf Q).Adj (boundaryEmbed (le_of_lt hkn) i) (interiorEmbed (le_of_lt hkn) u)) →
        (∃ v ∈ β, (graphOf Q).Adj (boundaryEmbed (le_of_lt hkn) j) (interiorEmbed (le_of_lt hkn) v)) →
        (graphOf (kronRed (le_of_lt hkn) Q)).Adj i j) ∧
      ((∃ u ∈ β, 0 < adjOf Q (interiorEmbed (le_of_lt hkn) u) (interiorEmbed (le_of_lt hkn) u)) →
        ∀ i : Fin k,
          (∃ v ∈ β, (graphOf Q).Adj (boundaryEmbed (le_of_lt hkn) i) (interiorEmbed (le_of_lt hkn) v)) →
          0 < adjOf (kronRed (le_of_lt hkn) Q) i i))

theorem prove_claim_4 : claim_4 := by
  intro n k hk2 hkn Q hIrr
  have hk : 0 < k := by omega
  have h := le_of_lt hkn
  have h1 : ∀ i j : Fin k, i ≠ j →
      ((graphOf (kronRed h Q)).Adj i j ↔
        ∃ p : (graphOf Q).Walk (boundaryEmbed h i) (boundaryEmbed h j),
          p.IsPath ∧
          ∀ v ∈ p.support, v = boundaryEmbed h i ∨ v = boundaryEmbed h j ∨ k ≤ v.val) := by
    intro i j hij
    rw [exists_path_via_iff_walk_via]
    exact kronRed_adj_iff_walk (n - k) n k h rfl hk Q hIrr i j hij
  have h2b : ∀ i : Fin k,
      0 < adjOf (kronRed h Q) i i ↔
        0 < adjOf Q (boundaryEmbed h i) (boundaryEmbed h i) ∨
          ∃ j : Fin (n - k),
            0 < adjOf Q (interiorEmbed h j) (interiorEmbed h j) ∧
            ∃ p : (graphOf Q).Walk (boundaryEmbed h i) (interiorEmbed h j),
              p.IsPath ∧
              ∀ v ∈ p.support, v = boundaryEmbed h i ∨ v = interiorEmbed h j ∨ k ≤ v.val := by
    intro i
    rw [kronRed_selfLoop_iff_walk (n - k) n k h rfl hk Q hIrr i]
    constructor
    · rintro (hSL | ⟨j, hjSL, w, hw⟩)
      · exact Or.inl hSL
      · refine Or.inr ⟨j, hjSL, (exists_path_via_iff_walk_via).mpr ⟨w, fun v hv => ?_⟩⟩
        rcases hw v hv with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inr hB)
    · rintro (hSL | ⟨j, hjSL, p, _, hp⟩)
      · exact Or.inl hSL
      · refine Or.inr ⟨j, hjSL, p, fun v hv => ?_⟩
        rcases hp v hv with hA | rfl | hC
        · exact Or.inl hA
        · exact Or.inr (by simp [interiorEmbed])
        · exact Or.inr hC
  refine ⟨h1, fun i => ⟨kronRed_selfLoop_iff_aug h hk Q hIrr i, h2b i⟩, ?_⟩
  intro β hβ_conn
  refine ⟨?_, ?_⟩
  · intro i j hij ⟨u, hu, hiu⟩ ⟨v, hv, hjv⟩
    obtain ⟨w, hw⟩ := hβ_conn u hu v hv
    rw [kronRed_adj_iff_walk (n - k) n k h rfl hk Q hIrr i j hij]
    refine ⟨SimpleGraph.Walk.cons hiu (w.append (SimpleGraph.Walk.cons hjv.symm SimpleGraph.Walk.nil)),
      fun x hx => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons,
      SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_nil,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx1 | rfl | rfl
    · exact Or.inl rfl
    · obtain ⟨m, _, rfl⟩ := hw x hx1
      exact Or.inr (Or.inr (by simp [interiorEmbed]))
    · exact Or.inr (Or.inr (by simp [interiorEmbed]))
    · exact Or.inr (Or.inl rfl)
  · rintro ⟨u, hu, huSL⟩ i ⟨v, hv, hiv⟩
    obtain ⟨w, hw⟩ := hβ_conn v hv u hu
    rw [kronRed_selfLoop_iff_walk (n - k) n k h rfl hk Q hIrr i]
    refine Or.inr ⟨u, huSL, SimpleGraph.Walk.cons hiv w, fun x hx => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx1
    · exact Or.inl rfl
    · obtain ⟨m, _, rfl⟩ := hw x hx1
      exact Or.inr (by simp [interiorEmbed])

/-- Theorem 3.5 (Spectral Properties of Kron Reduction): for a symmetric irreducible loopy
Laplacian Q of order n and boundary nodes alpha = I_k with 2 <= k < n:
(1) for every r in I_k, lambda_r(Q) <= lambda_r(Q_red) <= lambda_r(Q[alpha, alpha]) <= lambda_{r+n-k}(Q);
(2) for every r in I_k, the loop-less Laplacian eigenvalues satisfy inequalities (3.7) and (3.8). -/
def claim_5 : Prop :=
  ∀ (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hIrr : IsIrreducibleLaplacian Q),
    let h := le_of_lt hkn
    have hk : 0 < k := by omega
    let hQ : Q.IsHermitian := isSymm_to_isHermitian hIrr.1.1
    let hRed : (kronRed h Q).IsHermitian :=
      isSymm_to_isHermitian (kronRed_isLoopyLaplacian h hk Q hIrr).1
    let hAA : (blockAA h Q).IsHermitian := isSymm_to_isHermitian (by
      ext i j; exact congrFun (congrFun hIrr.1.1 (boundaryEmbed h i)) (boundaryEmbed h j))
    let hL : (looplessOf Q).IsHermitian :=
      isSymm_to_isHermitian (looplessOf_isLoopless Q hIrr.1).1.1
    let hLred : (looplessOf (kronRed h Q)).IsHermitian :=
      isSymm_to_isHermitian (looplessOf_isLoopless _ (kronRed_isLoopyLaplacian h hk Q hIrr)).1.1
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, lt_of_lt_of_le hk h⟩, Finset.mem_univ _⟩
    ∀ r : Fin k,
      (eigAsc hQ ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ ≤
          eigAsc hRed ⟨r.val, by simp⟩ ∧
        eigAsc hRed ⟨r.val, by simp⟩ ≤ eigAsc hAA ⟨r.val, by simp⟩ ∧
        eigAsc hAA ⟨r.val, by simp⟩ ≤
          eigAsc hQ ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩) ∧
      (eigAsc hLred ⟨r.val, by simp⟩ +
          Finset.univ.sup' hk_ne (fun i : Fin k => adjOf (kronRed h Q) i i) ≥
        eigAsc hL ⟨r.val, by simp only [Fintype.card_fin]; omega⟩ +
          Finset.univ.inf' hn_ne (fun i : Fin n => adjOf Q i i)) ∧
      (eigAsc hLred ⟨r.val, by simp⟩ +
          Finset.univ.inf' hk_ne (fun i : Fin k => adjOf (kronRed h Q) i i) ≤
        eigAsc hL ⟨r.val + (n - k), by simp only [Fintype.card_fin]; omega⟩ +
          Finset.univ.sup' hn_ne (fun i : Fin n => adjOf Q i i))

theorem prove_claim_5 : claim_5 := by
  unfold claim_5
  intro n k hk2 hkn Q hIrr
  dsimp only
  intro r
  have hk : 0 < k := by omega
  have h := le_of_lt hkn
  have h1 := kronRed_spectral_interlacing h hk Q hIrr r
  have h2 := kronRed_selfLoop_spectral_bounds h hk Q hIrr r
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ ⟨⟨0, lt_of_lt_of_le hk h⟩, Finset.mem_univ _⟩
  exact ⟨h1, h2.1, h2.2⟩

/-- Lemma 3.6 (Spectral Interlacing Property): for any complex Hermitian positive semidefinite
matrix A of order n and any nonempty proper subset beta of I_n such that A[beta, beta] is
nonsingular, every r in I_{n - |beta|} satisfies
lambda_r(A) <= lambda_r(A / A[beta, beta]) <= lambda_r(A(beta, beta)) <= lambda_{r + |beta|}(A). -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hPSD : IsHermitianPSD A) (β : Finset (Fin n)),
    β.Nonempty →
    β ≠ Finset.univ →
    IsUnit (subMat A β β).det →
    ∀ r : Fin (Fintype.card {i : Fin n // i ∈ βᶜ}),
      let S : Matrix {i : Fin n // i ∈ βᶜ} {j : Fin n // j ∈ βᶜ} ℂ :=
        subMat A βᶜ βᶜ - subMat A βᶜ β * (subMat A β β)⁻¹ * subMat A β βᶜ
      ∃ (hS : S.IsHermitian) (hSub : (subMat A βᶜ βᶜ).IsHermitian),
        eigAsc hPSD.1 ⟨r.val, by
          have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} ≤ n := by
            rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ _) (by simp)
          simp only [Fintype.card_fin]; omega⟩ ≤ eigAsc hS r ∧
        eigAsc hS r ≤ eigAsc hSub r ∧
        eigAsc hSub r ≤ eigAsc hPSD.1 ⟨r.val + β.card, by
          have hcard : Fintype.card {i : Fin n // i ∈ βᶜ} + β.card = n := by
            rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
            have hle : β.card ≤ n := by simpa using Finset.card_le_univ β
            omega
          simp only [Fintype.card_fin]; omega⟩

theorem prove_claim_6 : claim_6 := by
  intro n A hPSD β _ _ hβ_inv r
  exact schur_interlacing hPSD β hβ_inv r

/-- Theorem 3.7 (Algebraic Properties of Kron Reduction): for a symmetric irreducible loopy
Laplacian Q of order n and boundary nodes alpha = I_k with 2 <= k < n:
(1) Q_red is irreducible;
(2) Q_red[i, j] <= Q[alpha, alpha][i, j] and A_red[i, j] >= A[alpha, alpha][i, j] for all i, j in alpha;
(3) Q_red = L / L(alpha, alpha) + diag(Delta_alpha) + S where S is symmetric and entrywise
nonnegative, and A_red[i, i] = Delta_i + sum_j Q_ac[i, j] Delta_{k + j};
(4) if the interior subgraph is connected, each boundary node is adjacent to at least one interior
node, and at least one interior node has a positive self-loop, then S and Q_ac are entrywise positive. -/
def claim_7 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    let h := le_of_lt hkn
    let L := looplessOf Q
    let Dα := Matrix.diagonal (fun i : Fin k => adjOf Q (boundaryEmbed h i) (boundaryEmbed h i))
    let Dβ := Matrix.diagonal (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j))
    let S := kronAc h L * (1 + Dβ * (blockBB h L)⁻¹)⁻¹ * Dβ * (kronAc h L).transpose
    IsIrreducibleLaplacian (kronRed h Q) ∧
    (∀ i j : Fin k, kronRed h Q i j ≤ blockAA h Q i j) ∧
    (∀ i j : Fin k, adjOf (kronRed h Q) i j ≥ blockAA h (adjOf Q) i j) ∧
    (kronRed h Q = kronRed h L + Dα + S ∧
      IsUnit (1 + Dβ * (blockBB h L)⁻¹).det ∧
      S.IsSymm ∧
      (∀ i j : Fin k, 0 ≤ S i j) ∧
      (∀ i : Fin k, adjOf (kronRed h Q) i i =
        adjOf Q (boundaryEmbed h i) (boundaryEmbed h i) +
          ∑ j : Fin (n - k), kronAc h Q i j * adjOf Q (interiorEmbed h j) (interiorEmbed h j))) ∧
    ((graphOf (blockBB h Q)).Connected →
      (∀ i : Fin k, ∃ j : Fin (n - k), (graphOf Q).Adj (boundaryEmbed h i) (interiorEmbed h j)) →
      (∃ j : Fin (n - k), 0 < adjOf Q (interiorEmbed h j) (interiorEmbed h j)) →
      (∀ i j : Fin k, 0 < S i j) ∧ (∀ i : Fin k, ∀ j : Fin (n - k), 0 < kronAc h Q i j))

theorem prove_claim_7 : claim_7 := by
  intro n k hk2 hkn Q hIrr
  have hk : 0 < k := by omega
  have h := le_of_lt hkn
  have hD := kronRed_selfLoop_decomp h hk Q hIrr
  have hUnitInv : IsUnit (1 + Matrix.diagonal
      (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j)) *
      (blockBB h (looplessOf Q))⁻¹).det := by
    have hLIrr := looplessOf_irreducible Q hIrr
    have hne : (initFinset h).Nonempty := ⟨⟨0, lt_of_lt_of_le hk h⟩, by simp [initFinset, hk]⟩
    have hUnitL : IsUnit (blockBB h (looplessOf Q)).det := by
      have hsub := subMat_compl_det_isUnit (looplessOf Q) hLIrr (initFinset h) hne
      have heq : blockBB h (looplessOf Q) =
          (subMat (looplessOf Q) (initFinset h)ᶜ (initFinset h)ᶜ).submatrix
            (interiorEquiv h) (interiorEquiv h) := by
        ext a b; rfl
      rw [heq, Matrix.det_submatrix_equiv_self]; exact hsub
    have hUnitQ : IsUnit (blockBB h Q).det := by
      have hsub := subMat_compl_det_isUnit Q hIrr (initFinset h) hne
      have heq : blockBB h Q =
          (subMat Q (initFinset h)ᶜ (initFinset h)ᶜ).submatrix
            (interiorEquiv h) (interiorEquiv h) := by
        ext a b; rfl
      rw [heq, Matrix.det_submatrix_equiv_self]; exact hsub
    have hBB : blockBB h Q = blockBB h (looplessOf Q) +
        Matrix.diagonal (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j)) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [blockBB, looplessOf, adjOf, Matrix.diagonal]
      · have hne' : interiorEmbed h a ≠ interiorEmbed h b := fun heq =>
          hab (Fin.ext (by have := congrArg Fin.val heq; simp only [interiorEmbed] at this; omega))
        simp [blockBB, looplessOf, Matrix.diagonal, hab, hne']
    have hfac : (1 + Matrix.diagonal
        (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j)) *
        (blockBB h (looplessOf Q))⁻¹) * blockBB h (looplessOf Q) = blockBB h Q := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hUnitL, Matrix.mul_one, hBB]
    have hdet : (1 + Matrix.diagonal
        (fun j : Fin (n - k) => adjOf Q (interiorEmbed h j) (interiorEmbed h j)) *
        (blockBB h (looplessOf Q))⁻¹).det * (blockBB h (looplessOf Q)).det = (blockBB h Q).det := by
      rw [← Matrix.det_mul, hfac]
    exact isUnit_of_mul_isUnit_left (hdet.symm ▸ hUnitQ)
  refine ⟨kronRed_irreducible h hk Q hIrr,
    kronRed_le_blockAA h hk Q hIrr,
    adjOf_kronRed_ge_blockAA h hk Q hIrr,
    ⟨hD.1, hUnitInv, hD.2.2.1, hD.2.2.2, fun i => ?_⟩,
    fun hInt hBdry hSL => kronRed_selfLoop_S_pos h hk Q hIrr hInt hBdry hSL⟩
  simpa [adjOf] using kronRed_rowSum h hk Q hIrr i

/-- Lemma 3.8 (Sherman-Morrison Formula): for complex n by n matrices A, B with A and A + B
nonsingular, (A + B)^{-1} = A^{-1} - A^{-1} (I + B A^{-1})^{-1} B A^{-1}; and when B = Delta u v^T
for real Delta, u, v, (A + Delta u v^T)^{-1} = A^{-1} - (Delta / (1 + Delta v^T A^{-1} u)) A^{-1} u v^T A^{-1}. -/
def claim_8 : Prop :=
  (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsUnit A.det → IsUnit (A + B).det →
      (A + B)⁻¹ = A⁻¹ - A⁻¹ * (1 + B * A⁻¹)⁻¹ * B * A⁻¹) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (d : ℝ) (u v : Fin n → ℝ),
      IsUnit A.det →
      IsUnit (A + (d : ℂ) • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun i => (v i : ℂ))).det →
      (A + (d : ℂ) • Matrix.vecMulVec (fun i => (u i : ℂ)) (fun i => (v i : ℂ)))⁻¹
        = A⁻¹ - ((d : ℂ) / (1 + (d : ℂ) * dotProduct (fun i => (v i : ℂ))
              (A⁻¹.mulVec (fun i => (u i : ℂ))))) •
            Matrix.vecMulVec (A⁻¹.mulVec (fun i => (u i : ℂ)))
              (Matrix.vecMul (fun i => (v i : ℂ)) A⁻¹))

theorem prove_claim_8 : claim_8 := by
  refine ⟨fun n A B hA hAB => smGeneral n A B hA hAB, ?_⟩
  intro n A d u v hA hAB
  exact smRankOne n A (d : ℂ) (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) hA hAB

/-- Theorem 3.9 (Resistive Properties of Kron Reduction): for a symmetric irreducible loopy
Laplacian Q of order n and boundary nodes alpha = I_k with 2 <= k < n:
(1) effective resistance between boundary nodes is invariant under Kron reduction;
(2) for strictly loopy Q, effective resistance computed from Q^{-1} equals effective resistance
computed from the augmented Laplacian Q_hat^dagger;
(3) for strictly loopy Q, effective resistance R_{ij} is at most the loop-less effective resistance. -/
def claim_9 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    (∀ i j : Fin k, effRes Q (boundaryEmbed (le_of_lt hkn) i) (boundaryEmbed (le_of_lt hkn) j) =
      effRes (kronRed (le_of_lt hkn) Q) i j) ∧
    (IsStrictlyLoopyLaplacian Q →
      ∀ i j : Fin n,
        let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
        effRes Q i j = dotProduct v (Q⁻¹.mulVec v) ∧
        dotProduct v (Q⁻¹.mulVec v) =
          effRes (augmentedLaplacian Q) (Fin.castSucc i) (Fin.castSucc j)) ∧
    (IsStrictlyLoopyLaplacian Q →
      ∀ i j : Fin n, effRes Q i j ≤ effRes (looplessOf Q) i j)

theorem prove_claim_9 : claim_9 := by
  intro n k hk2 hkn Q hIrr
  have hk : 0 < k := by omega
  have hn : 0 < n := by omega
  refine ⟨fun i j => effRes_kronRed_invariant (le_of_lt hkn) hk Q hIrr i j, ?_,
    fun hSL i j => effRes_strictlyLoopy_le_loopless Q hIrr hSL i j⟩
  intro hSL i j
  have hPD := strictlyLoopy_posDef Q hIrr hSL
  have hUnit : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp (hPD.posSemidef.posDef_iff_isUnit.mp hPD)
  exact ⟨by simp [effRes, moorePenrose_eq_inv Q hUnit],
    effRes_augmented_invariant hn Q hIrr hSL i j⟩

/-- Lemma 3.10 (Shift and Grounded Derivation of Effective Resistance): for a symmetric irreducible
loop-less Laplacian L of order n:
(1) for any delta != 0, (L + (delta / n) 1_{n x n})^{-1} = L^dagger + (1 / (delta n)) 1_{n x n};
(2) for any delta != 0 and i, j in I_n, R_{ij} = (e_i - e_j)^T (L + (delta / n) 1_{n x n})^{-1} (e_i - e_j);
(3) if n >= 3, then for all i, j in I_{n - 1}, R_{ij} = (e_i - e_j)^T L(n, n)^{-1} (e_i - e_j). -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian L →
    IsLooplessLaplacian L →
    (∀ δ : ℝ, δ ≠ 0 →
      IsUnit (L + (δ / (n : ℝ)) • onesMat n).det ∧
      (L + (δ / (n : ℝ)) • onesMat n)⁻¹ = moorePenrose L + (1 / (δ * (n : ℝ))) • onesMat n) ∧
    (∀ δ : ℝ, δ ≠ 0 → ∀ i j : Fin n,
      let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
      effRes L i j = dotProduct v ((L + (δ / (n : ℝ)) • onesMat n)⁻¹.mulVec v)) ∧
    (∀ _hn3 : 3 ≤ n,
      let hsub : n - 1 ≤ n := Nat.sub_le n 1
      let Lsub : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
        L.submatrix (boundaryEmbed hsub) (boundaryEmbed hsub)
      IsUnit Lsub.det ∧
      ∀ i j : Fin (n - 1),
        let v : Fin (n - 1) → ℝ := Pi.single i 1 - Pi.single j 1
        effRes L (boundaryEmbed hsub i) (boundaryEmbed hsub j) = dotProduct v (Lsub⁻¹.mulVec v))

theorem prove_claim_10 : claim_10 := by
  intro n L hIrr hLL
  refine ⟨fun δ hδ => loopless_shift_inv L hIrr hLL δ hδ, ?_, ?_⟩
  · intro δ hδ i j
    have hInv := (loopless_shift_inv L hIrr hLL δ hδ).2
    simp only [effRes]
    rw [hInv, Matrix.add_mulVec, Matrix.smul_mulVec, onesMat_mulVec_single_sub, smul_zero, add_zero]
  · intro hn3
    cases n with
    | zero => omega
    | succ m =>
      have hm : 0 < m := by omega
      have hDir := dirichlet_inv_eq_pinv hm L hIrr hLL
      have hSubEq : L.submatrix (boundaryEmbed (Nat.sub_le (m + 1) 1))
          (boundaryEmbed (Nat.sub_le (m + 1) 1)) = L.submatrix Fin.castSucc Fin.castSucc := by
        ext a b; rfl
      refine ⟨hSubEq.symm ▸ hDir.1, fun i j => ?_⟩
      have ⟨_, hSym, _, _, _, _⟩ := loopless_moorePenrose_props L hIrr hLL
      have hL0Sym : (L.submatrix Fin.castSucc Fin.castSucc)⁻¹.IsSymm := by
        unfold Matrix.IsSymm
        rw [Matrix.transpose_nonsing_inv]
        congr 1; ext a b; exact congrFun (congrFun hIrr.1.1 (Fin.castSucc a)) (Fin.castSucc b)
      have hExp : dotProduct (Pi.single i (1 : ℝ) - Pi.single j 1)
          ((L.submatrix Fin.castSucc Fin.castSucc)⁻¹.mulVec (Pi.single i 1 - Pi.single j 1)) =
          (L.submatrix Fin.castSucc Fin.castSucc)⁻¹ i i +
          (L.submatrix Fin.castSucc Fin.castSucc)⁻¹ j j -
          2 * (L.submatrix Fin.castSucc Fin.castSucc)⁻¹ i j := by
        have hs : (L.submatrix Fin.castSucc Fin.castSucc)⁻¹ j i =
            (L.submatrix Fin.castSucc Fin.castSucc)⁻¹ i j := congrFun (congrFun hL0Sym i) j
        simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub, sub_dotProduct,
          single_dotProduct, one_mul, Matrix.col_apply, hs]
        ring
      have hbi : boundaryEmbed (Nat.sub_le (m + 1) 1) i = Fin.castSucc i := by ext; rfl
      have hbj : boundaryEmbed (Nat.sub_le (m + 1) 1) j = Fin.castSucc j := by ext; rfl
      dsimp only
      rw [hSubEq, hExp, hbi, hbj, effRes_expand L hSym, hDir.2 i i, hDir.2 j j, hDir.2 i j]
      have hs1 : moorePenrose L (Fin.last m) (Fin.castSucc i) =
          moorePenrose L (Fin.castSucc i) (Fin.last m) :=
        congrFun (congrFun hSym (Fin.castSucc i)) (Fin.last m)
      have hs2 : moorePenrose L (Fin.last m) (Fin.castSucc j) =
          moorePenrose L (Fin.castSucc j) (Fin.last m) :=
        congrFun (congrFun hSym (Fin.castSucc j)) (Fin.last m)
      linarith

/-- Lemma 3.11 (Impedance and Effective Resistance Matrix): for a symmetric irreducible loopy
Laplacian Q of order n:
(1) in the loop-less case, Q^dagger[i, j] is recovered from the effective resistance matrix R by (3.14);
(2) in the strictly loopy case, Q_hat^dagger and Q^{-1} are recovered from the augmented effective
resistance matrix by (3.15) and (3.16);
(3) in the Kron-reduced case (2 <= k < n), the same three formulas recover Q_red^dagger,
Q_hat_red^dagger, and Q_red^{-1} with n replaced by |alpha| = k. -/
def claim_11 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    (IsLooplessLaplacian Q → ∀ i j : Fin n,
      moorePenrose Q i j =
        -(1 / 2 : ℝ) * (effRes Q i j -
          (1 / (n : ℝ)) * ∑ r : Fin n, (effRes Q i r + effRes Q j r) +
          (1 / ((n : ℝ) ^ 2)) * ∑ r : Fin n, ∑ s : Fin n, effRes Q r s)) ∧
    (IsStrictlyLoopyLaplacian Q →
      (∀ i j : Fin (n + 1),
        moorePenrose (augmentedLaplacian Q) i j =
          -(1 / 2 : ℝ) * (effRes (augmentedLaplacian Q) i j -
            (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ r : Fin (n + 1),
                (effRes (augmentedLaplacian Q) i r + effRes (augmentedLaplacian Q) j r) +
            (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) *
              ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), effRes (augmentedLaplacian Q) r s)) ∧
      (∀ i j : Fin n,
        Q⁻¹ i j =
          (1 / 2 : ℝ) * (effRes (augmentedLaplacian Q) (Fin.castSucc i) (Fin.last n) +
            effRes (augmentedLaplacian Q) (Fin.castSucc j) (Fin.last n) -
            effRes (augmentedLaplacian Q) (Fin.castSucc i) (Fin.castSucc j)))) ∧
    (∀ (k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n),
      let h := le_of_lt hkn
      (IsLooplessLaplacian Q → ∀ i j : Fin k,
        moorePenrose (kronRed h Q) i j =
          -(1 / 2 : ℝ) * (effRes Q (boundaryEmbed h i) (boundaryEmbed h j) -
            (1 / (k : ℝ)) * ∑ r : Fin k,
              (effRes Q (boundaryEmbed h i) (boundaryEmbed h r) +
                effRes Q (boundaryEmbed h j) (boundaryEmbed h r)) +
            (1 / ((k : ℝ) ^ 2)) * ∑ r : Fin k, ∑ s : Fin k,
              effRes Q (boundaryEmbed h r) (boundaryEmbed h s))) ∧
      (IsStrictlyLoopyLaplacian Q →
        (∀ i j : Fin (k + 1),
          moorePenrose (kronRedAug h Q) i j =
            -(1 / 2 : ℝ) * (effRes (augmentedLaplacian Q)
                (augBoundaryEquiv h i).val (augBoundaryEquiv h j).val -
              (1 / ((k + 1 : ℕ) : ℝ)) * ∑ r : Fin (k + 1),
                (effRes (augmentedLaplacian Q)
                    (augBoundaryEquiv h i).val (augBoundaryEquiv h r).val +
                  effRes (augmentedLaplacian Q)
                    (augBoundaryEquiv h j).val (augBoundaryEquiv h r).val) +
              (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
                effRes (augmentedLaplacian Q)
                  (augBoundaryEquiv h r).val (augBoundaryEquiv h s).val)) ∧
        (∀ i j : Fin k,
          (kronRed h Q)⁻¹ i j =
            (1 / 2 : ℝ) *
              (effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) +
                effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h j)) (Fin.last n) -
                effRes (augmentedLaplacian Q)
                  (Fin.castSucc (boundaryEmbed h i)) (Fin.castSucc (boundaryEmbed h j))))))

theorem prove_claim_11 : claim_11 := by
  intro n Q hIrr
  have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr hIrr.2.nonempty
  refine ⟨fun hLL i j => loopless_pinv_from_effRes Q hIrr hLL i j, ?_, ?_⟩
  · intro hSL
    have hAugIrr := augmentedLaplacian_isIrreducible Q hIrr hSL
    have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
    exact ⟨fun i j => loopless_pinv_from_effRes _ hAugIrr hAugLL i j,
      fun i j => strictlyLoopy_inv_from_effRes hn Q hIrr hSL i j⟩
  · intro k hk2 hkn
    have hk : 0 < k := by omega
    have h := le_of_lt hkn
    have hRedIrr := kronRed_irreducible h hk Q hIrr
    refine ⟨?_, ?_⟩
    · intro hLL i j
      have hRedLL := kronRed_isLooplessLaplacian h hk Q hIrr hLL
      have h1 := loopless_pinv_from_effRes (kronRed h Q) hRedIrr hRedLL i j
      simp_rw [effRes_kronRed_invariant h hk Q hIrr]
      exact h1
    · intro hSL
      have hRedSL := kronRed_isStrictlyLoopyLaplacian h hk Q hIrr hSL
      have hComm := augmentedLaplacian_kronRed_comm h Q hIrr hSL
      have hAugIrr := augmentedLaplacian_isIrreducible Q hIrr hSL
      have hAugLL := augmentedLaplacian_isLoopless Q hIrr.1
      have hRedAugIrr := augmentedLaplacian_isIrreducible _ hRedIrr hRedSL
      have hRedAugLL := augmentedLaplacian_isLoopless _ hRedIrr.1
      have hRes_eq : ∀ a b : Fin (k + 1),
          effRes (augmentedLaplacian Q) (augBoundaryEquiv h a).val (augBoundaryEquiv h b).val =
            effRes (augmentedLaplacian (kronRed h Q)) a b := by
        intro a b
        let Qhat := augmentedLaplacian Q
        have hBne : (augBoundaryFinset h).Nonempty := ⟨Fin.last n, by simp [augBoundaryFinset]⟩
        have hUnitInt := subMat_compl_det_isUnit Qhat hAugIrr (augBoundaryFinset h) hBne
        let xFull : Fin (n + 1) → ℝ :=
          Pi.single (augBoundaryEquiv h a).val 1 - Pi.single (augBoundaryEquiv h b).val 1
        let xRed : Fin (k + 1) → ℝ := Pi.single a 1 - Pi.single b 1
        have ⟨_, _, hQhatX, _, _, _⟩ := loopless_moorePenrose_props Qhat hAugIrr hAugLL
        have ⟨_, _, hRedHatX, _, _, _⟩ := loopless_moorePenrose_props _ hRedAugIrr hRedAugLL
        let vFull := (moorePenrose Qhat).mulVec xFull
        have hQv : Qhat.mulVec vFull = xFull := by
          dsimp [vFull]
          rw [Matrix.mulVec_mulVec, hQhatX, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, onesMat_mulVec_single_sub, smul_zero, sub_zero]
        let vA : {x : Fin (n + 1) // x ∈ augBoundaryFinset h} → ℝ := fun x => vFull x.val
        let vB : {x : Fin (n + 1) // x ∈ (augBoundaryFinset h)ᶜ} → ℝ := fun x => vFull x.val
        have hEqB : (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)).mulVec vA +
            (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ).mulVec vB = 0 := by
          funext c
          have h0 := congrFun hQv c.val
          have hrhs : xFull c.val = 0 := by
            have hc := Finset.mem_compl.mp c.property
            have h1 : c.val ≠ (augBoundaryEquiv h a).val := fun heq =>
              hc (heq ▸ (augBoundaryEquiv h a).property)
            have h2 : c.val ≠ (augBoundaryEquiv h b).val := fun heq =>
              hc (heq ▸ (augBoundaryEquiv h b).property)
            simp [xFull, h1, h2]
          rw [hrhs] at h0
          simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, subMat,
            Matrix.submatrix_apply, vA, vB] at h0 ⊢
          rw [← sum_fin_split (augBoundaryFinset h) (fun t => Qhat c.val t * vFull t)]
          exact h0
        have hvB : vB = -((subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹ *
            subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)).mulVec vA := by
          have h1 := eq_neg_of_add_eq_zero_right hEqB
          have h2 := congrArg (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹.mulVec h1
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnitInt, Matrix.one_mulVec,
            Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h2
          exact h2
        let vRed : Fin (k + 1) → ℝ := fun r => vA (augBoundaryEquiv h r)
        have hRed_eq : (augmentedLaplacian (kronRed h Q)).mulVec vRed = xRed := by
          rw [← hComm]
          funext r
          have h0 := congrFun hQv (augBoundaryEquiv h r).val
          have hrhs : xFull (augBoundaryEquiv h r).val = xRed r := by
            have h1 : (augBoundaryEquiv h r).val = (augBoundaryEquiv h a).val ↔ r = a :=
              ⟨fun heq => (augBoundaryEquiv h).injective (Subtype.ext heq), fun heq => by rw [heq]⟩
            have h2 : (augBoundaryEquiv h r).val = (augBoundaryEquiv h b).val ↔ r = b :=
              ⟨fun heq => (augBoundaryEquiv h).injective (Subtype.ext heq), fun heq => by rw [heq]⟩
            simp [xFull, xRed, Pi.single_apply, h1, h2]
          rw [hrhs] at h0
          have hSchur_vA : ((schurComp Qhat (augBoundaryFinset h)).mulVec vA)
              (augBoundaryEquiv h r) = xRed r := by
            have hsum : ((subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)).mulVec vA +
                (subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)ᶜ).mulVec vB)
                  (augBoundaryEquiv h r) = xRed r := by
              simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subMat,
                Matrix.submatrix_apply, vA, vB]
              rw [← sum_fin_split (augBoundaryFinset h)
                (fun t => Qhat (augBoundaryEquiv h r).val t * vFull t)]
              exact h0
            rw [hvB, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hsum
            have hsub_eq : (subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)).mulVec vA +
                -(subMat Qhat (augBoundaryFinset h) (augBoundaryFinset h)ᶜ *
                  (subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)ᶜ)⁻¹ *
                  subMat Qhat (augBoundaryFinset h)ᶜ (augBoundaryFinset h)).mulVec vA =
                (schurComp Qhat (augBoundaryFinset h)).mulVec vA := by
              rw [← sub_eq_add_neg, ← Matrix.sub_mulVec]; rfl
            rwa [hsub_eq] at hsum
          have hsub_mv : ((kronRedAug h Q).mulVec vRed) r =
              ((schurComp Qhat (augBoundaryFinset h)).mulVec vA) (augBoundaryEquiv h r) := by
            simp only [kronRedAug, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, vRed]
            exact Fintype.sum_equiv (augBoundaryEquiv h) _ _ fun _ => rfl
          rw [hsub_mv, hSchur_vA]
        let uRed := (moorePenrose (augmentedLaplacian (kronRed h Q))).mulVec xRed
        have hRu : (augmentedLaplacian (kronRed h Q)).mulVec uRed = xRed := by
          dsimp [uRed]
          rw [Matrix.mulVec_mulVec, hRedHatX, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, onesMat_mulVec_single_sub, smul_zero, sub_zero]
        have hdiff0 : (augmentedLaplacian (kronRed h Q)).mulVec (vRed - uRed) = 0 := by
          rw [Matrix.mulVec_sub, hRed_eq, hRu, sub_self]
        have hconst := quadForm_irreducible_const _ hRedAugIrr (vRed - uRed)
          (by rw [hdiff0, dotProduct_zero])
        have hdot1 : dotProduct xRed vRed = dotProduct xRed uRed := by
          have h0 : dotProduct xRed (vRed - uRed) = 0 := by
            simp only [xRed, sub_dotProduct, single_dotProduct, one_mul]
            linarith [hconst a b]
          rw [dotProduct_sub] at h0; linarith
        have hdot2 : dotProduct xFull vFull = dotProduct xRed vRed := by
          simp only [xFull, xRed, sub_dotProduct, single_dotProduct, one_mul, vRed, vA]
        exact hdot2.trans hdot1
      refine ⟨?_, ?_⟩
      · intro i j
        rw [hComm]
        simp_rw [hRes_eq]
        exact loopless_pinv_from_effRes _ hRedAugIrr hRedAugLL i j
      · intro i j
        have h1 := strictlyLoopy_inv_from_effRes hk (kronRed h Q) hRedIrr hRedSL i j
        have he1 : (augBoundaryEquiv h (Fin.castSucc i)).val = Fin.castSucc (boundaryEmbed h i) := by
          simp [augBoundaryEquiv]
        have he2 : (augBoundaryEquiv h (Fin.castSucc j)).val = Fin.castSucc (boundaryEmbed h j) := by
          simp [augBoundaryEquiv]
        have he3 : (augBoundaryEquiv h (Fin.last k)).val = Fin.last n := by
          simp [augBoundaryEquiv]
        rw [← he1, ← he2, ← he3, hRes_eq, hRes_eq, hRes_eq]
        exact h1

/-- Theorem 3.12 (Equivalence of Uniformity in Effective Resistance and Kron Reduction):
for a symmetric irreducible loopy Laplacian Q of order n and boundary nodes alpha = I_k with
2 <= k < n:
- In the loop-less case, uniform effective resistance r > 0 among boundary nodes is equivalent to
  uniform reduced edge weights a > 0, with r = 2 / (k a).
- In the strictly loopy case, uniform boundary-to-boundary resistance r > 0 and uniform
  boundary-to-ground resistance g > 0 in the augmented network are equivalent to uniform reduced
  edge weights a > 0 and uniform reduced self-loops b >= 0, with r = 2 / (k a + b) and
  g = (a + b) / (b (a k + b)). -/
def claim_12 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    let h := le_of_lt hkn
    (IsLooplessLaplacian Q →
      ((∃ r > 0, ∀ i j : Fin k, i ≠ j → effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = r) ↔
        (∃ a > 0, ∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a)) ∧
      (∀ r > 0, ∀ a > 0,
        (∀ i j : Fin k, i ≠ j → effRes Q (boundaryEmbed h i) (boundaryEmbed h j) = r) →
        (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) →
        r = 2 / ((k : ℝ) * a))) ∧
    (IsStrictlyLoopyLaplacian Q →
      (((∃ r > 0, ∀ i j : Fin k, i ≠ j →
          effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
            (Fin.castSucc (boundaryEmbed h j)) = r) ∧
        (∃ g > 0, ∀ i : Fin k,
          effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) = g)) ↔
        (∃ a > 0, ∃ b ≥ 0,
          (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) ∧
          (∀ i : Fin k, adjOf (kronRed h Q) i i = b))) ∧
      (∀ r > 0, ∀ g > 0, ∀ a > 0, ∀ b ≥ 0,
        (∀ i j : Fin k, i ≠ j →
          effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i))
            (Fin.castSucc (boundaryEmbed h j)) = r) →
        (∀ i : Fin k,
          effRes (augmentedLaplacian Q) (Fin.castSucc (boundaryEmbed h i)) (Fin.last n) = g) →
        (∀ i j : Fin k, i ≠ j → adjOf (kronRed h Q) i j = a) →
        (∀ i : Fin k, adjOf (kronRed h Q) i i = b) →
        r = 2 / ((k : ℝ) * a + b) ∧ g = (a + b) / (b * (a * (k : ℝ) + b))))

theorem prove_claim_12 : claim_12 := by
  intro n k hk2 hkn Q hIrr
  exact ⟨fun hLL => uniform_loopless_equiv (le_of_lt hkn) hk2 Q hIrr hLL,
    fun hSL => uniform_strictlyLoopy_equiv (le_of_lt hkn) hk2 Q hIrr hSL⟩

/-- Lemma 3.14 (Uniform Laplacian Matrices and their Inverses): for Q = a(n I_n - 1_{n x n}) + b I_n
with a > 0 and b >= 0:
(1) for b = 0, Q^dagger = (1 / (n^2 a^2)) Q = (1 / (n^2 a)) (n I_n - 1_{n x n});
(2) for b > 0, Q is invertible with positive inverse -(a / (b(an + b)))(n I_n - 1_{n x n}) + (1/b) I_n;
(3) for b > 0, the Moore-Penrose pseudoinverse of the augmented Laplacian Q_hat is the augmented
uniform Laplacian with parameters d = 1 / (b (n + 1)^2) and c = -d (a - (n + 2) b) / (a n + b). -/
def claim_13 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℝ), 0 < a →
    (moorePenrose (uniformLaplacian n a 0) =
        (1 / ((n : ℝ) ^ 2 * a ^ 2)) • uniformLaplacian n a 0 ∧
      moorePenrose (uniformLaplacian n a 0) =
        (1 / ((n : ℝ) ^ 2 * a)) •
          ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n)) ∧
    (∀ b : ℝ, 0 < b →
      IsUnit (uniformLaplacian n a b).det ∧
      (uniformLaplacian n a b)⁻¹ =
        -(a / (b * (a * (n : ℝ) + b))) •
            ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - onesMat n) +
          (1 / b) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i j : Fin n, 0 < (uniformLaplacian n a b)⁻¹ i j)) ∧
    (∀ b : ℝ, 0 < b →
      let d : ℝ := 1 / (b * ((n : ℝ) + 1) ^ 2)
      let c : ℝ := -d * (a - ((n : ℝ) + 2) * b) / (a * (n : ℝ) + b)
      moorePenrose (augmentedLaplacian (uniformLaplacian n a b)) =
        augmentedLaplacian (uniformLaplacian n c d))

theorem prove_claim_13 : claim_13 := by
  intro n _ a ha
  exact ⟨uniformLaplacian_loopless_pinv n a ha,
    fun b hb => uniformLaplacian_loopy_inv n a b ha hb,
    fun b hb => uniformLaplacian_augmented_pinv n a b ha hb⟩

/-- Theorem 3.15 (Perturbation of the Interior Network): for a symmetric irreducible loopy
Laplacian Q of order n, boundary nodes alpha = I_k with 2 <= k < n, distinct interior nodes
i, j in I_{n - k}, and rank-one perturbation W = Delta (e_{i+k} - e_{j+k})(e_{i+k} - e_{j+k})^T
such that Qtilde = Q + W remains an irreducible loopy Laplacian:
(1) Qtilde_red = Q_red + (Delta / (1 + Delta R_int[i, j])) Q_ac (e_i - e_j)(e_i - e_j)^T Q_ac^T
with R_int[i, j] = (e_i - e_j)^T Q(alpha, alpha)^{-1} (e_i - e_j) >= 0;
(2) for any p, q in I_n, Rtilde_{p q} = R_{p q} - (Delta / (1 + Delta R_{i+k, j+k})) *
((e_p - e_q)^T Q^dagger (e_{i+k} - e_{j+k}))^2, with Rtilde_{p q} <= R_{p q} if Delta > 0
and Rtilde_{p q} >= R_{p q} if Delta < 0. -/
def claim_14 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLaplacian Q →
    ∀ (i j : Fin (n - k)), i ≠ j → ∀ (Δ : ℝ),
    let h := le_of_lt hkn
    let u : Fin (n - k) → ℝ := Pi.single i 1 - Pi.single j 1
    let w : Fin n → ℝ := Pi.single (interiorEmbed h i) 1 - Pi.single (interiorEmbed h j) 1
    let Qtilde := Q + Δ • Matrix.vecMulVec w w
    IsIrreducibleLaplacian Qtilde →
    let Rint : ℝ := dotProduct u ((blockBB h Q)⁻¹.mulVec u)
    (0 ≤ Rint ∧
      kronRed h Qtilde = kronRed h Q +
        (Δ / (1 + Δ * Rint)) • Matrix.vecMulVec ((kronAc h Q).mulVec u) ((kronAc h Q).mulVec u)) ∧
    (∀ p q : Fin n,
      let v : Fin n → ℝ := Pi.single p 1 - Pi.single q 1
      effRes Qtilde p q = effRes Q p q -
        (Δ / (1 + Δ * effRes Q (interiorEmbed h i) (interiorEmbed h j))) *
          (dotProduct v ((moorePenrose Q).mulVec w)) ^ 2 ∧
      (0 < Δ → effRes Qtilde p q ≤ effRes Q p q) ∧
      (Δ < 0 → effRes Qtilde p q ≥ effRes Q p q))

theorem prove_claim_14 : claim_14 := by
  unfold claim_14
  intro n k hk2 hkn Q hIrr i j _ Δ
  dsimp only
  intro hPert
  have hk : 0 < k := by omega
  exact ⟨perturbation_kronRed (le_of_lt hkn) hk Q hIrr i j Δ hPert,
    fun p q => perturbation_effRes (le_of_lt hkn) Q hIrr i j Δ hPert p q⟩

end Audit.A3629
