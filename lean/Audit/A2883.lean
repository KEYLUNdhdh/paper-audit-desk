import Mathlib.RingTheory.Binomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Audit.A2883

open Finset Matrix Module

/-- Extended binomial coefficient. Ring.choose uses the falling factorial
    for an integer top index and a natural lower index. -/
def intBin (n k : ℤ) : ℤ := if k < 0 then 0 else Ring.choose n k.toNat

def claim_1 : Prop := ∀ n k : ℤ, 0 ≤ n → intBin n k = intBin n (n - k)

def claim_2 : Prop := ∀ n k : ℤ,
  intBin n k = intBin (n - 1) k + intBin (n - 1) (k - 1)

theorem intBin_neg {n k : ℤ} (hk : k < 0) : intBin n k = 0 := ite_eq_left hk

theorem intBin_posIndex {n k : ℤ} (hk : 0 ≤ k) : intBin n k = Ring.choose n k.toNat :=
  ite_eq_right (not_lt.mpr hk)

theorem intBin_nat {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    intBin n k = ↑(n.toNat.choose k.toNat) := by
  rw [intBin_posIndex hk, ← Ring.choose_natCast, Int.toNat_of_nonneg hn]

theorem intBin_large {n k : ℤ} (hn : 0 ≤ n) (hg : n < k) : intBin n k = 0 := by
  rw [intBin_nat hn (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem intBin_ne {n k : ℤ} (hk : 0 ≤ k) (hle : k ≤ n) : intBin n k ≠ 0 := by
  rw [intBin_nat (by omega) hk]
  exact_mod_cast (Nat.choose_pos (show k.toNat ≤ n.toNat by omega)).ne'

theorem intBin_zero (n : ℤ) : intBin n 0 = 1 := by
  rw [intBin_posIndex (by decide), Int.toNat_zero, Ring.choose_zero_right]

def alt (k : ℤ) : ℤ := (Int.negOnePow k : ℤ)

theorem alt_next (k : ℤ) : alt (k + 1) = - alt k := by
  simp [alt, Int.negOnePow_add]

theorem alt_sq (k : ℤ) : alt k * alt k = 1 := by
  unfold alt
  rw [← Units.val_mul, Int.units_mul_self]
  rfl

theorem alt_nz (k : ℤ) : alt k ≠ 0 := (Int.negOnePow k).ne_zero

theorem intBin_negOne {k : ℤ} (hk : 0 ≤ k) : intBin (-1) k = alt k := by
  rw [intBin_posIndex hk, Ring.choose_neg', Ring.multichoose_one, Int.toNat_of_nonneg hk]
  change alt k * 1 = _
  rw [mul_one]

theorem prove_claim_1 : claim_1 := by
  intro n k hn
  by_cases hk : k < 0
  · rw [intBin_neg hk, intBin_large hn (by omega)]
  by_cases hg : n < k
  · rw [intBin_large hn hg, intBin_neg (by omega)]
  rw [intBin_nat hn (by omega), intBin_nat hn (by omega),
    show (n - k).toNat = n.toNat - k.toNat by omega, Nat.choose_symm (by omega)]

theorem prove_claim_2 : claim_2 := by
  intro n k
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [intBin_neg hk, intBin_neg hk, intBin_neg (by omega), add_zero]
  · rw [intBin_zero, intBin_zero, intBin_neg (by decide), add_zero]
  rw [intBin_posIndex (by omega), intBin_posIndex (by omega), intBin_posIndex (by omega)]
  have h := Ring.choose_succ_succ (n - 1) (k - 1).toNat
  rw [sub_add_cancel, show (k - 1).toNat + 1 = k.toNat by omega, add_comm] at h
  exact h

/-- d is the column number minus the row number. -/
def toe (k d : ℤ) : ℤ :=
  if 0 < k then intBin (k - 1) (d - 1)
  else if 0 < d then alt d * intBin (-k - 1 + d) (-k - 1)
  else alt (-d - k) * intBin (-d - 1) (-k)

def blockF (k : ℤ) (i j : ℕ) : ℤ := toe k ((j : ℤ) - i)

def claim_3 : Prop := ∀ (k : ℤ) (i j : ℕ),
  blockF k i j = blockF (k - 1) i j + blockF (k - 1) (i + 1) j

theorem toe_zero (d : ℤ) : toe 0 d = intBin (-1) (-d) := by
  unfold toe
  rw [ite_eq_right (by decide)]
  split
  · rw [intBin_neg (by decide), intBin_neg (by omega), mul_zero]
  · rw [neg_zero, intBin_zero, sub_zero, mul_one, intBin_negOne (by omega)]

theorem toe_diag (k : ℤ) (hk : k ≤ 0) : toe k 0 = 1 := by
  unfold toe
  rw [ite_eq_right (not_lt.mpr hk), ite_eq_right (by decide), neg_zero, zero_sub,
      zero_sub, intBin_negOne (by omega), alt_sq]

theorem toe_above (k d : ℤ) (hk : k < 0) (hd : 0 ≤ d) :
    toe k d = alt d * intBin (-k - 1 + d) (-k - 1) := by
  rcases hd.eq_or_lt with h|h
  · subst d
    rw [toe_diag k hk.le, add_zero, prove_claim_1 _ _ (by omega), sub_self, intBin_zero]
    simp [alt]
  · unfold toe
    rw [ite_eq_right (by omega), ite_eq_left h]

theorem toe_step (k d : ℤ) : toe k d = toe (k - 1) d + toe (k - 1) (d - 1) := by
  by_cases h : 1 < k
  · simp only [toe, ite_eq_left (show 0 < k by omega), ite_eq_left (show 0 < k - 1 by omega)]
    exact prove_claim_2 _ _
  by_cases h1 : k = 1
  · subst k
    rw [sub_self, toe_zero, toe_zero]
    unfold toe
    rw [ite_eq_left (by decide), sub_self, prove_claim_1 _ _ (by decide), zero_sub,
      prove_claim_2, zero_sub, show -(d - 1) - 1 = -d by ring, add_comm]
  by_cases hd : 0 < d
  · rw [toe_above (k - 1) d (by omega) (by omega),
        toe_above (k - 1) (d - 1) (by omega) (by omega)]
    unfold toe
    rw [ite_eq_right (by omega), ite_eq_left hd, show -(k - 1) - 1 = -k by ring,
        show -k + (d - 1) = -k - 1 + d by ring, prove_claim_2 (-k + d) (-k),
        show -k + d - 1 = -k - 1 + d by ring,
        show alt d = -alt (d - 1) by simpa only [sub_add_cancel] using alt_next (d - 1)]
    ring
  · simp only [toe, ite_eq_right (show ¬ 0 < k by omega), ite_eq_right (show ¬ 0 < k - 1 by omega),
      ite_eq_right hd, ite_eq_right (show ¬ 0 < d - 1 by omega)]
    rw [show -d - (k - 1) = -d - k + 1 by ring, show -(d - 1) - (k - 1) = -d - k + 1 + 1 by ring,
      show -(d - 1) - 1 = -d by ring, show -(k - 1) = -k + 1 by ring,
      alt_next (-d - k + 1), alt_next, prove_claim_2 (-d) (-k + 1), add_sub_cancel_right]
    ring

theorem prove_claim_3 : claim_3 := by
  intro k i j
  unfold blockF
  rw [Nat.cast_add, Nat.cast_one, ← sub_sub]
  exact toe_step k _

/-- Block b has length r-b. Within a block all offsets start at zero. -/
abbrev BlockIndex (r : ℕ) := (b : Fin r) × Fin (r - b.val)

def integerA (r : ℕ) : Matrix (BlockIndex r) (BlockIndex r) ℤ :=
  Matrix.of fun x y => blockF ((x.1.val : ℤ) - y.1.val) x.2.val y.2.val

def fieldA (K : Type*) [Field K] (r : ℕ) : Matrix (BlockIndex r) (BlockIndex r) K :=
  (integerA r).map (Int.cast : ℤ → K)

def claim_4 : Prop := ∀ r : ℕ, 1 ≤ r →
  (integerA r).hadamard (integerA r)ᵀ = 1

def claim_5 : Prop := ∀ r : ℕ, 1 ≤ r → ∀ x y : BlockIndex r, x ≠ y →
  (integerA r x y = 0 ↔ integerA r y x ≠ 0)

def claim_6 : Prop := ∀ (K : Type*) [Field K] [CharZero K] (r : ℕ), 1 ≤ r →
  (fieldA K r).rank = r

def claim_7 : Prop := ∀ r : ℕ, 1 ≤ r → Fintype.card (BlockIndex r) = (r + 1).choose 2

theorem opposite_pos (k d : ℤ) (hk : 0 < k) :
    toe k d = 0 ↔ toe (-k) (-d) ≠ 0 := by
  by_cases hd : d ≤ 0
  · rw [toe_above (-k) (-d) (by omega) (by omega)]
    unfold toe
    rw [ite_eq_left hk, intBin_neg (by omega)]
    exact iff_of_true rfl (mul_ne_zero (alt_nz _) (intBin_ne (by omega) (by omega)))
  unfold toe
  rw [ite_eq_left hk, ite_eq_right (by omega : ¬ 0 < -k),
    ite_eq_right (by omega : ¬ 0 < -d), neg_neg, neg_neg]
  by_cases h : d ≤ k
  · rw [intBin_large (by omega : 0 ≤ d - 1) (by omega : d - 1 < k), mul_zero]
    simp [intBin_ne (by omega : 0 ≤ d - 1) (by omega : d - 1 ≤ k - 1)]
  · rw [intBin_large (by omega : 0 ≤ k - 1) (by omega : k - 1 < d - 1)]
    exact iff_of_true rfl (mul_ne_zero (alt_nz _) (intBin_ne (by omega) (by omega)))

theorem opposite (k d : ℤ) (hne : k ≠ 0 ∨ d ≠ 0) :
    toe k d = 0 ↔ toe (-k) (-d) ≠ 0 := by
  rcases lt_trichotomy 0 k with hk|hk|hk
  · exact opposite_pos k d hk
  · subst k
    rw [neg_zero, toe_zero, toe_zero, neg_neg]
    by_cases hd : 0 < d
    · rw [intBin_neg (by omega), intBin_negOne (by omega)]
      exact iff_of_true rfl (alt_nz _)
    · rw [intBin_negOne (by omega), intBin_neg (by omega)]
      simp [alt_nz]
  · have h := opposite_pos (-k) (-d) (by omega)
    rw [neg_neg, neg_neg] at h
    exact (not_iff_comm.mp h.symm).symm

theorem prove_claim_5 : claim_5 := by
  intro r _ x y hne
  have h : (x.1.val : ℤ) - y.1.val ≠ 0 ∨ (y.2.val : ℤ) - x.2.val ≠ 0 := by
    by_contra! he
    apply hne
    rcases x with ⟨a,i⟩
    rcases y with ⟨b,j⟩
    simp only at he
    have hab : a = b := Fin.ext (by omega)
    subst b
    rw [show i = j from Fin.ext (by omega)]
  simp only [integerA, of_apply, blockF]
  rw [opposite _ _ h, neg_sub, neg_sub]

theorem diagonal_one (r : ℕ) (x : BlockIndex r) : integerA r x x = 1 := by
  simp only [integerA, of_apply, blockF, sub_self, toe_diag 0 (by decide)]

theorem prove_claim_4 : claim_4 := by
  intro r hr
  ext x y
  rw [hadamard_apply, transpose_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp [diagonal_one]
  · rw [ite_eq_right h]
    by_cases h' : integerA r y x = 0
    · rw [h', mul_zero]
    · rw [(prove_claim_5 r hr x y h).mpr h', zero_mul]

theorem block_size (r : ℕ) : (∑ i : Fin r, (r - i.val)) = (r + 1).choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem prove_claim_7 : claim_7 := by
  intro r _
  simp only [BlockIndex, Fintype.card_sigma, Fintype.card_fin, block_size]

def firstRow {r : ℕ} (hr : 1 ≤ r) (i : Fin r) : BlockIndex r :=
  ⟨⟨0,hr⟩,⟨i.val,by simp⟩⟩

theorem firstEntry (K : Type*) [Field K] {r : ℕ} (hr : 1 ≤ r) (i j : Fin r) :
    fieldA K r (firstRow hr i) (firstRow hr j) = (intBin (-1) ((i.val : ℤ) - j.val) : K) := by
  simp only [fieldA, Matrix.map_apply, integerA, of_apply, firstRow, blockF, sub_self,
    toe_zero, neg_sub]

theorem lower_rank (K : Type*) [Field K] {r : ℕ} (hr : 1 ≤ r) : r ≤ (fieldA K r).rank := by
  let B := (fieldA K r).submatrix (firstRow hr) (firstRow hr)
  have hB : B.IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    rw [show B i j = _ from firstEntry K hr i j, intBin_neg (by omega), Int.cast_zero]
  have hdet : B.det = 1 := by
    rw [det_of_isLowerTriangular B hB]
    apply prod_eq_one
    intro i _
    rw [show B i i = _ from firstEntry K hr i i, sub_self, intBin_zero, Int.cast_one]
  have h := Matrix.rank_of_det_ne_zero (show B.det ≠ 0 by rw [hdet]; exact one_ne_zero)
  rw [Fintype.card_fin] at h
  exact le_trans h.ge ((fieldA K r).rank_submatrix_le (firstRow hr) (firstRow hr))

theorem row_step (K : Type*) [Field K] {r b : ℕ} (hb : b + 1 < r)
    (i : Fin (r - (b + 1))) :
    (fieldA K r).row ⟨⟨b + 1,hb⟩,i⟩ =
    (fieldA K r).row ⟨⟨b,by omega⟩,⟨i.val,by simp; omega⟩⟩ +
    (fieldA K r).row ⟨⟨b,by omega⟩,⟨i.val + 1,by simp; omega⟩⟩ := by
  funext j
  simp only [Matrix.row_apply, Pi.add_apply, fieldA, Matrix.map_apply, integerA, of_apply,
    Nat.cast_add, Nat.cast_one]
  rw [prove_claim_3, show (b : ℤ) + 1 - j.1.val - 1 = b - (j.1.val : ℤ) by ring, Int.cast_add]

theorem upper_rank (K : Type*) [Field K] {r : ℕ} (hr : 1 ≤ r) : (fieldA K r).rank ≤ r := by
  let v := fun i : Fin r => (fieldA K r).row (firstRow hr i)
  let S := Submodule.span K (Set.range v)
  have incl (b : ℕ) (hb : b < r) (i : Fin (r - b)) :
      (fieldA K r).row ⟨⟨b,hb⟩,i⟩ ∈ S := by
    induction b with
    | zero =>
      apply Submodule.subset_span
      exact ⟨⟨i.val,by omega⟩,rfl⟩
    | succ b ih =>
      rw [row_step K hb i]
      exact S.add_mem (ih (by omega) _) (ih (by omega) _)
  have he : Submodule.span K (Set.range (fieldA K r).row) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨b,hb⟩,i⟩,rfl⟩
    exact incl b hb i
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono he).trans ((finrank_range_le_card (R := K) v).trans_eq
    (Fintype.card_fin r))

theorem prove_claim_6 : claim_6 := by
  intro K _ _ r hr
  exact le_antisymm (upper_rank K hr) (lower_rank K hr)

theorem span_products {K : Type*} [Field K] {I : Type*} [Fintype I]
    (S T : Submodule K (I → K)) :
    ∃ H : Submodule K (I → K), (∀ x ∈ S, ∀ y ∈ T, x * y ∈ H) ∧
      finrank K H ≤ finrank K S * finrank K T := by
  let a := S.subtype ∘ finBasis K S
  let b := T.subtype ∘ finBasis K T
  have ha : Submodule.span K (Set.range a) = S := by
    unfold a
    rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]
  have hb : Submodule.span K (Set.range b) = T := by
    unfold b
    rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]
  let v : Fin (finrank K S) × Fin (finrank K T) → I → K := fun p => a p.1 * b p.2
  let H := Submodule.span K (Set.range v)
  refine ⟨H, ?_, (finrank_range_le_card (R := K) v).trans_eq ?_⟩
  · intro x hx y hy
    rw [← ha] at hx
    rw [← hb] at hy
    refine Submodule.span_induction₂ (p := fun u w _ _ => u * w ∈ H)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f := v) (i,j))
    · intro z _
      rw [zero_mul]
      exact H.zero_mem
    · intro z _
      rw [mul_zero]
      exact H.zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact H.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [mul_add]
      exact H.add_mem hy hz
    · intro c u w _ _ h
      rw [smul_mul_assoc]
      exact H.smul_mem _ h
    · intro c u w _ _ h
      rw [mul_smul_comm]
      exact H.smul_mem _ h
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem hadamard_bound {K : Type*} [Field K] {I : Type*} [Fintype I]
    (A B : Matrix I I K) : (A.hadamard B).rank ≤ A.rank * B.rank := by
  obtain ⟨H,hm,hd⟩ := span_products (Submodule.span K (Set.range A.row))
    (Submodule.span K (Set.range B.row))
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row A,
    Matrix.rank_eq_finrank_span_row B]
  refine le_trans (Submodule.finrank_mono ?_) hd
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hm (A.row i) (Submodule.subset_span (Set.mem_range_self i))
    (B.row i) (Submodule.subset_span (Set.mem_range_self i))

def claim_8 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    A.hadamard Aᵀ = 1 → n ≤ A.rank ^ 2

theorem prove_claim_8 : claim_8 := by
  intro K _ n A he
  have h := hadamard_bound A Aᵀ
  rw [he, Matrix.rank_one, Fintype.card_fin, Matrix.rank_transpose, ← sq] at h
  exact h

def claim_9 : Prop :=
  (∀ (k : ℤ) (i j i' j' : ℕ), (i : ℤ) - j = (i' : ℤ) - j' →
    blockF k i j = blockF k i' j') ∧
  (∀ (k : ℤ), 0 < k → ∀ i j : ℕ, j ≤ i → blockF k i j = 0) ∧
  (∀ i j : ℕ, blockF 0 i j = intBin (-1) ((i : ℤ) - j)) ∧
  (∀ i j : ℕ, i < j → blockF 0 i j = 0) ∧ (∀ i : ℕ, blockF 0 i i = 1)

theorem prove_claim_9 : claim_9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k i j a b h
    unfold blockF
    rw [show (j : ℤ) - i = (b : ℤ) - a by omega]
  · intro k hk i j hij
    unfold blockF toe
    rw [ite_eq_left hk, intBin_neg (by omega)]
  · intro i j
    rw [blockF, toe_zero, neg_sub]
  · intro i j h
    rw [blockF, toe_zero, intBin_neg (by omega)]
  · intro i
    rw [blockF, sub_self, toe_diag _ (by decide)]

def innerIndex {r : ℕ} (x : BlockIndex r) : BlockIndex (r + 1) :=
  ⟨x.1.succ, ⟨x.2.val, by simpa only [Fin.val_succ, Nat.succ_sub_succ_eq_sub] using x.2.isLt⟩⟩

def claim_10 : Prop :=
  (∀ r : ℕ, ∀ hr : 1 ≤ r, ∀ i j : Fin r, integerA r (firstRow hr i) (firstRow hr j) =
    if j ≤ i then (-1 : ℤ) ^ (i.val - j.val) else 0) ∧
  (∀ r : ℕ, 1 ≤ r → (integerA (r + 1)).submatrix innerIndex innerIndex = integerA r)

theorem prove_claim_10 : claim_10 := by
  constructor
  · intro r hr i j
    simp only [integerA, of_apply, firstRow, blockF, sub_self, toe_zero, neg_sub]
    split
    · rw [intBin_negOne (by omega)]
      unfold alt
      rw [show (i.val : ℤ) - j.val = ((i.val - j.val : ℕ) : ℤ) by omega,
        Int.coe_negOnePow_natCast]
    · exact intBin_neg (by omega)
  · intro r _
    ext i j
    simp [integerA, innerIndex]

def claim_11 : Prop :=
  ∀ (K : Type*) [Field K] [CharZero K] (r : ℕ), 1 ≤ r →
    ∃ A : Matrix (Fin ((r + 1).choose 2)) (Fin ((r + 1).choose 2)) K,
      A.hadamard Aᵀ = 1 ∧ A.rank = r ∧
      ∀ i j, ∃ z : ℤ, A i j = (z : K) ∧ ∃ n k : ℕ, z.natAbs = n.choose k

theorem magnitude (k d : ℤ) : ∃ m n : ℕ, (toe k d).natAbs = m.choose n := by
  have mag (a b : ℤ) (ha : 0 ≤ a) : ∃ m n : ℕ, (intBin a b).natAbs = m.choose n := by
    by_cases h : b < 0
    · exact ⟨0,1, by rw [intBin_neg h]; decide⟩
    exact ⟨a.toNat,b.toNat, by rw [intBin_nat ha (by omega), Int.natAbs_natCast]⟩
  have one (s : ℤ) : (alt s).natAbs = 1 := by
    rcases Int.units_eq_one_or (Int.negOnePow s) with h|h <;> unfold alt <;> rw [h] <;> decide
  by_cases hk : 0 < k
  · rw [toe, ite_eq_left hk]
    exact mag _ _ (by omega)
  by_cases hd : 0 < d
  · rw [toe, ite_eq_right hk, ite_eq_left hd, Int.natAbs_mul, one, one_mul]
    exact mag _ _ (by omega)
  by_cases he : d = 0
  · rw [he, toe_diag _ (by omega)]
    exact ⟨0,0,by decide⟩
  rw [toe, ite_eq_right hk, ite_eq_right hd, Int.natAbs_mul, one, one_mul]
  exact mag _ _ (by omega)

theorem prove_claim_11 : claim_11 := by
  intro K _ _ r hr
  let e := (Fintype.equivFinOfCardEq (prove_claim_7 r hr)).symm
  refine ⟨(fieldA K r).submatrix e e, ?_, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun M : Matrix (BlockIndex r) (BlockIndex r) ℤ => M (e i) (e j))
      (prove_claim_4 r hr)
    simp only [Matrix.hadamard_apply, transpose_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
    simp only [Matrix.hadamard_apply, transpose_apply, submatrix_apply, fieldA, Matrix.map_apply,
      Matrix.one_apply, ← Int.cast_mul, h, apply_ite (Int.cast : ℤ → K), Int.cast_one, Int.cast_zero]
  · rw [Matrix.rank_submatrix, prove_claim_6 K r hr]
  · intro i j
    exact ⟨integerA r (e i) (e j), rfl, magnitude _ _⟩

def enum1 : Fin 1 → BlockIndex 1 := ![⟨0,⟨0,by decide⟩⟩]

def enum2 : Fin 3 → BlockIndex 2 := ![⟨0,⟨0,by decide⟩⟩, ⟨0,⟨1,by decide⟩⟩, ⟨1,⟨0,by decide⟩⟩]

def enum3 : Fin 6 → BlockIndex 3 := ![⟨0,⟨0,by decide⟩⟩, ⟨0,⟨1,by decide⟩⟩, ⟨0,⟨2,by decide⟩⟩, ⟨1,⟨0,by decide⟩⟩, ⟨1,⟨1,by decide⟩⟩, ⟨2,⟨0,by decide⟩⟩]

def claim_12 : Prop :=
  (integerA 1).submatrix enum1 enum1 = !![1] ∧
  (integerA 2).submatrix enum2 enum2 = !![1,0,1; -1,1,0; 0,1,1] ∧
  (integerA 3).submatrix enum3 enum3 =
    !![1,0,0,1,-1,1; -1,1,0,0,1,0; 1,-1,1,-1,0,0; 0,1,0,1,0,1;
       0,0,1,-1,1,0; 0,1,1,0,1,1]

theorem prove_claim_12 : claim_12 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

def claim_13 : Prop :=
  ∀ (K : Type*) [Field K] (I : Type*) (J : Type*) (M : Matrix I J K) (n : ℕ)
    (f : Fin n → I) (g : Fin n → J), (∀ i, M (f i) (g i) ≠ 0) →
    (∀ i j, i ≠ j → M (f i) (g j) * M (f j) (g i) = 0) →
    ∃ A : Matrix (Fin n) (Fin n) K, A = M.submatrix f g ∧
      Function.Injective f ∧ Function.Injective g ∧
      (∀ i, (A.hadamard Aᵀ) i i ≠ 0) ∧ (∀ i j, i ≠ j → (A.hadamard Aᵀ) i j = 0)

theorem prove_claim_13 : claim_13 := by
  intro K _ I J M n f g hne hcross
  refine ⟨M.submatrix f g, rfl, ?_, ?_, fun i => mul_ne_zero (hne i) (hne i), hcross⟩
  · intro i j h
    by_contra h'
    have hi := hcross i j h'
    rw [h] at hi
    exact mul_ne_zero (hne j) (by rw [← h]; exact hne i) hi
  · intro i j h
    by_contra h'
    have hi := hcross i j h'
    rw [h] at hi
    exact mul_ne_zero (by rw [← h]; exact hne i) (hne j) hi

def claim_14 : Prop :=
  (∀ k : ℤ, 0 < k → ∀ i : ℕ,
    blockF k 0 i = intBin (k - 1) (i - (1 : ℤ)) ∧ blockF k i 0 = 0) ∧
  (∀ k : ℤ, k < 0 → ∀ i : ℕ,
    (blockF k i 0).natAbs = (intBin ((i : ℤ) - 1) (-k)).natAbs ∧
    (blockF k 0 i).natAbs = (intBin (-k - 1 + i) (-k - 1)).natAbs)

theorem prove_claim_14 : claim_14 := by
  have one (s : ℤ) : (alt s).natAbs = 1 := by
    rcases Int.units_eq_one_or (Int.negOnePow s) with h|h <;> unfold alt <;> rw [h] <;> decide
  constructor
  · intro k hk i
    refine ⟨?_, prove_claim_9.2.1 k hk i 0 (Nat.zero_le i)⟩
    rw [blockF, Nat.cast_zero, sub_zero, toe, ite_eq_left hk]
  · intro k hk i
    constructor
    · rw [blockF, Nat.cast_zero, zero_sub, toe, ite_eq_right (by omega),
        ite_eq_right (by omega), neg_neg, Int.natAbs_mul, one, one_mul]
    · rw [blockF, Nat.cast_zero, sub_zero, toe_above _ _ hk (by omega), Int.natAbs_mul, one, one_mul]

/-- Stating a bound on the minimum support rank by an actual witness
    avoids any convention for the minimum of an empty set. -/
def claim_15 : Prop :=
  ∀ (K : Type*) [Field K] (n d : ℕ),
    (∃ m t : ℕ, ∃ M : Matrix (Fin m) (Fin t) Bool,
      (∃ f : Fin n → Fin m, ∃ g : Fin n → Fin t,
        (∀ i, M (f i) (g i) = true) ∧
        (∀ i j, i ≠ j → M (f i) (g j) = false ∨ M (f j) (g i) = false)) ∧
      ∃ B : Matrix (Fin m) (Fin t) K, B.rank ≤ d ∧
        ∀ i j, M i j = true ↔ B i j ≠ 0) ↔
    (∃ A : Matrix (Fin n) (Fin n) K, A.hadamard Aᵀ = 1 ∧ A.rank ≤ d)

theorem prove_claim_15 : claim_15 := by
  classical
  intro K _ n d
  constructor
  · rintro ⟨m,t,M,⟨f,g,hdiag,hcross⟩,B,hr,hs⟩
    let C := B.submatrix f g
    let D := Matrix.diagonal fun i => (C i i)⁻¹
    have hn (i) : C i i ≠ 0 := (hs _ _).mp (hdiag i)
    have hz (i j) (h : M (f i) (g j) = false) : C i j = 0 := by
      by_contra h'
      exact Bool.false_ne_true (h.symm.trans ((hs _ _).mpr h'))
    refine ⟨D * C, ?_, le_trans (Matrix.rank_mul_le_right _ _) ((B.rank_submatrix_le f g).trans hr)⟩
    ext i j
    simp only [hadamard_apply, transpose_apply, D, diagonal_mul, Matrix.one_apply]
    by_cases he : i = j
    · subst j
      rw [inv_mul_cancel₀ (hn i), mul_one, ite_eq_left rfl]
    · rw [ite_eq_right he]
      rcases hcross i j he with h|h
      · rw [hz _ _ h, mul_zero, zero_mul]
      · rw [hz _ _ h, mul_zero, mul_zero]
  · rintro ⟨A,ha,hr⟩
    let M := Matrix.of fun i j => decide (A i j ≠ 0)
    refine ⟨n,n,M,⟨id,id,?_,?_⟩,A,hr,?_⟩
    · intro i
      have h := congrArg (fun B : Matrix (Fin n) (Fin n) K => B i i) ha
      simp only [hadamard_apply, transpose_apply, Matrix.one_apply_eq] at h
      simp only [M, of_apply, id_eq, decide_eq_true_eq]
      exact left_ne_zero_of_mul_eq_one h
    · intro i j hij
      have h := congrArg (fun B : Matrix (Fin n) (Fin n) K => B i j) ha
      simp only [hadamard_apply, transpose_apply, Matrix.one_apply_ne hij] at h
      simpa [M] using mul_eq_zero.mp h
    · intro i j
      simp [M]

end Audit.A2883
