import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s7

noncomputable def adjOf {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  if i = j then ∑ t, M i t else - M i j
def embB {n k : ℕ} (h : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt h⟩
def embI {n k : ℕ} (h : k ≤ n) (i : Fin (n - k)) : Fin n :=
  ⟨k + i.val, by have hi := i.isLt; omega⟩
noncomputable def subBB {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => Q (embB h i) (embB h j)
noncomputable def subBI {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin (n - k)) ℝ :=
  fun i j => Q (embB h i) (embI h j)
noncomputable def subIB {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - k)) (Fin k) ℝ :=
  fun i j => Q (embI h i) (embB h j)
noncomputable def subII {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  fun i j => Q (embI h i) (embI h j)
noncomputable def schurOf {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  subBB h Q - subBI h Q * (subII h Q)⁻¹ * subIB h Q
noncomputable def lOf {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Q - Matrix.diagonal (fun i => ∑ j, Q i j)
noncomputable def isIrred {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, Relation.ReflTransGen (fun a b : Fin m => a ≠ b ∧ 0 < adjOf M a b) i j
noncomputable def isLoopy {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  M.transpose = M ∧ (∀ i j : Fin m, i ≠ j → M i j ≤ 0) ∧ (∀ i : Fin m, 0 ≤ ∑ j, M i j) ∧ isIrred M
noncomputable def reachWithin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (allowed : Fin m → Prop) (i j : Fin m) : Prop :=
  Relation.ReflTransGen (fun a b : Fin m => a ≠ b ∧ 0 < adjOf M a b ∧ allowed a ∧ allowed b) i j
def claim_1 : Prop :=
  ∀ (n k : ℕ) (hkn : k ≤ n), 2 ≤ k → k < n →
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ), isLoopy Q →
      let Qred : Matrix (Fin k) (Fin k) ℝ := schurOf hkn Q
      let L : Matrix (Fin n) (Fin n) ℝ := lOf Q
      let Δ : Fin n → ℝ := fun i => ∑ j, Q i j
      let Qac : Matrix (Fin k) (Fin (n - k)) ℝ := - subBI hkn Q * (subII hkn Q)⁻¹
      let Lac : Matrix (Fin k) (Fin (n - k)) ℝ := - subBI hkn L * (subII hkn L)⁻¹
      let S : Matrix (Fin k) (Fin k) ℝ :=
        Lac * (1 + Matrix.diagonal (fun i : Fin (n - k) => Δ (embI hkn i)) * (subII hkn L)⁻¹)⁻¹ * Matrix.diagonal (fun i : Fin (n - k) => Δ (embI hkn i)) * Lac.transpose
      (isIrred Q → isIrred Qred) ∧
      (∀ i j : Fin k, Qred i j ≤ subBB hkn Q i j ∧ adjOf Q (embB hkn i) (embB hkn j) ≤ adjOf Qred i j) ∧
      ((∀ i : Fin n, Δ i = adjOf Q i i ∧ 0 ≤ Δ i) ∧
        Q = L + Matrix.diagonal Δ ∧
        Qred = schurOf hkn L + Matrix.diagonal (fun i : Fin k => Δ (embB hkn i)) + S ∧
        S.transpose = S ∧ (∀ i j : Fin k, 0 ≤ S i j) ∧
        (∀ i : Fin k, adjOf Qred i i = Δ (embB hkn i) + ∑ j : Fin (n - k), Qac i j * Δ (embI hkn j))) ∧
      (((∀ a b : Fin n, k ≤ a.val → k ≤ b.val →
          reachWithin Q (fun x : Fin n => k ≤ x.val) a b) ∧
        (∀ i : Fin k, ∃ j : Fin (n - k), 0 < adjOf Q (embB hkn i) (embI hkn j)) ∧
        (∃ j : Fin (n - k), 0 < Δ (embI hkn j))) →
        (∀ i j : Fin k, 0 < S i j) ∧ (∀ i j, 0 < Qac i j))

end Audit.A3629s7
