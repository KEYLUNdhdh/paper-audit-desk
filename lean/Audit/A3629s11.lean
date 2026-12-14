import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s11

def IsSymm {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop := Q.transpose = Q
def IrredMat {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, Relation.ReflTransGen (fun a b : Fin m => a ≠ b ∧ Q a b ≠ 0) i j
def LoopyLap {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IrredMat Q ∧ IsSymm Q ∧ (∀ i j : Fin m, i ≠ j → Q i j ≤ 0) ∧
    (∀ i : Fin m, 0 ≤ ∑ j : Fin m, Q i j)
def LoopLessLap {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  LoopyLap Q ∧ ∀ i : Fin m, ∑ j : Fin m, Q i j = 0
def IsPinv {m : ℕ} (Q P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Q * P * Q = Q ∧ P * Q * P = P ∧ (Q * P).transpose = Q * P ∧ (P * Q).transpose = P * Q
noncomputable def resMat {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => P i i + P j j - P i j - P j i
noncomputable def embB {k n : ℕ} (hkn : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩
noncomputable def adjMat {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then ∑ t : Fin m, Q i t else - Q i j
noncomputable def augLap {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks Q (fun i _ => - adjMat Q i i) (fun _ j => - adjMat Q j j)
    (fun _ _ => ∑ i : Fin m, adjMat Q i i)
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ), IsSymm Q → IrredMat Q → LoopyLap Q →
    (∀ (P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      LoopLessLap Q → IsPinv Q P → R = resMat P →
      ∀ i j : Fin n, P i j = - (1 : ℝ) / 2 *
        (R i j - (1 : ℝ) / (n : ℝ) * ∑ t : Fin n, (R i t + R j t) +
          (1 : ℝ) / ((n : ℝ) ^ 2) * ∑ s : Fin n, ∑ t : Fin n, R s t)) ∧
    (∀ (Qh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (Ph : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      IsSymm Qh → IrredMat Qh → LoopLessLap Qh → IsPinv Qh Ph → R = resMat Ph →
      (∀ i j : Fin (n + 1), Ph i j = - (1 : ℝ) / 2 *
        (R i j - (1 : ℝ) / ((n : ℝ) + 1) * ∑ t : Fin (n + 1), (R i t + R j t) +
          (1 : ℝ) / (((n : ℝ) + 1) ^ 2) * ∑ s : Fin (n + 1), ∑ t : Fin (n + 1), R s t)) ∧
      ∀ i j : Fin n, Q⁻¹ i j =
        (1 : ℝ) / 2 * (R (Fin.castSucc i) (Fin.last n) + R (Fin.castSucc j) (Fin.last n) -
          R (Fin.castSucc i) (Fin.castSucc j))) ∧
    (∀ (Qred : Matrix (Fin k) (Fin k) ℝ) (PR : Matrix (Fin k) (Fin k) ℝ)
      (RR : Matrix (Fin k) (Fin k) ℝ),
      IsSymm Qred → IrredMat Qred → IsPinv Qred PR → RR = resMat PR →
      ∀ i j : Fin k, PR i j = - (1 : ℝ) / 2 *
        (RR i j - (1 : ℝ) / (k : ℝ) * ∑ t : Fin k, (RR i t + RR j t) +
          (1 : ℝ) / ((k : ℝ) ^ 2) * ∑ s : Fin k, ∑ t : Fin k, RR s t))

end Audit.A3629s11
