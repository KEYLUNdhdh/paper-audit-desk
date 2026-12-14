import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s16

def HadamardMat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = 1 ∧ H.transpose * H = 1

def ConstantDiagonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ d : ℤ, ∀ i, H i i = d

def FiberMatching {n : ℕ} (G : SimpleGraph (Fin n × Fin 2)) : Prop :=
  (∀ i k, ¬ G.Adj (i, k) (i, 1 - k)) ∧ ∀ i j k, i ≠ j → ∃! l, G.Adj (i, k) (j, l)

def IsDRCover {n : ℕ} (c : ℕ) (G : SimpleGraph (Fin n × Fin 2)) : Prop :=
  FiberMatching G ∧ ∀ i j k, i ≠ j → ¬ G.Adj (i, k) (j, 1 - k) →
    ∃ z, G.Adj (i, k) z ∧ G.Adj (j, 1 - k) z

open Classical in
def claim_1 : Prop :=
  (∀ (n c : ℕ) (G : SimpleGraph (Fin n × Fin 2)), IsDRCover c G →
    ((n : ℤ) - 2 * (c : ℤ) - 2 = -2) →
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      B = Matrix.of (fun i j => if i = j then (0 : ℤ)
        else if G.Adj (i, 0) (j, 0) then 1 else -1) ∧
      HadamardMat (B + 1) ∧ (B + 1).transpose = B + 1 ∧ ConstantDiagonal (B + 1)) ∧
  (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ), H.transpose = H → HadamardMat H →
    ConstantDiagonal H →
    ∃ c : ℕ, 2 * c = n ∧ ∃ G : SimpleGraph (Fin n × Fin 2), IsDRCover c G)

end Audit.A3528s16
