import Mathlib

set_option autoImplicit false

namespace Audit.A2823s25

def qBinom (q s t : ℕ) : ℚ :=
  if s < t then 0 else ∏ i ∈ Finset.range t, (((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1))

noncomputable def hTrace {𝕜 : Type} [Field 𝕜] {k m : ℕ} (M : Matrix (Fin k) (Fin m) 𝕜) (h : ℕ) : 𝕜 :=
  ∑ i ∈ Finset.range h, if hi : i < k ∧ i < m then M ⟨i, hi.1⟩ ⟨i, hi.2⟩ else 0

noncomputable def nq (𝕜 : Type) [Field 𝕜] (k m r h : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin k) (Fin m) 𝕜 // M.rank = r ∧ hTrace M h = 0}

def claim_1 : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] (k m h r : ℕ),
    1 ≤ k → k ≤ m → 1 ≤ h → h ≤ k → r ≤ k →
    (r = 0 → (nq 𝕜 k m r h : ℚ) = 1) ∧
    ((1 ≤ r ∧ r ≤ k - h) →
      (nq 𝕜 k m r h : ℚ) =
        ((Fintype.card 𝕜 : ℚ) ^ (m * r - 1)) *
          (qBinom (Fintype.card 𝕜) k r +
            (((Fintype.card 𝕜 : ℚ) - 1) * qBinom (Fintype.card 𝕜) (k - h) r)) -
          ∑ j ∈ Finset.range r,
            (nq 𝕜 k m j h : ℚ) * qBinom (Fintype.card 𝕜) (k - j) (r - j)) ∧
    ((k - h + 1 ≤ r ∧ r ≤ k) →
      (nq 𝕜 k m r h : ℚ) =
        ((Fintype.card 𝕜 : ℚ) ^ (m * r - 1)) * qBinom (Fintype.card 𝕜) k r -
          ∑ j ∈ Finset.range r,
            (nq 𝕜 k m j h : ℚ) * qBinom (Fintype.card 𝕜) (k - j) (r - j))

end Audit.A2823s25
