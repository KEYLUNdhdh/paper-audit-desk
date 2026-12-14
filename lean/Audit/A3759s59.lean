import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s59

def dot1 {k : ℕ} (u v : Fin k → ℚ) : ℚ :=
  ∑ a, u a * v a

def LocLe1 {m k : ℕ} (C : Fin m → (Fin k → ℚ)) (i : Fin m) (b : ℕ) : Prop :=
  ∃ R : Finset (Fin m), ∃ lam : Fin m → ℚ, R.card ≤ b ∧ i ∉ R ∧
    ∀ a, C i a = ∑ j ∈ R, lam j * C j a

def claim_1 : Prop :=
  ∀ (k r t : ℕ), 0 < r → r ≤ k → t ≤ k → r * t = k →
    ∀ (hidx : k + t < k + t + 2),
    ∀ (Cext : Fin (k + t + 2) → (Fin k → ℚ)) (p1 p2 : Fin k → ℚ)
      (e : ℕ → (Fin k → ℚ)) (y : Fin t → (Fin k → ℚ)) (α : ℕ → ℚ),
      (∀ a, p1 a = (∑ j ∈ Finset.range (r - 1), α j * e j a) + α r * p2 a) →
      (∀ (j : ℕ) (hj : j < k) (v : Fin k → ℚ), dot1 (e j) v = v ⟨j, hj⟩) →
      (∀ i : Fin (k + t + 2), (i : ℕ) < k + t → LocLe1 Cext i r) →
      (∀ x, dot1 (Cext ⟨k + t, hidx⟩) x = dot1 p1 x) →
      (∀ x, dot1 (Cext ⟨k + t + 1, by omega⟩) x = dot1 p2 x) →
      dot1 p1 (∑ i, y i) =
        (∑ j ∈ Finset.range (r - 1), α j * dot1 (e j) (∑ i, y i)) +
          α r * dot1 p2 (∑ i, y i) ∧
      dot1 p1 (∑ i, y i) =
        (∑ j ∈ Finset.range (r - 1), ∑ i : Fin t, α j * dot1 (e j) (y i)) +
          α r * dot1 p2 (∑ i, y i) ∧
      (∀ (j : ℕ) (hj : j < k) (i : Fin t),
        α j * dot1 (e j) (y i) = α j * y i ⟨j, hj⟩) ∧
      LocLe1 Cext ⟨k + t, hidx⟩ ((r - 1) * t + 1) ∧
      LocLe1 Cext ⟨k + t + 1, by omega⟩ (k - t + 1)

end Audit.A3759s59
