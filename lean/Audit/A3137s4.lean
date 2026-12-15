import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s4

def claim_1 : Prop :=
  ∀ (m n k r : ℕ) (F : Type) [Field F] [DecidableEq F] [Fintype F],
    0 < m → k + 1 + r ≤ n →
    ∀ (t0 : {T : Finset (Fin n) // T.card = r}),
      (∀ i : Fin n, i ∈ t0.1 ↔ i.val < r) →
      ∀ (MaxMin : Matrix (Fin m × {J : Finset (Fin (n - k - 1)) // J.card = r}) {T : Finset (Fin n) // T.card = r} F),
        Matrix.rank MaxMin = Nat.choose n r - 1 →
        ∃! v : {T : Finset (Fin n) // T.card = r} → F,
          Matrix.mulVec MaxMin v = 0 ∧ v t0 = 1 ∧
          ∃ C : Fin n → Fin n → F,
            ∀ (i j : Fin n), i.val < r → r ≤ j.val →
              ∀ (Tij : {T : Finset (Fin n) // T.card = r}),
                (∀ x : Fin n, x ∈ Tij.1 ↔ (x ∈ t0.1 ∧ x ≠ i) ∨ x = j) →
                C i j = (-1 : F) ^ (r + i.val) * v Tij

end Audit.A3137s4
