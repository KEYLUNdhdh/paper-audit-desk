import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s47

def suppSet4 {n : ℕ} {F : Type} [Field F] (x : Fin n → F) : Set (Fin n) := {i | x i ≠ 0}
def isCore {k n : ℕ} {F : Type} [Field F] (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v : Fin n → F, v ∈ L → ¬ (suppSet4 v ⊆ ↑S)
def rowsInPerp {k n : ℕ} {F : Type} [Field F] (L : Submodule F (Fin n → F)) (M : Fin k → Fin n → F) : Prop :=
  ∀ row : Fin k, ∀ v : Fin n → F, v ∈ L → (∑ i, v i * M row i) = 0
def restrictCols {k n : ℕ} {F : Type} [Field F] (S : Finset (Fin n)) (M : Fin k → Fin n → F) : Fin k → S → F :=
  fun row i => M row i.1
def claim_1 : Prop :=
  ∀ (k n : ℕ) (F : Type) [Field F] [Fintype F] (L : Submodule F (Fin n → F)) (S : Finset (Fin n)),
    0 < k → Fintype.card F > k * n ^ k → isCore (k := k) L S →
    ∀ y1 y2 : Fin k → S → F,
      Set.ncard {M : Fin k → Fin n → F | rowsInPerp L M ∧ restrictCols S M = y1} =
      Set.ncard {M : Fin k → Fin n → F | rowsInPerp L M ∧ restrictCols S M = y2}

end Audit.A3759s47
