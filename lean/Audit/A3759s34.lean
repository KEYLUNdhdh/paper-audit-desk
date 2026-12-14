import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s34

def claim_1 : Prop :=
  ∀ (q : ℕ) [Fact (Nat.Prime q)] (k n r : ℕ)
    (hk : k ≠ 0) (hn : n ≠ 0) (hr : r ≠ 0),
  ∀ (C : Finset (Fin k → ZMod q)) (I : Finset (Fin k → ZMod q)),
    I ⊆ C →
    I.card = k →
    C.card = n →
    Submodule.span (ZMod q) (I : Set (Fin k → ZMod q)) = ⊤ →
    (∀ c ∈ I, ∃ R : Finset (Fin k → ZMod q), R ⊆ C \ {c} ∧ R.card ≤ r ∧
      c ∈ Submodule.span (ZMod q) (R : Set (Fin k → ZMod q))) →
    ∃ (f : (Fin k → ZMod q) ≃ₗ[ZMod q] (Fin k → ZMod q)),
      ∀ i : Fin k, f (Pi.single i 1) ∈ I

end Audit.A3759s34
