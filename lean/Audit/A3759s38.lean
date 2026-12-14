import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s38

def claim_1 : Prop :=
  ∀ (r d k : ℕ), 0 < r → 0 < d → 0 < k →
    ∃ (q : ℕ), Nat.Prime q ∧
      ∃ (n : ℕ), n = k + (k + r - 1) / r + d - 2 ∧
        ∃ (C : Fin n → (Fin k → ZMod q)),
          Module.rank (ZMod q) (Submodule.span (ZMod q) (Set.range C)) = k ∧
          (∀ (S : Set (Fin k → ZMod q)), S ⊆ Set.range C →
            Module.rank (ZMod q) (Submodule.span (ZMod q) S) < k →
            Set.ncard S ≤ n - d) ∧
          (∃ (I : Set (Fin k → ZMod q)), I ⊆ Set.range C ∧
            Module.rank (ZMod q) (Submodule.span (ZMod q) I) = k ∧
            ∀ (c : Fin k → ZMod q), c ∈ I →
              ∃ (R : Set (Fin k → ZMod q)), R ⊆ Set.range C ∧
                Set.ncard R ≤ r ∧ c ∉ R ∧
                c ∈ Submodule.span (ZMod q) R)

end Audit.A3759s38
