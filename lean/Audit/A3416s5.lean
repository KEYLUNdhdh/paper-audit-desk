import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s5

noncomputable def nthPrimeModEqOne (s i : ℕ) : ℕ :=
  Nat.nth (fun q => q.Prime ∧ q % s = 1 % s) i

def claim_1 : Prop :=
  ∀ (n k d p : ℕ),
    0 < n →
    0 < k →
    k < d →
    d < n →
    p.Prime →
    ∀ (F K : Type) [Field F] [Field K]
      [Algebra (ZMod p) F] [Algebra F K] [Algebra (ZMod p) K]
      [IsScalarTower (ZMod p) F K],
    Module.Finite (ZMod p) F →
    Module.Finite F K →
    Module.Finite (ZMod p) K →
    ∀ (α : Fin n → F) (β : K),
      (∀ i : Fin n,
        Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) {α i}) =
          nthPrimeModEqOne (d - k + 1) i.val) →
      Algebra.adjoin (ZMod p) (Set.range α) = ⊤ →
      Module.finrank (ZMod p) F =
        ∏ i ∈ Finset.range n, nthPrimeModEqOne (d - k + 1) i →
      Module.finrank F (Algebra.adjoin F {β}) = d - k + 1 →
      Algebra.adjoin F {β} = ⊤ →
      Module.finrank F K = d - k + 1 →
      ∃ l : ℕ,
        l = Module.finrank (ZMod p) K ∧
        l = (d - k + 1) *
          ∏ i ∈ Finset.range n, nthPrimeModEqOne (d - k + 1) i

end Audit.A3416s5
