import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s15

noncomputable def codeWeight (K L : Type*) [Field K] [Field L] [Algebra K L] [Module.Free K L] [Module.Finite K L] [DecidableEq K] (n : ℕ) (θ β : L) : ℕ :=
  (Finset.univ.filter fun i : Fin n => Algebra.trace K L (β * θ ^ i.val) ≠ 0).card

def claim_1 : Prop :=
  ∀ (p s m N : ℕ) (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] [Module.Free K L] [Module.Finite K L],
    Nat.Prime p → 0 < s → 0 < m →
    Fintype.card K = p ^ s →
    Fintype.card L = (p ^ s) ^ m →
    1 < N → N ∣ (Fintype.card L - 1) →
    ∀ α : Lˣ, orderOf α = Fintype.card L - 1 →
      ∀ β : L,
        ((p ^ s - 1) / Nat.gcd (p ^ s - 1) (N / Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N)) ∣
          codeWeight K L (((p ^ s) ^ m - 1) / N) (↑(α ^ N)) β

end Audit.A3443s15
