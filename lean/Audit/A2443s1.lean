import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2443s1

noncomputable def ddtEntry {K : Type*} [Field K] [Fintype K] (f : Polynomial K) (a b : K) : ℕ :=
  Set.ncard {x : K | Polynomial.eval (x + a) f - Polynomial.eval x f = b}

noncomputable def omegaCount {K : Type*} [Field K] [Fintype K] (f : Polynomial K) (i : ℕ) : ℕ :=
  Set.ncard {p : K × K | ddtEntry f p.1 p.2 = i}

noncomputable def n4Count {K : Type*} [Field K] [Fintype K] (f : Polynomial K) : ℕ :=
  Set.ncard {t : K × K × K × K |
    t.1 - t.2.1 + t.2.2.1 - t.2.2.2 = 0 ∧
    Polynomial.eval t.1 f - Polynomial.eval t.2.1 f
      + Polynomial.eval t.2.2.1 f - Polynomial.eval t.2.2.2 f = 0}

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (f : Polynomial K),
    (∑ i ∈ Finset.range (Fintype.card K + 1), omegaCount f i) = (Fintype.card K)^2 ∧
    (∑ i ∈ Finset.range (Fintype.card K + 1), i * omegaCount f i) = (Fintype.card K)^2 ∧
    (∑ i ∈ Finset.range (Fintype.card K + 1), i^2 * omegaCount f i) = n4Count f

end Audit.A2443s1
