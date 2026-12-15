import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s33

/-- A CSS cubic code on the periodic lattice $\mathbb{Z}_L^3$ has $m$ qubits per site,
    $L^3$ X-type generators and $L^3$ Z-type generators. The number of encoded qubits is
    $k = m \cdot L^3 - \mathrm{rank}_X - \mathrm{rank}_Z$. -/
def k (m L r_X r_Z : ℕ) : ℕ := m * L^3 - r_X - r_Z

/-- The statement that a CSS cubic code on $\mathbb{Z}_L^3$ has $k \geq 2$,
    using that the product of all X-type generators is the identity (giving one linear
    dependency, so $\mathrm{rank}_X \leq L^3 - 1$) and similarly for Z-type.
    For the cubic codes, $m = 2$, so the number of generators equals the number of qubits. -/
def claim_1 : Prop :=
  ∀ (L : ℕ), L ≥ 2 →
    ∀ (r_X r_Z : ℕ),
      r_X ≤ L^3 - 1 →
      r_Z ≤ L^3 - 1 →
      k 2 L r_X r_Z ≥ 2

end Audit.A3818s33
