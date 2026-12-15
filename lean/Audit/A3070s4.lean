import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s4

/-- The paper's global setup: q = p^s is a prime power, r = q^m,
    g_i in F_r^* has order n_i, r - 1 = n_i * N_i,
    and gcd(n_i, n_j) = 1 for i ≠ j.
    N = {1, ..., u}, η : N → Z is a family of Gauss period values
    indexed by cyclotomic class representatives,
    η' : F_r → Z assigns to each nonzero field element the Gauss period
    value of the cyclotomic class it belongs to. -/

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (s : ℕ) (hs : 0 < s) (m : ℕ) (hm : 0 < s * m) (u : ℕ) (hu : 0 < u),
  let q := p ^ s
  let r := p ^ (s * m)
  ∀ (n : Fin u → ℕ) (N : Fin u → ℕ)
    (hn : ∀ i, 0 < n i)
    (hN : ∀ i, 0 < N i)
    (hr : ∀ i, r - 1 = n i * N i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j)),
  ∀ (η : Fin u → ℕ → ℤ)
    (hη : ∀ i, ∑ j ∈ Finset.range (N i), η i j = -1)
    (hη0 : ∀ i, η i 0 = n i)
    (a : Fin u → ZMod p),
  let n_prod := ∏ i, n i
  (q = 2 →
    (n_prod : ℤ) / 2 - (1 : ℤ) / 2 * ∏ i : Fin u, η i (0 : ℕ) =
    (n_prod : ℤ) / 2 - (1 : ℤ) / 2 * ∏ i : Fin u,
      (if a i = 0 then (n i : ℤ) else η i (0 : ℕ)))

end Audit.A3070s4
