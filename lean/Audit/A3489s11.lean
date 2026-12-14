import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s11

def Corr (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  (Finset.range (N - k)).sum (fun i => s i * s (i + k))

def BarkerBound (N k : ℕ) : ℤ :=
  ((N - k) % 2 : ℤ)

def Mod4Residue (x : ℤ) : ℤ :=
  let r := x % 4
  if r = 3 then -1 else r

def claim_1 : Prop :=
  ∀ (N m : ℕ) (hN : 0 < N) (hm : 2 * m ≤ N) (s : ℕ → ℤ),
    (∀ i : ℕ, i < N → s i = 1 ∨ s i = -1) →
    ∀ k : ℕ, 1 ≤ k → k < N →
      ((k ≤ m →
        |Corr N s k| ≥
          |Mod4Residue ((N : ℤ) - Corr N s (N - k))|) ∧
        (m < k → k < N - m →
          |Corr N s k| ≥ BarkerBound N k))

end Audit.A3489s11
