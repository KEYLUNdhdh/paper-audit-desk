import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s10

def etaChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) : ℤ :=
  if a = 0 then 0 else if ∃ x : K, x * x = a then 1 else -1

def traceA {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℤ :=
  (Finset.card (Finset.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)) Finset.univ) : ℤ) - (Fintype.card K : ℤ)

def countSol {K : Type} [Field K] [Fintype K] [DecidableEq K] (p n : ℕ) (c b : K) : ℕ :=
  Finset.card (Finset.filter (fun x : K => (x + 1) ^ ((p ^ n + 1) / 2) - c * x ^ ((p ^ n + 1) / 2) = b) Finset.univ)

def omegaSpec {K : Type} [Field K] [Fintype K] [DecidableEq K] (p n : ℕ) (c : K) (i : ℕ) : ℕ :=
  Finset.card (Finset.filter (fun b : K => countSol p n c b = i) Finset.univ)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
    etaChar (-1 : K) = -1 → etaChar (1 - c ^ 2) = 1 →
    (omegaSpec p n c 0 : ℚ) = (1 / 8) * (3 * (p : ℚ) ^ n + (traceA c : ℚ) - 3) ∧
    (omegaSpec p n c 1 : ℚ) = (1 / 4) * ((p : ℚ) ^ n - (traceA c : ℚ) + 1) ∧
    (omegaSpec p n c 2 : ℚ) = (1 / 8) * (3 * (p : ℚ) ^ n + (traceA c : ℚ) + 1)

end Audit.A3774s10
