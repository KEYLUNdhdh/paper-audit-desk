import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3038s7

noncomputable def B_1 : ℝ := Real.eulerMascheroniConstant

noncomputable def F (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (Nat.floor x + 1)), (1 : ℝ) / (p : ℝ)

noncomputable def u_val (N D : ℝ) : ℝ :=
  Real.log N / Real.exp (F D - B_1)

noncomputable def S_r (N D : ℝ) (r : ℕ) : Finset ℕ :=
  Finset.filter (fun n =>
    Squarefree n ∧
    (n : ℝ) < N ∧
    n > 0 ∧
    (Nat.primeFactorsList n).length = r ∧
    ∀ p ∈ Nat.primeFactorsList n, (p : ℝ) > D)
    (Finset.range (Nat.floor N + 1))

noncomputable def N_1 (N D : ℝ) : ℝ :=
  Real.exp (Real.sqrt (Real.log N * Real.exp (F D - B_1)))

noncomputable def S_r_k (N D : ℝ) (r k : ℕ) : Finset ℕ :=
  Finset.filter (fun n =>
    ((Nat.primeFactorsList n).filter (fun p => (p : ℝ) < N_1 N D)).length = k)
    (S_r N D r)

def claim_1 : Prop :=
  ∀ (ε : ℝ), 1 > ε ∧ ε > 0 →
    ∃ (c C N₀ : ℝ), c > 0 ∧ C > 0 ∧
      ∀ (N D : ℝ) (r : ℕ),
        N ≥ N₀ →
        Real.log (Real.log N) > (1 + ε) * Real.log (Real.log D) ∧ Real.log (Real.log D) > 0 →
        (1 : ℝ) ≤ ε * (r : ℝ) ∧ ε * (r : ℝ) ≤ Real.log (u_val N D) ∧ Real.log (u_val N D) ≤ ε⁻¹ * (r : ℝ) →
        let bad_union := Finset.biUnion
          (Finset.filter (fun (k : ℕ) => |(r : ℝ) - 0.5 * (k : ℝ)| > (r : ℝ) ^ (2 / 3 : ℝ)) (Finset.range (r + 1)))
          (fun k => S_r_k N D r k)
        ((bad_union.card : ℝ) / ((S_r N D r).card : ℝ)) ≤
          C * Real.exp (-c * (Real.log (Real.log N)) ^ (1 / 3 : ℝ))

end Audit.A3038s7
