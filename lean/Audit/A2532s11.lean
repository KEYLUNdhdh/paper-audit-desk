import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s11

noncomputable def S1lam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => S1lam lam n k + (((k : ℝ) + 1) * lam - (n : ℝ)) * S1lam lam n (k + 1)

noncomputable def Dlam (lam : ℝ) (n : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 (n + 1), lam ^ (m - 1) * S1lam 0 (n + 1) m) / ((n : ℝ) + 1)

noncomputable def Dlamr (lam : ℝ) (r n : ℕ) : ℝ :=
  S1lam lam (n + r) r / ((n + r).choose n : ℝ)

def claim_1 : Prop :=
  ∀ (lam : ℝ) (r n : ℕ), 0 < r →
    Dlamr lam r n =
      ∑ f ∈ (Finset.univ : Finset (Fin r → Fin (n + 1))),
        if (∑ i, (f i).val) = n then
          ((n.factorial : ℝ) / ∏ i, ((f i).val.factorial : ℝ)) *
            ∏ i, Dlam lam (f i).val
        else 0

end Audit.A2532s11
