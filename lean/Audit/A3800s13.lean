import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s13

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (u v : Fin m → Fin n) (w : Fin m → ℝ)
    (deg : Fin n → ℝ) (R : Fin m → ℝ) (Zv : Fin m → ℝ) (tw : Fin m → ℝ)
    (p' : Fin m → ℝ),
    (∀ e, u e ≠ v e) →
    (∀ e, 0 < w e) →
    (∀ a b : Fin n, Relation.ReflTransGen (fun s t => ∃ e, (u e = s ∧ v e = t) ∨ (u e = t ∧ v e = s)) a b) →
    (∀ x, deg x = ∑ e, if u e = x ∨ v e = x then 1 else 0) →
    (∀ e, R e / 2 ≤ Zv e) →
    ∑ e, w e * Zv e ≤ 2 * ∑ e, w e * R e →
    (∀ e, p' e = (1 / 2) * (Zv e * w e / ∑ f, Zv f * w f + 1 / ((n : ℝ) * min (deg (u e)) (deg (v e))))) →
    (∀ e, (1 / 2) / ((n : ℝ) * min (deg (u e)) (deg (v e))) ≤ p' e) ∧
    (∀ x, ∑ e, (if u e = x ∨ v e = x then tw e / w e else 0) ≤ 2 * deg x)

end Audit.A3800s13
