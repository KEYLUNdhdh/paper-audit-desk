import Mathlib

set_option autoImplicit false

namespace Audit.A3271s90

def mydot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
noncomputable def Chat {n m : ℕ} (x : Fin m → Fin n → ℝ) (y mu u : Fin n → ℝ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) (γ : ℝ) : ℝ :=
  Finset.sup' Finset.univ hm (fun j => |mydot (x j) (y - mu - γ • u)|)
def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (x : Fin m → Fin n → ℝ) (y mu u : Fin n → ℝ)
    (Ahat : Finset (Fin m)) (hA : Ahat.Nonempty),
    Ahat = Finset.univ.filter (fun j => |mydot (x j) (y - mu)| = Chat x y mu u hm 0) →
    -deriv (Chat x y mu u hm) 0 =
      Finset.inf' Ahat hA (fun j => |mydot (x j) u|)

end Audit.A3271s90
