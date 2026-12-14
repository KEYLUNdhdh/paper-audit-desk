import Mathlib

set_option autoImplicit false

namespace Audit.A3331s18

noncomputable def degenerateGamma (lam : ℝ) (z : ℂ) : ℂ :=
  (lam : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((1 / (lam : ℂ)) - z) /
    Complex.Gamma (1 / (lam : ℂ))

noncomputable def prodOne (z : ℂ) : ℂ :=
  tprod (fun n : ℕ+ => (1 + z / ((n : ℕ) : ℂ)) * Complex.exp (-z / ((n : ℕ) : ℂ)))

noncomputable def prodTwo (lam : ℝ) (z : ℂ) : ℂ :=
  tprod (fun n : ℕ+ => (1 + (((1 / (lam : ℂ)) - z) / ((n : ℕ) : ℂ))) *
    Complex.exp (-(((1 / (lam : ℂ)) - z) / ((n : ℕ) : ℂ))))

noncomputable def prodThree (lam : ℝ) (z : ℂ) : ℂ :=
  tprod (fun n : ℕ+ => Complex.exp (-(1 / (((n : ℕ) : ℂ) * (lam : ℂ)))) *
    (1 + z / ((n : ℕ) : ℂ)) *
    (1 + (((1 / (lam : ℂ)) - z) / ((n : ℕ) : ℂ))))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (z : ℂ), 0 < lam → lam < 1 →
    (∀ n : ℕ, z ≠ -(n : ℂ) ∧ z ≠ (1 / (lam : ℂ)) + (n : ℂ)) →
    (1 / degenerateGamma lam z =
      Complex.Gamma (1 / (lam : ℂ)) * (lam : ℂ) ^ z *
        (1 / Complex.Gamma z) *
        (1 / Complex.Gamma ((1 / (lam : ℂ)) - z))) ∧
    (Complex.Gamma (1 / (lam : ℂ)) * (lam : ℂ) ^ z *
        (1 / Complex.Gamma z) *
        (1 / Complex.Gamma ((1 / (lam : ℂ)) - z)) =
      (lam : ℂ) ^ z * Complex.Gamma (1 / (lam : ℂ)) * z *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) *
        prodOne z *
        ((1 / (lam : ℂ)) - z) *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * (((1 / (lam : ℂ)) - z))) *
        prodTwo lam z) ∧
    ((lam : ℂ) ^ z * Complex.Gamma (1 / (lam : ℂ)) * z *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) *
        prodOne z *
        ((1 / (lam : ℂ)) - z) *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * (((1 / (lam : ℂ)) - z))) *
        prodTwo lam z =
      (lam : ℂ) ^ z * Complex.Gamma (1 / (lam : ℂ)) * z *
        ((1 / (lam : ℂ)) - z) *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) / (lam : ℂ)) *
        prodThree lam z)

end Audit.A3331s18
