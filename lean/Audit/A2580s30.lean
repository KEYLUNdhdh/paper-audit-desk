import Mathlib

set_option autoImplicit false

namespace Audit.A2580s30

noncomputable def applyDerivs {d : Nat} : List (Fin d) → MvPolynomial (Fin d) ℂ → MvPolynomial (Fin d) ℂ
  | [], p => p
  | i :: rest, p => applyDerivs rest (MvPolynomial.pderiv i p)

noncomputable def mixedDisc (d : Nat) (B : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ))
    (applyDerivs (List.finRange d)
      (Matrix.det (∑ i : Fin d, (B i).map (fun a => MvPolynomial.X i * MvPolynomial.C a))))

noncomputable def dOfSingle (d : Nat) (A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  mixedDisc d (fun i => if i.val = 0 then A else 1) / (Nat.factorial (d - 1) : ℂ)

def claim_1 : Prop :=
  ∀ (d : Nat), 1 < d → ∀ (A : Matrix (Fin d) (Fin d) ℂ), dOfSingle d A = Matrix.trace A

end Audit.A2580s30
