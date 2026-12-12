import Mathlib

set_option autoImplicit false

namespace Audit.A2678s30

noncomputable def mixedDiscriminantFull {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ))
    ((List.finRange d).foldl (fun (p : MvPolynomial (Fin d) ℂ) (i : Fin d) => MvPolynomial.pderiv i p)
      (Matrix.det (fun i j => Finset.sum Finset.univ (fun k => MvPolynomial.X k * MvPolynomial.C (A k i j)))))
noncomputable def mixedDiscriminantOne {d : ℕ} (A1 : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  mixedDiscriminantFull (fun i => if i.val = 0 then A1 else 1) / ((d - 1).factorial : ℂ)
noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (A1 : Matrix (Fin d) (Fin d) ℂ), 1 < d →
    mixedDiscriminantOne A1 = Matrix.trace A1

end Audit.A2678s30
