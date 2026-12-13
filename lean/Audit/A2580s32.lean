import Mathlib

set_option autoImplicit false

namespace Audit.A2580s32

noncomputable def mixedDisc {d : ℕ} (B : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin d), Matrix.det (fun a b => B (σ a) a b)

noncomputable def paddedFamily {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (S : Finset (Fin d)) : Fin d → Matrix (Fin d) (Fin d) ℂ :=
  fun j => if h : j.val < S.card then A (S.orderEmbOfFin rfl ⟨j.val, h⟩) else 1

noncomputable def subsetDisc {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (S : Finset (Fin d)) : ℂ :=
  mixedDisc (paddedFamily A S) / ((d - S.card).factorial : ℂ)

noncomputable def mixedPoly {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Polynomial ℂ :=
  ∑ S : Finset (Fin d), Polynomial.C ((-1 : ℂ) ^ S.card) *
    Polynomial.C (subsetDisc A S) * Polynomial.X ^ (d - S.card)

noncomputable def matchingPoly {d : ℕ} (w : Fin d → Fin d → ℂ) : Polynomial ℂ :=
  ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin d × Fin d) =>
      E.card = (E.image Prod.fst).card ∧ E.card = (E.image Prod.snd).card),
    Polynomial.C ((-1 : ℂ) ^ E.card) *
      Polynomial.C (∏ e ∈ E, w e.1 e.2) * Polynomial.X ^ (d - E.card)

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    (∀ i a b, a ≠ b → A i a b = 0) →
    mixedPoly A = matchingPoly (fun i j => A i j j)

end Audit.A2580s32
