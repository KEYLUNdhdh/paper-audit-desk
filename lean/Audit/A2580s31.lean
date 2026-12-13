import Mathlib

set_option autoImplicit false

namespace Audit.A2580s31

noncomputable def mixedDetPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : MvPolynomial (Fin m) ℂ :=
  Matrix.det (fun (r : Fin d) (c : Fin d) => (if r = c then MvPolynomial.C x else 0) + ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (A i r c))

noncomputable def mixedCharVal {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => (0 : ℂ)) (List.foldl (fun (p : MvPolynomial (Fin m) ℂ) (i : Fin m) => p - MvPolynomial.pderiv i p) (mixedDetPoly A x) Finset.univ.toList)

noncomputable def paddedDetPoly {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Matrix (Fin d) (Fin d) ℂ) : MvPolynomial (ι ⊕ Fin (d - Fintype.card ι)) ℂ :=
  Matrix.det (fun (r : Fin d) (c : Fin d) => (∑ i : ι, MvPolynomial.X (Sum.inl i) * MvPolynomial.C (B i r c)) + ∑ t : Fin (d - Fintype.card ι), MvPolynomial.X (Sum.inr t) * MvPolynomial.C (if r = c then (1 : ℂ) else 0))

noncomputable def mixedDiscrGen {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((Nat.factorial (d - Fintype.card ι) : ℂ)⁻¹) * MvPolynomial.eval (fun _ => (0 : ℂ)) (List.foldl (fun (p : MvPolynomial (ι ⊕ Fin (d - Fintype.card ι)) ℂ) (v : ι ⊕ Fin (d - Fintype.card ι)) => MvPolynomial.pderiv v p) (paddedDetPoly B) Finset.univ.toList)

def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ),
    mixedCharVal A x =
      ∑ k ∈ Finset.range (d + 1), x ^ (d - k) * (-1 : ℂ) ^ k *
        ∑ S ∈ Finset.powersetCard k Finset.univ,
          mixedDiscrGen (fun j : {t // t ∈ S} => A j.1)

end Audit.A2580s31
