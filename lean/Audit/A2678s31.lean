import Mathlib

set_option autoImplicit false

namespace Audit.A2678s31

noncomputable def derivList {ι : Type*} (l : List ι) (p : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  l.foldl (fun q i => MvPolynomial.pderiv i q) p

noncomputable def detLin {ι : Type*} [Fintype ι] {d : ℕ}
    (B : ι → Matrix (Fin d) (Fin d) ℂ) : MvPolynomial ι ℂ :=
  Matrix.det (Matrix.of (fun i j =>
    ∑ k, MvPolynomial.X k * MvPolynomial.C (B k i j)))

noncomputable def detLinX {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (Matrix.of (fun i j =>
    MvPolynomial.C (if i = j then x else 0) +
      ∑ k, MvPolynomial.X k * MvPolynomial.C (A k i j)))

noncomputable def mixedDiscrimFinset {d m : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (S : Finset (Fin m)) : ℂ :=
  let B : Fin m ⊕ Fin (d - S.card) → Matrix (Fin d) (Fin d) ℂ :=
    Sum.elim (fun i => if i ∈ S then A i else 0) (fun _ => 1)
  let vars : List (Fin m ⊕ Fin (d - S.card)) :=
    (List.finRange m).filterMap (fun i => if i ∈ S then some (Sum.inl i) else none) ++
      (List.finRange (d - S.card)).map Sum.inr
  MvPolynomial.eval (fun _ => (0 : ℂ)) (derivList vars (detLin B)) /
    (Nat.factorial (d - S.card) : ℂ)

noncomputable def mixedCharVal {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (x : ℂ) : ℂ :=
  ∑ S : Finset (Fin m), (-1 : ℂ) ^ S.card *
    MvPolynomial.eval (fun _ => (0 : ℂ))
      (derivList ((List.finRange m).filterMap
        (fun i => if i ∈ S then some i else none)) (detLinX A x))

def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ), ∀ x : ℂ,
    mixedCharVal A x =
      ∑ k ∈ Finset.range (d + 1), x ^ (d - k) * (-1 : ℂ) ^ k *
        (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          mixedDiscrimFinset A S)

end Audit.A2678s31
