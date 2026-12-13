import Mathlib

set_option autoImplicit false

namespace Audit.A3137s2

noncomputable def subdet {K : Type} [Field K] (M : Matrix ℕ ℕ K) (I J : Finset ℕ) : K :=
  if h : I.card = J.card then Matrix.det (Matrix.submatrix M (fun a : Fin I.card => ((I.equivFin.symm a) : ℕ)) (fun a : Fin I.card => ((J.equivFin.symm (finCongr h a)) : ℕ))) else 0

noncomputable def subdetP {K : Type} [CommRing K] (M : Matrix ℕ ℕ (MvPolynomial (ℕ × ℕ) K)) (I J : Finset ℕ) : MvPolynomial (ℕ × ℕ) K :=
  if h : I.card = J.card then Matrix.det (Matrix.submatrix M (fun a : Fin I.card => ((I.equivFin.symm a) : ℕ)) (fun a : Fin I.card => ((J.equivFin.symm (finCongr h a)) : ℕ))) else 0

noncomputable def hmatFromR {K : Type} [Field K] (Rmat : Matrix ℕ ℕ K) (k s t : ℕ) : K :=
  if t ≤ k + 1 then -Rmat t s else if t = s + (k + 1) then 1 else 0

noncomputable def maxMinorPoly {K : Type} [Field K] (Rmat : Matrix ℕ ℕ K) (k n r : ℕ) (J : Finset ℕ) : MvPolynomial (ℕ × ℕ) K :=
  subdetP (fun i s => ∑ t ∈ Finset.Icc 1 n, MvPolynomial.X (i, t) * MvPolynomial.C (hmatFromR Rmat k s t)) (Finset.Icc 1 r) J

noncomputable def detCPoly {K : Type} [Field K] (r : ℕ) (T : Finset ℕ) : MvPolynomial (ℕ × ℕ) K :=
  subdetP (fun i j => MvPolynomial.X (i, j)) (Finset.Icc 1 r) T

noncomputable def pPoly {K : Type} [Field K] (Rmat : Matrix ℕ ℕ K) (k r : ℕ) (sigma : Finset ℕ → Finset ℕ → ℤ) (J : Finset ℕ) : MvPolynomial (ℕ × ℕ) K :=
  ∑ x ∈ Finset.filter (fun x => Finset.card x.1 + Finset.card x.2 = r) (Finset.product (Finset.powerset (Finset.Icc 1 (k + 1))) (Finset.powerset J)), MvPolynomial.C (((-1 : K) ^ sigma x.2 J) * subdet Rmat x.1 (J \ x.2)) * detCPoly r (x.1 ∪ Finset.image (fun i => i + (k + 1)) x.2)

noncomputable def maxMinorsSet {K : Type} [Field K] (Rmat : Matrix ℕ ℕ K) (k n r : ℕ) : Set (MvPolynomial (ℕ × ℕ) K) :=
  {p | ∃ J : Finset ℕ, J ⊆ Finset.Icc 1 (n - k - 1) ∧ Finset.card J = r ∧ p = maxMinorPoly Rmat k n r J}

def claim_1 : Prop :=
  ∀ (q m n k r : ℕ) (K : Type) [Field K] [Fintype K],
    Fintype.card K = q ^ m → 1 < q → 0 < m → k + 1 ≤ n →
    ∀ Rmat : Matrix ℕ ℕ K,
      ∃ sigma : Finset ℕ → Finset ℕ → ℤ,
        Finset.card (Finset.filter (fun J : Finset ℕ => Finset.card J = r) (Finset.powerset (Finset.Icc 1 (n - k - 1)))) = Nat.choose (n - k - 1) r ∧
        ∀ J : Finset ℕ, J ⊆ Finset.Icc 1 (n - k - 1) → Finset.card J = r →
          pPoly Rmat k r sigma J ∈ maxMinorsSet Rmat k n r ∧
          pPoly Rmat k r sigma J = maxMinorPoly Rmat k n r J ∧
          MvPolynomial.totalDegree (pPoly Rmat k r sigma J) = r

end Audit.A3137s2
