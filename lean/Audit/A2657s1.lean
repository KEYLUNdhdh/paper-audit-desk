import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2657s1

noncomputable def claimTangent (d : ℕ) (p : Fin d → ℝ)
    (S : Set (Fin d → ℝ)) : AffineSubspace ℝ (Fin d → ℝ) :=
  affineSpan ℝ {v : Fin d → ℝ |
    ∃ γ : ℝ → Fin d → ℝ, ContDiff ℝ ⊤ γ ∧ (∀ t, γ t ∈ S) ∧ γ 0 = p ∧ v = deriv γ 0}

def claimVariety (d : ℕ) (V : Set (Fin d → ℂ)) : Prop :=
  (∃ F : Set (MvPolynomial (Fin d) ℂ),
    V = {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}) ∧
  V.Nonempty ∧
  ¬ ∃ V1 V2 : Set (Fin d → ℂ),
    (∃ F : Set (MvPolynomial (Fin d) ℂ),
      V1 = {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}) ∧
    (∃ F : Set (MvPolynomial (Fin d) ℂ),
      V2 = {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}) ∧
    V1 ⊂ V ∧ V2 ⊂ V ∧ V = V1 ∪ V2

def claimChain (d : ℕ) (V : Set (Fin d → ℂ)) (n : ℕ) : Prop :=
  ∃ W : Fin (n + 1) → Set (Fin d → ℂ),
    (∀ i, claimVariety d (W i)) ∧ StrictMono W ∧ W (Fin.last n) = V

def claimDim (d : ℕ) (V : Set (Fin d → ℂ)) (k : ℕ) : Prop :=
  claimChain d V k ∧ ¬ claimChain d V (k + 1)

def claimPlane (d : ℕ) (W : AffineSubspace ℂ (Fin d → ℂ)) (k : ℕ) : Prop :=
  ∃ v : Fin d → ℂ, ∃ s : Fin (d - k) → (Fin d → ℂ),
    LinearIndependent ℂ s ∧
    W = {x : Fin d → ℂ | ∀ i, ∑ j, s i j * (x j - v j) = 0}

def claimDegBound (d k : ℕ) (V : Set (Fin d → ℂ)) (C0 : ℝ) : Prop :=
  ∀ W : AffineSubspace ℂ (Fin d → ℂ), claimPlane d W k →
    ∃ t : Finset (Fin d → ℂ), (↑t : Set (Fin d → ℂ)) = V ∩ (W : Set (Fin d → ℂ)) ∧
      (t.card : ℝ) ≤ C0

def claimAxiomI (k d : ℕ) (C0 : ℝ) (S : Set (Fin d → ℝ)) : Prop :=
  ∃ V : Set (Fin d → ℂ), claimVariety d V ∧ claimDim d V k ∧ claimDegBound d k V C0 ∧
    S = {x : Fin d → ℝ | (fun i => (x i : ℂ)) ∈ V}

def claim_1 : Prop :=
  ∀ (k d : ℕ) (ε C0 : ℝ) (hd : 2 * k ≤ d) (hε : 0 < ε) (hC0 : 1 ≤ C0)
    (P : Finset (Fin d → ℝ)) (L : Finset (Set (Fin d → ℝ)))
    (I : Finset ((Fin d → ℝ) × Set (Fin d → ℝ))),
    (∀ x ∈ I, x.1 ∈ P ∧ x.2 ∈ L ∧ x.1 ∈ x.2) →
    (∀ l ∈ L, claimAxiomI k d C0 l) →
    (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' →
      ((P.filter (fun p => (p, l) ∈ I ∧ (p, l') ∈ I)).card : ℝ) ≤ C0) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      ((L.filter (fun l => (p, l) ∈ I ∧ (p', l) ∈ I)).card : ℝ) ≤ C0) →
    (∀ x ∈ I, ∃ T : AffineSubspace ℝ (Fin d → ℝ),
      Module.finrank ℝ ↥T.direction = k ∧ x.1 ∈ T ∧
      T = claimTangent d x.1 x.2 ∧
      (∀ T' : AffineSubspace ℝ (Fin d → ℝ),
        Module.finrank ℝ ↥T'.direction = k → x.1 ∈ T' →
        T' = claimTangent d x.1 x.2 → T' = T)) →
    (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ∀ p ∈ P, (p, l) ∈ I → (p, l') ∈ I →
      ((claimTangent d p l : Set (Fin d → ℝ)) ∩
        (claimTangent d p l' : Set (Fin d → ℝ))) = {p}) →
    (I.card : ℝ) ≤ Real.sqrt C0 * (P.card : ℝ) * Real.sqrt (L.card : ℝ) + (L.card : ℝ) ∧
    (I.card : ℝ) ≤ Real.sqrt C0 * (L.card : ℝ) * Real.sqrt (P.card : ℝ) + (P.card : ℝ)

end Audit.A2657s1
