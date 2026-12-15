import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s3

noncomputable def mapMod (p D : ℕ) (P : MvPolynomial (Fin D) ℤ) : MvPolynomial (Fin D) (ZMod p) :=
  MvPolynomial.map (algebraMap ℤ (ZMod p)) P

noncomputable def ptMod (p D : ℕ) (x : Fin D → Fin p) : Fin D → ZMod p :=
  fun i => ((x i).1 : ZMod p)

noncomputable def cpVal (D J p : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) (S : Finset (Fin J)) : ℝ :=
  (∑ x : Fin D → Fin p, ∏ j ∈ S, if MvPolynomial.eval (ptMod p D x) (mapMod p D (P j)) = 0 then (1 : ℝ) else 0) / (p : ℝ) ^ D

noncomputable def cpBarVal (D J p : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) (S : Finset (Fin J)) : ℝ :=
  (∑ x : Fin D → Fin p, ∏ j ∈ S, if MvPolynomial.eval (ptMod p D x) (mapMod p D (P j)) ≠ 0 then (1 : ℝ) else 0) / (p : ℝ) ^ D

def TerribleFor (D J p : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) (S : Finset (Fin J)) : Prop :=
  ∃ j ∈ S, mapMod p D (P j) = 0

noncomputable def GoodFor (D J p : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) (S : Finset (Fin J)) : Prop :=
  (∀ j ∈ S, ∀ k ∈ S, j ≠ k → IsCoprime (mapMod p D (P j)) (mapMod p D (P k))) ∧
  ∀ j ∈ S, ∃ i : Fin D, ∃ A B : MvPolynomial (Fin D) (ZMod p),
    mapMod p D (P j) = A * MvPolynomial.X i + B ∧
    MvPolynomial.degreeOf i A = 0 ∧
    MvPolynomial.degreeOf i B = 0 ∧
    A ≠ 0 ∧
    IsCoprime A B

def claim_1 : Prop :=
  ∀ D J d : ℕ,
    (∀ P : Fin J → MvPolynomial (Fin D) ℤ,
      (∀ j, MvPolynomial.totalDegree (P j) ≤ d) →
      ∀ p : ℕ, p.Prime →
      ∀ S : Finset (Fin J), S.card = 0 → cpVal D J p P S = 1) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Fin J → MvPolynomial (Fin D) ℤ,
        (∀ j, MvPolynomial.totalDegree (P j) ≤ d) →
        ∀ p : ℕ, p.Prime →
        ∀ S : Finset (Fin J), 1 ≤ S.card → ¬ TerribleFor D J p P S →
          |cpVal D J p P S| ≤ C / (p : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Fin J → MvPolynomial (Fin D) ℤ,
        (∀ j, MvPolynomial.totalDegree (P j) ≤ d) →
        ∀ p : ℕ, p.Prime →
        ∀ S : Finset (Fin J), S.card = 1 → GoodFor D J p P S →
          |cpVal D J p P S - 1 / (p : ℝ)| ≤ C / (p : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Fin J → MvPolynomial (Fin D) ℤ,
        (∀ j, MvPolynomial.totalDegree (P j) ≤ d) →
        ∀ p : ℕ, p.Prime →
        ∀ S : Finset (Fin J), 1 < S.card → GoodFor D J p P S →
          |cpVal D J p P S| ≤ C / (p : ℝ) ^ 2) ∧
    (∀ P : Fin J → MvPolynomial (Fin D) ℤ,
      (∀ j, MvPolynomial.totalDegree (P j) ≤ d) →
      ∀ p : ℕ, p.Prime →
      TerribleFor D J p P Finset.univ → cpBarVal D J p P Finset.univ = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Fin J → MvPolynomial (Fin D) ℤ,
        (∀ j, MvPolynomial.totalDegree (P j) ≤ d) →
        ∀ p : ℕ, p.Prime →
        ¬ TerribleFor D J p P Finset.univ →
          |cpBarVal D J p P Finset.univ - 1| ≤ C / (p : ℝ))

end Audit.A3138s3
