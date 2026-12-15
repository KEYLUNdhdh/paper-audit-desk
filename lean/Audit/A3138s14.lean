import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s14

def evalModP {D : ℕ} (P : MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] (x : Fin D → ZMod p) : ZMod p :=
  MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) x P

noncomputable def c_p {D J : ℕ} (Ps : Fin J → MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] : ℝ :=
  ((Finset.univ.filter (fun x : Fin D → ZMod p =>
    ∀ j, evalModP (Ps j) p x = 0)).card : ℝ) / (p : ℝ) ^ D

noncomputable def c_p_compl {D J : ℕ} (Ps : Fin J → MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] : ℝ :=
  ((Finset.univ.filter (fun x : Fin D → ZMod p =>
    ∀ j, evalModP (Ps j) p x ≠ 0)).card : ℝ) / (p : ℝ) ^ D

def vanishIdenticallyModP {D : ℕ} (P : MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] : Prop :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) P = 0

def nonZeroConstantModP {D : ℕ} (P : MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] : Prop :=
  ∃ c : ZMod p, c ≠ 0 ∧
    MvPolynomial.map (Int.castRingHom (ZMod p)) P = MvPolynomial.C c

def nonConstantModP {D : ℕ} (P : MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] : Prop :=
  ¬∃ c : ZMod p, MvPolynomial.map (Int.castRingHom (ZMod p)) P = MvPolynomial.C c

def jointlyCoprimeModP {D J : ℕ} (Ps : Fin J → MvPolynomial (Fin D) ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] : Prop :=
  ¬∃ Q : MvPolynomial (Fin D) (ZMod p), Irreducible Q ∧
    ∀ j, Q ∣ MvPolynomial.map (Int.castRingHom (ZMod p)) (Ps j)

noncomputable def claim_1 : Prop :=
  ∀ (D J d : ℕ) (p : ℕ) [Fact (Nat.Prime p)]
    (Ps : Fin J → MvPolynomial (Fin D) ℤ),
    (∀ j, MvPolynomial.totalDegree (Ps j) ≤ d) →
    ((∀ j, vanishIdenticallyModP (Ps j) p) → c_p Ps p = 1) ∧
    ((∃ j, vanishIdenticallyModP (Ps j) p) → c_p_compl Ps p = 0) ∧
    ((∃ j, nonZeroConstantModP (Ps j) p) → c_p Ps p = 0) ∧
    ((∃ j, nonConstantModP (Ps j) p) →
      ∃ C : ℝ, C > 0 ∧ c_p Ps p ≤ C / (p : ℝ)) ∧
    (jointlyCoprimeModP Ps p →
      ∃ C : ℝ, C > 0 ∧ c_p Ps p ≤ C / (p : ℝ) ^ 2)

end Audit.A3138s14
