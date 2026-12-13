import Mathlib

set_option autoImplicit false

namespace Audit.A3039s3

open MeasureTheory Filter

noncomputable def valTN {m r n : ℕ} (E : Finset (Fin r × Fin r)) (q : Fin r → MvPolynomial (Fin m) ℝ) (Mat : Fin n → Fin n → ℝ) (xs : Fin m → Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin r → Fin n, (∏ v, MvPolynomial.eval (fun j => xs j (i v)) (q v)) * ∏ e ∈ E, Mat (i e.1) (i e.2)

def TN (m : ℕ) : Type :=
  Σ r : ℕ, Finset (Fin r × Fin r) × (Fin r → MvPolynomial (Fin m) ℝ)

noncomputable def valOfTN {m n : ℕ} (T : TN m) (Mat : Fin n → Fin n → ℝ) (xs : Fin m → Fin n → ℝ) : ℝ :=
  valTN T.2.1 T.2.2 Mat xs

def IsTreeTN {m : ℕ} (T : TN m) : Prop :=
  (∀ u, (u, u) ∉ T.2.1) ∧
  (∀ u v, Relation.ReflTransGen (fun a b => (a, b) ∈ T.2.1 ∨ (b, a) ∈ T.2.1) u v) ∧
  (T.1 = 0 ∨ T.2.1.card + 1 = T.1) ∧
  (∀ u v, (u, v) ∈ T.2.1 → (v, u) ∉ T.2.1)

def IsPoly {m : ℕ} (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℝ, ∀ x, f x = MvPolynomial.eval x P

noncomputable def claim_1 : Prop :=
  ∀ (t k n : ℕ), 1 ≤ t →
  ∀ (Wmat : Fin n → Fin n → ℝ) (u1 : Fin n → ℝ) (Fvec : ℕ → Fin n → ℝ)
    (Ut Zt : ℕ → Fin n → ℝ) (btilde : ℕ → ℕ → ℝ)
    (utilde : ∀ s : ℕ, (Fin (s + k) → ℝ) → ℝ),
  (∀ s, IsPoly (utilde s)) →
  (∀ s, 1 ≤ s → ∀ i, Ut (s + 1) i = utilde s (fun j => if j.val < s then Zt (j.val + 1) i else Fvec (j.val - s + 1) i)) →
  (∀ s, 1 ≤ s → ∀ i, Zt s i = (∑ j, Wmat i j * Ut s j) - ∑ r ∈ Finset.Icc 1 s, btilde s r * Ut r i) →
  ∀ (pFun : (Fin (2 * t + k) → ℝ) → ℝ), IsPoly pFun →
  ∃ L : List (TN (k + 1)), (∀ T ∈ L, IsTreeTN T) ∧
    ((n : ℝ)⁻¹ * ∑ i, pFun (fun j => if j.val < t then Ut (j.val + 1) i else if j.val < 2 * t then Zt (j.val - t + 1) i else Fvec (j.val - 2 * t + 1) i)) =
      (L.map (fun T => valOfTN T Wmat (fun j i => if j.val = 0 then u1 i else Fvec j.val i))).sum

end Audit.A3039s3
