import Mathlib

set_option autoImplicit false

namespace Audit.A3038s6

def ProbabilityModel : Type :=
  (List ℝ → Prop) → ℝ

def IsProbabilityModel (p : ProbabilityModel) : Prop :=
  p (fun _ => False) = 0 ∧
  p (fun _ => True) = 1 ∧
  ∀ A : List ℝ → Prop, 0 ≤ p A ∧ p A ≤ 1

def CoordinateInterval (i : ℕ) (a b : ℝ) (xs : List ℝ) : Prop :=
  a ≤ xs.getD i 0 ∧ xs.getD i 0 ≤ b

def UniformProductSample
    (n : ℕ) (L : ℝ) (p : ProbabilityModel) : Prop :=
  0 < n ∧
  2 < L ∧
  IsProbabilityModel p ∧
  (∀ i a b : ℕ,
    i < n →
    0 ≤ a →
    a ≤ b →
    b ≤ L →
      L * p (fun xs =>
        xs.length = n ∧ CoordinateInterval i a b xs) = 1) ∧
  (∀ i j a b c d : ℕ,
    i < n →
    j < n →
    i ≠ j →
    0 ≤ a →
    a ≤ b →
    b ≤ L →
    0 ≤ c →
    c ≤ d →
    d ≤ L →
      p (fun xs =>
        xs.length = n ∧
        CoordinateInterval i a b xs ∧
        CoordinateInterval j c d xs) =
        p (fun xs =>
          xs.length = n ∧ CoordinateInterval i a b xs) *
        p (fun xs =>
          xs.length = n ∧ CoordinateInterval j c d xs))

def ComfortablySpaced (δ L0 : ℝ) (xs : List ℝ) : Prop :=
  let ys := xs.mergeSort fun x y => decide (x ≤ y)
  ∀ i : ℕ,
    i + 1 < ys.length →
    ys.getD i 0 ≥ L0 →
      ys.getD (i + 1) 0 - ys.getD i 0 ≥
        δ * Real.exp (-ys.getD i 0)

def FailureEvent (n : ℕ) (δ L0 : ℝ) (xs : List ℝ) : Prop :=
  xs.length = n ∧ ¬ ComfortablySpaced δ L0 xs

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C →
    ∀ n : ℕ,
      ∀ L : ℝ,
        ∀ p : ProbabilityModel,
          UniformProductSample n L p ∧
          |L - (n : ℝ)| < L ^ (3 / 4 : ℝ) →
            ∀ δ : ℝ,
              0 < δ →
              ∀ L0 : ℝ,
                0 ≤ L0 ∧
                L0 < L →
                  p (FailureEvent n δ L0) ≤
                    C * δ * Real.exp (-L0)

end Audit.A3038s6
