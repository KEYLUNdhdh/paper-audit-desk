import Mathlib

set_option autoImplicit false

namespace Audit.A2599s16

def cond_5_2 (w x y : ℕ → ℝ) (a A : ℝ) : Prop :=
  0 ≤ ∑' i : ℕ, w i * ((A * y i - x i) * (x i - a * y i))

def cond_5_5 (x y : ℕ → ℝ) (a A : ℝ) : Prop :=
  0 ≤ ∑' i : ℕ, (A * y i - x i) * (x i - a * y i)

def claim_1 : Prop :=
  ∀ (w x y : ℕ → ℝ) (a A : ℝ),
    (∀ i : ℕ, 0 ≤ w i) →
    a < A →
    (∀ i : ℕ, a * y i ≤ x i ∧ x i ≤ A * y i) →
    ((Summable (fun i : ℕ => w i * (|x i|) ^ 2) →
      Summable (fun i : ℕ => w i * (|y i|) ^ 2) →
      cond_5_2 w x y a A) ∧
     (Summable (fun i : ℕ => (|x i|) ^ 2) →
      Summable (fun i : ℕ => (|y i|) ^ 2) →
      cond_5_5 x y a A))

end Audit.A2599s16
