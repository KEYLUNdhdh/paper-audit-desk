import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s7

noncomputable def stir : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stir n k + (k + 1) * stir n (k + 1)

noncomputable def Ftau (τ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (((Nat.factorial (k - 1) : ℕ) : ℝ) * (stir n k : ℝ) *
      (-1 : ℝ) ^ (n - k) * τ ^ k)

def nextIdx (m : ℕ) (a : Fin m) : Fin m :=
  ⟨(a.val + 1) % m, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def partSet (m : ℕ) : Finset (Finset (Fin m × Fin m)) :=
  Finset.univ.filter fun R =>
    (∀ a, (a, a) ∈ R) ∧
    (∀ a b, (a, b) ∈ R → (b, a) ∈ R) ∧
    (∀ a b c, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R)

def classes {m : ℕ} (R : Finset (Fin m × Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun a => Finset.univ.filter fun b => (a, b) ∈ R

def tSet (N n : ℕ) (T : Finset (Fin N)) (R : Finset (Fin (2 * n) × Fin (2 * n))) :
    Finset (Fin (2 * n) → Fin N) :=
  Finset.univ.filter fun t =>
    (∀ a, t a ∈ T) ∧
    (∀ a, t a ≠ t (nextIdx (2 * n) a)) ∧
    (∀ C ∈ classes R,
      ∑ a ∈ C, (((t a).val : ℤ) - ((t (nextIdx (2 * n) a)).val : ℤ)) = 0)

noncomputable def H0mat (N : ℕ) (T : Finset (Fin N)) (Ωs : Finset (Fin N)) :
    Matrix {a // a ∈ T} {a // a ∈ T} ℂ :=
  Matrix.of fun i j =>
    if i = j then 0
    else ∑ k ∈ Ωs,
      Complex.exp (Complex.I * (k.val : ℂ) *
        ((i.1.val : ℂ) - (j.1.val : ℂ)))

noncomputable def expTr (N n : ℕ) (τ : ℝ) (T : Finset (Fin N)) : ℂ :=
  ∑ Ωs : Finset (Fin N),
    ((τ ^ Ωs.card * (1 - τ) ^ (N - Ωs.card) : ℝ) : ℂ) *
      Matrix.trace ((H0mat N T Ωs) ^ (2 * n))

noncomputable def rhsReal (N n : ℕ) (τ : ℝ) (T : Finset (Fin N)) : ℝ :=
  ∑ R ∈ partSet (2 * n),
    ∑ t ∈ tSet N n T R,
      (N : ℝ) ^ (classes R).card *
        ∏ C ∈ classes R, Ftau τ C.card

def claim_1 : Prop :=
  ∀ (N n : ℕ) (τ : ℝ) (T : Finset (Fin N)),
    1 ≤ N → 1 ≤ n → 0 < τ → τ < 1 →
    expTr N n τ T = ((rhsReal N n τ T : ℝ) : ℂ)

end Audit.A3370s7
