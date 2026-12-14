import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s23

noncomputable def degOf (n : ℕ) (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

noncomputable def tensorAct (k n : ℕ) (T : (Fin (k - 1 + 1) → Fin n) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ f : Fin (k - 1) → Fin n, T (Fin.cons i f) * ∏ j, x (f j)

noncomputable def identityEntry (k n : ℕ) (g : Fin (k - 1 + 1) → Fin n) : ℝ :=
  if ∀ a b, g a = g b then 1 else 0

noncomputable def adjacencyEntry (k n : ℕ) (E : Finset (Finset (Fin n)))
    (g : Fin (k - 1 + 1) → Fin n) : ℝ :=
  if Finset.image g Finset.univ ∈ E then ((Nat.factorial (k - 1) : ℝ))⁻¹ else 0

noncomputable def laplacianEntry (k n : ℕ) (E : Finset (Finset (Fin n)))
    (g : Fin (k - 1 + 1) → Fin n) : ℝ :=
  (if ∀ a b, g a = g b then (degOf n E (g 0) : ℝ) else 0) - adjacencyEntry k n E g

noncomputable def isHEigenvalue (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, tensorAct k n
    (fun g => lam * identityEntry k n g - laplacianEntry k n E g) x i = 0

noncomputable def intervalEdge (n a b : ℕ) : Finset (Fin n) :=
  Finset.filter (fun v => a ≤ v.val ∧ v.val < b) Finset.univ

noncomputable def lastHypercycleEdge (k n : ℕ) : Finset (Fin n) :=
  Finset.filter (fun v => v.val = 0 ∨ (2 * k - 2 ≤ v.val ∧ v.val < 3 * k - 3)) Finset.univ

noncomputable def isHypercycleSize3 (k n : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  n = 3 * k - 3 ∧ E = {intervalEdge n 0 k, intervalEdge n (k - 1) (2 * k - 1),
    lastHypercycleEdge k n}

noncomputable def claim_1 : Prop :=
  ∀ (k n : ℕ) (E : Finset (Finset (Fin n))) (lam : ℝ),
    3 ≤ k → k ≤ n → Odd k → E.Nonempty →
    (∀ e ∈ E, e.card = k) → isHypercycleSize3 k n E → lam ≠ 1 →
    (isHEigenvalue k n E lam ↔
      lam = 2 ∨
      (∃ r : ℝ, (r - 2) ^ 2 * (1 - r) ^ (k - 2) - 1 = 0 ∧ 0 < r ∧ r < 1 ∧ lam = r ∧
        ∀ r' : ℝ, (r' - 2) ^ 2 * (1 - r') ^ (k - 2) - 1 = 0 → r' = r) ∨
      (∃ r : ℝ, (r - 2) ^ 2 * (1 - r) ^ (k - 2) - 2 * (4 : ℝ) ^ ((k : ℝ)⁻¹) = 0 ∧
        0 < r ∧ r < 1 ∧ lam = r ∧
        ∀ r' : ℝ, (r' - 2) ^ 2 * (1 - r') ^ (k - 2) - 2 * (4 : ℝ) ^ ((k : ℝ)⁻¹) = 0 → r' = r) ∨
      (∃ s : ℝ, (s = Real.sqrt (1 - lam) ∨ s = -Real.sqrt (1 - lam)) ∧
        ((lam - 2) + s ^ (k - 2)) * (2 - lam) + 2 = 0 ∧ 0 ≤ lam ∧ lam < 1))

end Audit.A2916s23
