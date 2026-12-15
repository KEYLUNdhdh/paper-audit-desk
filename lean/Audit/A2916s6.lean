import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s6

def degreeOf {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

def applyTensor {k n : ℕ} (T : Fin n → (Fin (k - 1) → Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ v : Fin (k - 1) → Fin n, T i v * ∏ s : Fin (k - 1), x (v s)

noncomputable def adjacencyTensor {k n : ℕ} (E : Finset (Finset (Fin n))) : Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i v => if insert i (Finset.univ.image v) ∈ E then ((Nat.factorial (k - 1) : ℝ))⁻¹ else 0

def degreeTensor {k n : ℕ} (E : Finset (Finset (Fin n))) : Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i v => if ∀ s : Fin (k - 1), v s = i then (degreeOf E i : ℝ) else 0

noncomputable def laplacianTensor {k n : ℕ} (E : Finset (Finset (Fin n))) : Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i v => degreeTensor (k := k) E i v - adjacencyTensor (k := k) E i v

noncomputable def signlessLaplacianTensor {k n : ℕ} (E : Finset (Finset (Fin n))) : Fin n → (Fin (k - 1) → Fin n) → ℝ :=
  fun i v => degreeTensor (k := k) E i v + adjacencyTensor (k := k) E i v

def isHEigenpair {k n : ℕ} (T : Fin n → (Fin (k - 1) → Fin n) → ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = applyTensor T x i

def claim_1 : Prop :=
  ∀ (k n : ℕ) (E : Finset (Finset (Fin n))),
    3 ≤ k →
    k ≤ n →
    E.Nonempty →
    Even k →
    (∀ e ∈ E, e.card = k) →
    (∀ e ∈ E, ∃ i ∈ e, degreeOf E i = 1) →
    ∀ (f : Finset (Fin n) → Fin n),
      (∀ e ∈ E, f e ∈ e ∧ degreeOf E (f e) = 1) →
      ∀ (muL muQ : ℝ),
        IsGreatest {lam : ℝ | ∃ x : Fin n → ℝ, isHEigenpair (laplacianTensor (k := k) E) lam x} muL →
        IsGreatest {lam : ℝ | ∃ x : Fin n → ℝ, isHEigenpair (signlessLaplacianTensor (k := k) E) lam x} muQ →
        ((∀ x : Fin n → ℝ, (∀ i : Fin n, 0 ≤ x i) →
            isHEigenpair (signlessLaplacianTensor (k := k) E) muQ x →
            ∃ y : Fin n → ℝ, isHEigenpair (laplacianTensor (k := k) E) muL y ∧
              (∀ e ∈ E, y (f e) = -x (f e)) ∧
              (∀ j : Fin n, (∀ e ∈ E, j ≠ f e) → y j = x j)) ∧
         (∀ x : Fin n → ℝ,
            isHEigenpair (laplacianTensor (k := k) E) muL x →
            ∃ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i) ∧
              isHEigenpair (signlessLaplacianTensor (k := k) E) muQ y ∧
              (∀ j : Fin n, y j = |x j|)))

end Audit.A2916s6
