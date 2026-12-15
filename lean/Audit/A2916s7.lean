import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s7

noncomputable def hTensor (k n : ℕ) := Fin n → (Fin (k - 1) → Fin n) → ℝ

noncomputable def tAction {k n : ℕ} (T : hTensor k n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ f : Fin (k - 1) → Fin n, T i f * ∏ j : Fin (k - 1), x (f j)

def IsHEigenvalue {k n : ℕ} (T : hTensor k n) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, lam * x i ^ (k - 1) = tAction T x i

noncomputable def largestH {k n : ℕ} (T : hTensor k n) : ℝ :=
  sSup {lam : ℝ | IsHEigenvalue T lam}

def vertexDegree {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (E.filter (fun e => i ∈ e)).card

noncomputable def adjacencyTensor (k n : ℕ) (E : Finset (Finset (Fin n))) : hTensor k n :=
  fun i f => if insert i (Finset.univ.image f) ∈ E then (1 : ℝ) / ((k - 1).factorial : ℝ) else 0

noncomputable def degreeTensor (k n : ℕ) (E : Finset (Finset (Fin n))) : hTensor k n :=
  fun i f => if ∀ j : Fin (k - 1), f j = i then (vertexDegree E i : ℝ) else 0

noncomputable def laplacianTensor (k n : ℕ) (E : Finset (Finset (Fin n))) : hTensor k n :=
  fun i f => degreeTensor k n E i f - adjacencyTensor k n E i f

def IsOddBipartite {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  E = ∅ ∨
    ∃ V1 V2 : Finset (Fin n),
      Disjoint V1 V2 ∧ V1 ∪ V2 = Finset.univ ∧ V1.Nonempty ∧ V2.Nonempty ∧
        ∀ e ∈ E, Odd ((e ∩ V1).card)

def IsSunflower (k n : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (s0 : Fin k) (v : Option (Fin (k - 1) × Fin k) → Fin n),
    Function.Bijective v ∧
      E = (Finset.univ.image
            (fun j : Fin (k - 1) => Finset.univ.image (fun s : Fin k => v (some (j, s))))) ∪
          {(Finset.univ.image (fun j : Fin (k - 1) => v (some (j, s0)))) ∪ {v none}}

def claim_1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Even k →
    ∀ (n : ℕ), k ≤ n →
      ∀ (E : Finset (Finset (Fin n))),
        (∀ e ∈ E, e.card = k) → E.Nonempty → IsSunflower k n E →
        IsOddBipartite E ∧
        ∃ mu : ℝ, mu ∈ Set.Ioo (2 : ℝ) 4 ∧
          (mu - 2) - Real.rpow (1 / (mu - 1)) (1 / ((k : ℝ) - 1)) -
              (1 / (mu - 1)) ^ (k - 1) = 0 ∧
          largestH (laplacianTensor k n E) = mu ∧
          ∀ nu ∈ Set.Ioo (2 : ℝ) 4,
            (nu - 2) - Real.rpow (1 / (nu - 1)) (1 / ((k : ℝ) - 1)) -
                (1 / (nu - 1)) ^ (k - 1) = 0 → nu = mu

end Audit.A2916s7
