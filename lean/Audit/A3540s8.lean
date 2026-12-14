import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s8

noncomputable def dotR {d : Nat} (u v : Fin d → ℝ) : ℝ :=
  ∑ i, u i * v i

noncomputable def suppR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  ⨆ w ∈ S, dotR c w

noncomputable def zstarR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  ⨅ w ∈ S, dotR c w

noncomputable def WstarR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ ∀ v ∈ S, dotR c w ≤ dotR c v}

noncomputable def ellPlusR {d : Nat} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  suppR S (fun i => c i - 2 * chat i) + 2 * dotR chat (wstar c) - zstarR S c

noncomputable def matVecR {d p : Nat} (B : Fin d → Fin p → ℝ) (x : Fin p → ℝ) : Fin d → ℝ :=
  fun a => ∑ j, B a j * x j

noncomputable def bulletR {d p : Nat} (M B : Fin d → Fin p → ℝ) : ℝ :=
  ∑ a, ∑ j, M a j * B a j

noncomputable def claim_1 : Prop :=
  ∀ (d p m n : Nat) (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (xs : Fin n → (Fin p → ℝ)) (cs : Fin n → (Fin d → ℝ))
    (Ω : (Fin d → Fin p → ℝ) → ℝ) (lam : ℝ),
    S = {w | ∀ k, b k ≤ ∑ j, A k j * w j} →
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ c, wstar c ∈ WstarR S c) →
    0 ≤ lam →
    (∀ B : Fin d → Fin p → ℝ,
      (1 / (n : ℝ)) * (∑ i, ellPlusR S wstar (matVecR B (xs i)) (cs i)) + lam * Ω B =
      sInf {y | ∃ q : Fin n → (Fin m → ℝ),
        (∀ i, (∀ k, 0 ≤ q i k) ∧
          (∀ j, (∑ k, A k j * q i k) = 2 * matVecR B (xs i) j - cs i j)) ∧
        y = (1 / (n : ℝ)) * (∑ i, (- dotR b (q i) +
          2 * bulletR (fun a j => wstar (cs i) a * xs i j) B -
          zstarR S (cs i))) + lam * Ω B}) ∧
    sInf {y | ∃ B : Fin d → Fin p → ℝ,
      y = (1 / (n : ℝ)) * (∑ i, ellPlusR S wstar (matVecR B (xs i)) (cs i)) + lam * Ω B} =
    sInf {y | ∃ (B : Fin d → Fin p → ℝ) (q : Fin n → (Fin m → ℝ)),
      (∀ i, (∀ k, 0 ≤ q i k) ∧
        (∀ j, (∑ k, A k j * q i k) = 2 * matVecR B (xs i) j - cs i j)) ∧
      y = (1 / (n : ℝ)) * (∑ i, (- dotR b (q i) +
        2 * bulletR (fun a j => wstar (cs i) a * xs i j) B -
        zstarR S (cs i))) + lam * Ω B}

end Audit.A3540s8
