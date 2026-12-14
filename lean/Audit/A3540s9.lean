import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s9

def ipR {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ k, a k * b k

def matVecR {d p : ℕ} (B : Fin d → Fin p → ℝ) (x : Fin p → ℝ) : Fin d → ℝ :=
  fun i => ∑ j, B i j * x j

def traceIPR {d p : ℕ} (A B : Fin d → Fin p → ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

noncomputable def supportR {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : ℝ :=
  sSup ((fun w => ipR v w) '' S)

noncomputable def zStarR {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf ((fun w => ipR c w) '' S)

noncomputable def lSPOPlusR {d : ℕ} (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  supportR S (fun k => c k - 2 * chat k) + 2 * ipR chat (wStar c) - zStarR S c

noncomputable def phiR {d p n : ℕ} (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ)) (Ω : (Fin d → Fin p → ℝ) → ℝ)
    (lam : ℝ) (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ))
    (i : Fin n) (B : Fin d → Fin p → ℝ) : ℝ :=
  lSPOPlusR S wStar (matVecR B (x i)) (c i) + lam * Ω B

def SubgradMat {d p : ℕ} (h : (Fin d → Fin p → ℝ) → ℝ)
    (B G : Fin d → Fin p → ℝ) : Prop :=
  ∀ B' : Fin d → Fin p → ℝ, h B + traceIPR G (B' - B) ≤ h B'

def claim_1 : Prop :=
  ∀ (d p n : ℕ) (S : Set (Fin d → ℝ))
    (wStar : (Fin d → ℝ) → (Fin d → ℝ))
    (Ω : (Fin d → Fin p → ℝ) → ℝ) (lam : ℝ)
    (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ)),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ v : Fin d → ℝ, wStar v ∈ S ∧ ∀ w ∈ S, ipR v (wStar v) ≤ ipR v w) →
    ConvexOn ℝ Set.univ Ω → 0 ≤ lam →
    ∀ (i : Fin n) (B Psi : Fin d → Fin p → ℝ),
      SubgradMat Ω B Psi →
      SubgradMat (phiR S wStar Ω lam x c i) B
        ((2 : ℝ) •
          (fun a b => (wStar (c i) -
            wStar (fun k => 2 * matVecR B (x i) k - c i k)) a * x i b)
          + lam • Psi)

end Audit.A3540s9
