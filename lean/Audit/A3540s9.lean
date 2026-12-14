import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s9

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

noncomputable def isSubgradR {d p : Nat} (h : (Fin d → Fin p → ℝ) → ℝ) (B G : Fin d → Fin p → ℝ) : Prop :=
  ∀ Bp : Fin d → Fin p → ℝ,
    h B + bulletR G (fun a j => Bp a j - B a j) ≤ h Bp

noncomputable def claim_1 : Prop :=
  ∀ (d p n : Nat) (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (xs : Fin n → (Fin p → ℝ)) (cs : Fin n → (Fin d → ℝ))
    (Ω : (Fin d → Fin p → ℝ) → ℝ) (lam : ℝ),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ c, wstar c ∈ WstarR S c) →
    0 ≤ lam →
    ∀ (i : Fin n) (B Psi : Fin d → Fin p → ℝ),
      isSubgradR Ω B Psi →
      isSubgradR
        (fun Bp => ellPlusR S wstar (matVecR Bp (xs i)) (cs i) + lam * Ω Bp)
        B
        (fun a j => 2 * (wstar (cs i) a - wstar (fun t => 2 * matVecR B (xs i) t - cs i t) a) * xs i j + lam * Psi a j)

end Audit.A3540s9
