import Mathlib

set_option autoImplicit false

namespace Audit.A2755s2

noncomputable def IsKPlex {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Set V) : Prop :=
  ∀ u ∈ P, (P \ G.neighborSet u).ncard ≤ k

noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ), 0 < k →
  ∀ {V : Type*} (G : SimpleGraph V) (P : Set V),
    IsKPlex G k P →
    (2 * k - 1 ≤ P.ncard →
      (∀ u (hu : u ∈ P) v (hv : v ∈ P),
        (G.induce P).Reachable ⟨u, hu⟩ ⟨v, hv⟩) ∧
      (∀ u (hu : u ∈ P) v (hv : v ∈ P),
        (G.induce P).dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ 2)) ∧
    (∃ (W : Type) (H : SimpleGraph W) (Q : Set W),
      IsKPlex H k Q ∧ Q.ncard ≤ 2 * k - 2 ∧
      ¬ (Nonempty Q ∧ (H.induce Q).Preconnected))

end Audit.A2755s2
