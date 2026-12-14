import Mathlib

set_option autoImplicit false

namespace Audit.A3307s70

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G],
    let βG := Ultrafilter G
    let cl (A : Set G) : Set βG := {p | A ∈ p}
    let ι : G → βG := fun g => pure g
    (∀ (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ∀ f : G → K, ∃ βf : βG → K,
        Continuous βf ∧ ∀ g : G, βf (ι g) = f g)

end Audit.A3307s70
