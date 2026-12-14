import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s1

def ExtremelyAmenable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X],
    Continuous (fun p : G × X => p.1 • p.2) → ∃ x : X, ∀ g : G, g • x = x

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (H : Subgroup G),
    Continuous (fun p : G × G => p.1 * p.2⁻¹) →
    ExtremelyAmenable G →
    IsOpen (H : Set G) →
    ExtremelyAmenable H

end Audit.A3422s1
