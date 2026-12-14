import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s12

def EdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Set V)
    (edgeDist : Sym2 V → V → Nat) : Prop :=
  ∀ e₁ e₂ : Sym2 V,
    e₁ ∈ G.edgeSet →
    e₂ ∈ G.edgeSet →
    e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDist e₁ w ≠ edgeDist e₂ w

def EdgeDistanceConvention {V : Type} (G : SimpleGraph V)
    (edgeDist : Sym2 V → V → Nat) : Prop :=
  ∀ e : Sym2 V, ∀ w x y : V,
    Sym2.mk x y = e →
    edgeDist e w = min (G.dist x w) (G.dist y w)

def claim_1 : Prop :=
  ∀ (I V : Type) (U : Set I) (i : I)
    (G : SimpleGraph V) (S : Set V)
    (edgeDist : Sym2 V → V → Nat)
    (T a₁ a₂ b₁ b₂ : V),
    i ∈ U →
    G.Connected →
    EdgeDistanceConvention G edgeDist →
    Sym2.mk T a₁ ∈ G.edgeSet →
    Sym2.mk T a₂ ∈ G.edgeSet →
    (∀ w : V,
      (w ≠ a₁ ∧ w ≠ a₂ ∧ w ≠ b₁ ∧ w ≠ b₂) →
      edgeDist (Sym2.mk T a₁) w = edgeDist (Sym2.mk T a₂) w) →
    EdgeMetricGenerator G S edgeDist →
    ∃ w : V,
      w ∈ S ∧
      (w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂)

end Audit.A3322s12
