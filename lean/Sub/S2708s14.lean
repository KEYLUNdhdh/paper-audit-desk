import Mathlib
import Audit.A2708
import Audit.A2708s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2708s14

theorem solution : Audit.A2708.claim_14 ↔ Audit.A2708s14.claim_1 := by
  have h1 : Audit.A2708.claim_14 := by
    intro n G v
    haveI : Fintype {u : Fin n // G.Reachable v u} := Fintype.ofFinite _
    have hpos : 0 < Fintype.card {u : Fin n // G.Reachable v u} :=
      Fintype.card_pos_iff.mpr ⟨⟨v, SimpleGraph.Reachable.refl v⟩⟩
    have hcard : Audit.A2708.compSize G v = Fintype.card {u : Fin n // G.Reachable v u} :=
      Nat.card_eq_fintype_card
    rw [hcard]
    exact hpos
  have h2 : Audit.A2708s14.claim_1 := by
    intro n c u
    have hmem : u ∈ Finset.univ.filter (fun v => c v = c u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hpos : 0 < (Finset.univ.filter (fun v => c v = c u)).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    exact hpos
  exact ⟨fun _ => h2, fun _ => h1⟩

end Sub.S2708s14
