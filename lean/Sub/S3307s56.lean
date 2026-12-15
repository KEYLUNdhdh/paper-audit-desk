import Mathlib
import Audit.A3307
import Audit.A3307s56

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s56

open scoped Classical

theorem solution : Audit.A3307.claim_56 ↔ Audit.A3307s56.claim_1 := by
  classical
  have hult : ∀ {α : Type} (s : Set α) (p : Ultrafilter α),
      Filter.Tendsto (fun m => if m ∈ s then (1 : ℂ) else 0) p.toFilter
        (nhds (if s ∈ p then (1 : ℂ) else 0)) := by
    intro α s p
    by_cases hs : s ∈ p
    · rw [if_pos hs]
      have hev : ∀ᶠ m in p.toFilter, m ∈ s := hs
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with m hm
      simp [hm]
    · rw [if_neg hs]
      have hc : sᶜ ∈ p := (Ultrafilter.mem_or_compl_mem p s).resolve_left hs
      have hev : ∀ᶠ m in p.toFilter, m ∉ s := hc
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with m hm
      simp [hm]
  constructor
  · intro _
    intro f hf m
    refine ⟨?_, ?_⟩
    · funext n
      have ht : Filter.Tendsto (fun k => f (n + k))
          ((pure m : Ultrafilter ℕ).toFilter) (nhds (f (n + m))) := by
        have h := tendsto_pure_nhds (f := fun k : ℕ => f (n + k)) (a := m)
        simpa only [Ultrafilter.coe_pure] using h
      have hex : ∃ x : ℂ, Filter.Tendsto (fun k => f (n + k))
          ((pure m : Ultrafilter ℕ).toFilter) (nhds x) := ⟨f (n + m), ht⟩
      have heq := tendsto_nhds_unique (Classical.epsilon_spec hex) ht
      unfold Audit.A3307s56.shiftU Audit.A3307s56.shiftR
        Audit.A3307s56.ultrafilterLimit
      exact heq
    · intro A p
      funext x
      have ht0 := hult {k | k + x ∈ A} p
      have ht : Filter.Tendsto (fun m => Audit.A3307s56.complexIndicator A (x + m))
          p.toFilter (nhds (if {k | k + x ∈ A} ∈ p then (1 : ℂ) else 0)) := by
        refine Filter.Tendsto.congr (fun m => ?_) ht0
        by_cases h : x + m ∈ A
        · have h2 : m ∈ {k | k + x ∈ A} := by
            show m + x ∈ A
            rw [add_comm]
            exact h
          simp [Audit.A3307s56.complexIndicator, Set.indicator, h, h2]
        · have h2 : m ∉ {k | k + x ∈ A} := by
            show m + x ∉ A
            rw [add_comm]
            exact h
          simp [Audit.A3307s56.complexIndicator, Set.indicator, h, h2]
      have hex : ∃ y : ℂ, Filter.Tendsto
          (fun m => Audit.A3307s56.complexIndicator A (x + m)) p.toFilter (nhds y) :=
        ⟨_, ht⟩
      have heq := tendsto_nhds_unique (Classical.epsilon_spec hex) ht
      unfold Audit.A3307s56.shiftU Audit.A3307s56.ultrafilterLimit
      rw [heq]
      by_cases hx : x ∈ Audit.A3307s56.setSubUltrafilter A p
      · have h2 : {k | k + x ∈ A} ∈ p := hx
        simp [Audit.A3307s56.complexIndicator, Set.indicator, hx, h2]
      · have h2 : {k | k + x ∈ A} ∉ p := hx
        simp [Audit.A3307s56.complexIndicator, Set.indicator, hx, h2]
  · intro _
    refine ⟨?_, ?_⟩
    · intro f hf m n
      have h := tendsto_pure_nhds (f := fun k : ℕ+ => f (n + k)) (a := m)
      simpa only [Ultrafilter.coe_pure] using h
    · intro A p n
      exact hult {m | n + m ∈ A} p

end Sub.S3307s56
