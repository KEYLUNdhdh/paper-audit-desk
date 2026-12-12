import Mathlib
import Audit.A2584
import Audit.A2584s5

set_option autoImplicit false

namespace Sub.S2584s5

open Filter Topology

theorem solution : Audit.A2584.claim_5 ↔ Audit.A2584s5.claim_1 := by
  have hPQ : ∀ (T : ℝ → ℝ → ℝ) (x0 : ℝ), 0 < x0 → x0 < 1 →
      (Tendsto (fun x => T x x) (𝓝[<] x0) (𝓝 (T x0 x0)) ↔
        ContinuousWithinAt (fun x => T x x) (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0) x0) := by
    intro T x0 hx0 hx1
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x0 := Ioo_mem_nhds hx0 hx1
    have hfilter : 𝓝[Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0] x0 = 𝓝[<] x0 := by
      apply le_antisymm
      · show 𝓝 x0 ⊓ 𝓟 (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0) ≤ 𝓝 x0 ⊓ 𝓟 (Set.Iio x0)
        apply le_inf inf_le_left
        have hprle : 𝓟 (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0) ≤ 𝓟 (Set.Iio x0) := by
          rw [le_principal_iff, mem_principal]
          exact Set.inter_subset_right
        exact le_trans inf_le_right hprle
      · show 𝓝 x0 ⊓ 𝓟 (Set.Iio x0) ≤ 𝓝 x0 ⊓ 𝓟 (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0)
        apply le_inf inf_le_left
        rw [le_principal_iff]
        exact inter_mem (mem_nhdsWithin_of_mem_nhds hmem) self_mem_nhdsWithin
    show Tendsto (fun x => T x x) (𝓝[<] x0) (𝓝 (T x0 x0)) ↔
      Tendsto (fun x => T x x) (𝓝[Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0] x0) (𝓝 (T x0 x0))
    rw [hfilter]
  have hPQg : ∀ T : ℝ → ℝ → ℝ,
      ((∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → Tendsto (fun x => T x x) (𝓝[<] x) (𝓝 (T x x))) ↔
        (∀ x0 : ℝ, 0 < x0 → x0 < 1 →
          ContinuousWithinAt (fun x => T x x) (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0) x0)) := by
    intro T
    constructor
    · intro h x0 hx0 hx1
      exact (hPQ T x0 hx0 hx1).mp (h x0 ⟨hx0, hx1⟩)
    · intro h x hx
      obtain ⟨hx0, hx1⟩ := hx
      exact (hPQ T x hx0 hx1).mpr (h x hx0 hx1)
  constructor
  · intro h5
    unfold Audit.A2584.claim_5 at h5
    unfold Audit.A2584s5.claim_1
    intro T hb1 hb2 hb3 hb4 hb5 hEx
    obtain ⟨F, hFb, hFhom⟩ := hEx
    have hGen : Audit.A2584.GenPseudoHomog T F := by
      unfold Audit.A2584.GenPseudoHomog
      unfold Audit.A2584.IsTNorm
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x y hx hy
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
        exact Set.mem_Icc.mpr (hb1 x y hx0 hx1 hy0 hy1)
      · intro x y hx hy
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
        exact hb2 x y hx0 hx1 hy0 hy1
      · intro x y z hx hy hz
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
        obtain ⟨hz0, hz1⟩ := Set.mem_Icc.mp hz
        exact hb3 x y z hx0 hx1 hy0 hy1 hz0 hz1
      · intro x y z hx hy hz hyz
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
        obtain ⟨hz0, hz1⟩ := Set.mem_Icc.mp hz
        exact hb4 x y z hx0 hx1 hy0 hy1 hz0 hz1 hyz
      · intro x hx
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        exact hb5 x hx0 hx1
      · intro x y hx hy
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
        exact Set.mem_Icc.mpr (hFb x y hx0 hx1 hy0 hy1)
      · intro x y lam hx hy hlam
        obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
        obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
        obtain ⟨hl0, hl1⟩ := Set.mem_Icc.mp hlam
        exact hFhom x y lam hx0 hx1 hy0 hy1 hl0 hl1
    have hiff := h5 T F hGen
    exact (hPQg T).symm.trans hiff
  · intro h1
    unfold Audit.A2584s5.claim_1 at h1
    unfold Audit.A2584.claim_5
    intro T F hGen
    unfold Audit.A2584.GenPseudoHomog at hGen
    unfold Audit.A2584.IsTNorm at hGen
    obtain ⟨hT, hFm, hHomM⟩ := hGen
    obtain ⟨hb1m, hb2m, hb3m, hb4m, hb5m⟩ := hT
    have hb1 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ T x y ∧ T x y ≤ 1 := by
      intro x y hx0 hx1 hy0 hy1
      exact Set.mem_Icc.mp (hb1m x y (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩))
    have hb2 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → T x y = T y x := by
      intro x y hx0 hx1 hy0 hy1
      exact hb2m x y (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩)
    have hb3 : ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
        T x (T y z) = T (T x y) z := by
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      exact hb3m x y z (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩)
        (Set.mem_Icc.mpr ⟨hz0, hz1⟩)
    have hb4 : ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → y ≤ z →
        T x y ≤ T x z := by
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1 hyz
      exact hb4m x y z (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩)
        (Set.mem_Icc.mpr ⟨hz0, hz1⟩) hyz
    have hb5 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x 1 = x := by
      intro x hx0 hx1
      exact hb5m x (Set.mem_Icc.mpr ⟨hx0, hx1⟩)
    have hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ F x y ∧ F x y ≤ 1 := by
      intro x y hx0 hx1 hy0 hy1
      exact Set.mem_Icc.mp (hFm x y (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩))
    have hHom : ∀ x y l : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ l → l ≤ 1 →
        T (l * x) (l * y) = F l (T x y) := by
      intro x y l hx0 hx1 hy0 hy1 hl0 hl1
      exact hHomM x y l (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩)
        (Set.mem_Icc.mpr ⟨hl0, hl1⟩)
    have hiff := h1 T hb1 hb2 hb3 hb4 hb5 ⟨F, hFb, hHom⟩
    exact (hPQg T).trans hiff

end Sub.S2584s5
