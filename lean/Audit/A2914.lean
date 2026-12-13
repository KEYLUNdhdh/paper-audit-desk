import Mathlib

set_option autoImplicit false

namespace Audit.A2914

open Filter Topology

/-- Lemma 5.2 (lem-1): right-differentiability of a supremum attained along a continuous path. -/
def claim_1 : Prop :=
  ∀ (D : Type) [MetricSpace D] (I : Set ℝ), I.OrdConnected → (∀ x ∈ I, ∃ y ∈ I, x < y) →
    ∀ (f : D → ℝ → ℝ) (u : ℝ → D) (g : D → ℝ → ℝ),
      (∀ t ∈ I, ∀ v : D, f v t ≤ f (u t) t) →
      ContinuousOn u I →
      (∀ v : D, ∀ t ∈ I, HasDerivWithinAt (f v) (g v t) I t) →
      ContinuousOn (Function.uncurry g) (Set.univ ×ˢ I) →
      ∀ t ∈ I, HasDerivWithinAt (fun s => ⨆ v : D, f v s) (g (u t) t) (Set.Ici t) t

theorem prove_claim_1 : claim_1 := by
  intro D _ I hI hopen f u g hmax hu hf hg t ht
  haveI : Nonempty D := ⟨u t⟩
  set c := g (u t) t with hc
  have hF : ∀ s ∈ I, (⨆ v : D, f v s) = f (u s) s := by
    intro s hs
    apply le_antisymm
    · exact ciSup_le (fun v => hmax s hs v)
    · exact le_ciSup (f := fun v => f v s)
        ⟨f (u s) s, by rintro _ ⟨v, rfl⟩; exact hmax s hs v⟩ (u s)
  obtain ⟨y1, hy1I, hty1⟩ := hopen t ht
  have hIcc : Set.Icc t y1 ⊆ I := hI.out ht hy1I
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hgc := hg (u t, t) ⟨Set.mem_univ _, ht⟩
  rw [Metric.continuousWithinAt_iff] at hgc
  obtain ⟨δ, hδ, hδg⟩ := hgc ε hε
  have huc := hu t ht
  rw [Metric.continuousWithinAt_iff] at huc
  obtain ⟨δ', hδ', hδu⟩ := huc δ hδ
  have hpos : 0 < min (min δ δ') (y1 - t) := lt_min (lt_min hδ hδ') (by linarith)
  have hev : ∀ᶠ y in 𝓝[Set.Ici t] t, y ∈ Set.Ici t ∧ dist y t < min (min δ δ') (y1 - t) := by
    have h1 : ∀ᶠ y in 𝓝[Set.Ici t] t, y ∈ Set.Ici t := self_mem_nhdsWithin
    have h2 : ∀ᶠ y in 𝓝[Set.Ici t] t, dist y t < min (min δ δ') (y1 - t) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hpos)
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  filter_upwards [hev] with y hy
  obtain ⟨hyt, hyd⟩ := hy
  have hyt' : t ≤ y := hyt
  have hdy : dist y t = y - t := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  rw [hdy] at hyd
  have hyδ : y - t < δ := lt_of_lt_of_le hyd ((min_le_left _ _).trans (min_le_left _ _))
  have hyδ' : y - t < δ' := lt_of_lt_of_le hyd ((min_le_left _ _).trans (min_le_right _ _))
  have hyy1 : y - t < y1 - t := lt_of_lt_of_le hyd (min_le_right _ _)
  have hyI : y ∈ Set.Icc t y1 := ⟨hyt', by linarith⟩
  have hsub : Set.Icc t y ⊆ I := fun s hs => hIcc ⟨hs.1, hs.2.trans hyI.2⟩
  have key : ∀ v : D, dist v (u t) < δ → |(f v y - f v t) - (y - t) * c| ≤ ε * |y - t| := by
    intro v hv
    have hφ : ∀ s ∈ Set.Icc t y,
        HasDerivWithinAt (fun s => f v s - s * c) (g v s - c) (Set.Icc t y) s := by
      intro s hs
      have h1 := (hf v s (hsub hs)).mono hsub
      have h2 : HasDerivWithinAt (fun s : ℝ => s * c) c (Set.Icc t y) s := by
        simpa using (hasDerivWithinAt_id s (Set.Icc t y)).mul_const c
      exact h1.sub h2
    have hbound : ∀ s ∈ Set.Icc t y, ‖g v s - c‖ ≤ ε := by
      intro s hs
      have hd : dist (v, s) (u t, t) < δ := by
        rw [Prod.dist_eq]
        refine max_lt hv ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]
      have h3 := hδg ⟨Set.mem_univ _, hsub hs⟩ hd
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact le_of_lt h3
    have hmvt := (convex_Icc t y).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound
      ⟨le_refl t, hyt'⟩ ⟨hyt', le_refl y⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have heq : (f v y - y * c) - (f v t - t * c) = (f v y - f v t) - (y - t) * c := by ring
    rw [heq] at hmvt
    exact hmvt
  have hyIy : y ∈ I := hIcc hyI
  rw [hF y hyIy, hF t ht, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlow := key (u t) (by rw [dist_self]; exact hδ)
  have hup := key (u y) (hδu hyIy (by rw [hdy]; exact hyδ'))
  have m1 := hmax y hyIy (u t)
  have m2 := hmax t ht (u y)
  rw [abs_le] at hlow hup ⊢
  constructor <;> linarith [hlow.1, hlow.2, hup.1, hup.2]

end Audit.A2914
