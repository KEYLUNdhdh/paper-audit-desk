import Mathlib
import Audit.A3348
import Audit.A3348s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s31

theorem solution : Audit.A3348.claim_31 ↔ Audit.A3348s31.claim_1 := by
  have hclaim1 : Audit.A3348s31.claim_1 := by
    constructor
    · intro F _ _ _ n hn
      refine ⟨Finset.univ \ {0, 1}, rfl, ?_⟩
      have h01 : (0 : F) ≠ 1 := zero_ne_one
      have hcard : (Finset.univ \ {0, 1} : Finset F).card = Fintype.card F - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair h01]
      rw [hcard]
      omega
    · intro F _ _ _ a₁ a₂ ha
      have hne : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      refine ⟨(a₂ - a₁)⁻¹, -((a₂ - a₁)⁻¹ * a₁), inv_ne_zero hne, ?_, ?_⟩
      · simp
      · have h : (a₂ - a₁)⁻¹ * a₂ + -((a₂ - a₁)⁻¹ * a₁) = (a₂ - a₁)⁻¹ * (a₂ - a₁) := by ring
        rw [h, inv_mul_cancel₀ hne]
  have hclaim31 : Audit.A3348.claim_31 := by
    intro F _ _ _ x y hxy b k _ _
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    set α : F := (y - x)⁻¹ with hαdef
    have hα : α ≠ 0 := inv_ne_zero hyx
    have hαyx : α * (y - x) = 1 := inv_mul_cancel₀ hyx
    have hyxα : (y - x) * α = 1 := by rw [mul_comm]; exact hαyx
    set β : F := -(α * x) with hβdef
    set φ : F → F := fun t => α * t + β with hφdef
    set ψ : F → F := fun u => (y - x) * u + x with hψdef
    have hφapp : ∀ t, φ t = α * t + β := fun t => rfl
    have hψapp : ∀ u, ψ u = (y - x) * u + x := fun u => rfl
    have hψφ : ∀ t, ψ (φ t) = t := by
      intro t
      rw [hφapp, hψapp]
      have e : (y - x) * (α * t + β) + x = ((y - x) * α) * (t - x) + x := by
        rw [hβdef]; ring
      rw [e, hyxα]; ring
    have hφψ : ∀ u, φ (ψ u) = u := by
      intro u
      rw [hφapp, hψapp]
      have e : α * ((y - x) * u + x) + β = (α * (y - x)) * u := by
        rw [hβdef]; ring
      rw [e, hαyx]; ring
    have hφx : φ x = 0 := by rw [hφapp, hβdef]; simp
    have hφy : φ y = 1 := by
      rw [hφapp]
      have e : α * y + β = α * (y - x) := by rw [hβdef]; ring
      rw [e, hαyx]
    have hψ0 : ψ 0 = x := by rw [hψapp]; simp
    have hψ1 : ψ 1 = y := by rw [hψapp]; ring
    have hφinj : Function.Injective φ := by
      intro a c hab
      have h := congrArg ψ hab
      rwa [hψφ, hψφ] at h
    have hψinj : Function.Injective ψ := by
      intro a c hab
      have h := congrArg φ hab
      rwa [hφψ, hφψ] at h
    have hcompψφ : ψ ∘ φ = id := funext hψφ
    have hcompφψ : φ ∘ ψ = id := funext hφψ
    unfold Audit.A3348.numS
    refine Finset.card_bij' (fun s _ => s.image φ) (fun s _ => s.image ψ) ?_ ?_ ?_ ?_
    · intro s hs
      have hs' := hs
      simp only [Audit.A3348.subsetsS, Finset.mem_filter, Finset.mem_powersetCard] at hs'
      obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hs'
      simp only [Audit.A3348.subsetsS, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        have htD := hsub ht
        simp only [Audit.A3348.fullS, Finset.mem_erase, Finset.mem_univ, and_true] at htD
        obtain ⟨hty, htx⟩ := htD
        have h0 : φ t ≠ 0 := by
          intro h; apply htx; apply hφinj; rw [h, hφx]
        have h1 : φ t ≠ 1 := by
          intro h; apply hty; apply hφinj; rw [h, hφy]
        simp only [Audit.A3348.twoS, Audit.A3348.nzS, Audit.A3348.fullS, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨h1, h0⟩
      · rw [Finset.card_image_of_injective _ hφinj, hcard]
      · have hsumimg : ∑ u ∈ s.image φ, u = α * b + (k : F) * β := by
          rw [Finset.sum_image (fun a _ c _ hab => hφinj hab)]
          simp_rw [hφapp]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, hcard, nsmul_eq_mul]
        rw [hsumimg, hβdef]
        ring
    · intro s hs
      have hs' := hs
      simp only [Audit.A3348.subsetsS, Finset.mem_filter, Finset.mem_powersetCard] at hs'
      obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hs'
      simp only [Audit.A3348.subsetsS, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        have htD := hsub ht
        simp only [Audit.A3348.twoS, Audit.A3348.nzS, Audit.A3348.fullS, Finset.mem_erase, Finset.mem_univ, and_true] at htD
        obtain ⟨ht1, ht0⟩ := htD
        have hx : ψ t ≠ x := by
          intro h; apply ht0; apply hψinj; rw [h, hψ0]
        have hy : ψ t ≠ y := by
          intro h; apply ht1; apply hψinj; rw [h, hψ1]
        simp only [Audit.A3348.fullS, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hy, hx⟩
      · rw [Finset.card_image_of_injective _ hψinj, hcard]
      · have hsumimg : ∑ u ∈ s.image ψ, u = (y - x) * (α * (b - (k : F) * x)) + (k : F) * x := by
          rw [Finset.sum_image (fun a _ c _ hab => hψinj hab)]
          simp_rw [hψapp]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, hcard, nsmul_eq_mul]
        rw [hsumimg]
        have e : (y - x) * (α * (b - (k : F) * x)) + (k : F) * x = ((y - x) * α) * (b - (k : F) * x) + (k : F) * x := by ring
        rw [e, hyxα]; ring
    · intro s _
      show (s.image φ).image ψ = s
      rw [Finset.image_image, hcompψφ, Finset.image_id]
    · intro s _
      show (s.image ψ).image φ = s
      rw [Finset.image_image, hcompφψ, Finset.image_id]
  exact ⟨fun _ => hclaim1, fun _ => hclaim31⟩

end Sub.S3348s31
