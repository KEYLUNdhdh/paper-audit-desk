import Mathlib
import Audit.A3491
import Audit.A3491s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s5

theorem solution : Audit.A3491.claim_5 ↔ Audit.A3491s5.claim_1 := by
  classical
  have hnot5 : ¬ Audit.A3491.claim_5 := by
    intro h
    letI : Fintype (Audit.A3491.DualGroup (ZMod 2)) := Audit.A3491.dualFintype _
    have hsym : Audit.A3491.IsSymmetric (∅ : Finset (Audit.A3491.DualGroup (ZMod 2))) := by
      intro x hx
      simp at hx
    have hdim : Audit.A3491.HasGammaDim (∅ : Finset (Audit.A3491.DualGroup (ZMod 2))) Finset.univ
        (Fintype.card (Audit.A3491.DualGroup (ZMod 2))) := by
      refine ⟨?_, ?_⟩
      · refine ⟨Finset.univ, Finset.Subset.refl _, ?_, ?_⟩
        · intro k _ lam
          simp
        · simp
      · intro T _ _
        calc T.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ T)
          _ = Fintype.card (Audit.A3491.DualGroup (ZMod 2)) := Finset.card_univ
    have happ := h (ZMod 2) ∅ Finset.univ _ hsym hdim
    obtain ⟨Λ₀, Λ₁, _, hun, hcov, hlast⟩ := happ
    have h0Λ1 : (0 : Audit.A3491.DualGroup (ZMod 2)) ∈ Λ₁ := by
      by_contra hnot
      have h0un : (0 : Audit.A3491.DualGroup (ZMod 2)) ∈ Λ₀ ∪ Λ₁ := by
        rw [hun]
        exact Finset.mem_univ _
      rw [Finset.mem_union] at h0un
      cases h0un with
      | inl h0 =>
        obtain ⟨Λ, _, hcover⟩ := hcov
        obtain ⟨g₁, hg₁, -, -, -, -, -⟩ := hcover _ h0
        simp at hg₁
      | inr h0 => exact hnot h0
    have hh := hlast _ h0Λ1
    obtain ⟨hhex, -⟩ := hh
    obtain ⟨S₀, hS₀sub, -, hS₀card⟩ := hhex
    have hinsert : insert (0 : Audit.A3491.DualGroup (ZMod 2)) Finset.univ =
        (Finset.univ : Finset (Audit.A3491.DualGroup (ZMod 2))) := by simp
    rw [hinsert] at hS₀sub
    have hle : S₀.card ≤ Fintype.card (Audit.A3491.DualGroup (ZMod 2)) := by
      have hle' := Finset.card_le_card hS₀sub
      rwa [Finset.card_univ] at hle'
    omega
  have hnot1 : ¬ Audit.A3491s5.claim_1 := by
    intro h
    have hsym : ∀ γ ∈ (∅ : Finset (ZMod 2)), -γ ∈ (∅ : Finset (ZMod 2)) := by
      intro x hx
      simp at hx
    have hdim : Audit.A3491s5.hasDim2 (ZMod 2) ∅ Finset.univ (Fintype.card (ZMod 2)) := by
      refine ⟨?_, ?_⟩
      · intro D _ _
        calc D.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ D)
          _ = Fintype.card (ZMod 2) := Finset.card_univ
      · refine ⟨Finset.univ, Finset.Subset.refl _, ?_, ?_⟩
        · intro k _ lam
          simp [Audit.A3491s5.dissociated2]
        · simp
    have happ := h (ZMod 2) ∅ Finset.univ _ hsym hdim
    obtain ⟨Λ₀, Λ₁, hun, -, hcov, hlast⟩ := happ
    have h0Λ1 : (0 : ZMod 2) ∈ Λ₁ := by
      by_contra hnot
      have h0un : (0 : ZMod 2) ∈ Λ₀ ∪ Λ₁ := by
        rw [hun]
        exact Finset.mem_univ _
      rw [Finset.mem_union] at h0un
      cases h0un with
      | inl h0 =>
        obtain ⟨Λ, -, hcover⟩ := hcov
        obtain ⟨g₁, hg₁, -, -, -, -, -⟩ := hcover _ h0
        simp at hg₁
      | inr h0 => exact hnot h0
    have hh := hlast _ h0Λ1
    obtain ⟨-, D, hDsub, -, hDcard⟩ := hh
    have hinsert : insert (0 : ZMod 2) (Finset.univ : Finset (ZMod 2)) = Finset.univ := by simp
    rw [hinsert] at hDsub
    have hle : D.card ≤ Fintype.card (ZMod 2) := by
      have hle' := Finset.card_le_card hDsub
      rwa [Finset.card_univ] at hle'
    omega
  constructor
  · intro h
    exact absurd h hnot5
  · intro h
    exact absurd h hnot1

end Sub.S3491s5
