import Mathlib
import Audit.A3069
import Audit.A3069s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3069s4

theorem solution : Audit.A3069.claim_4 ↔ Audit.A3069s4.claim_1 := by
  have bridge : ∀ {X Y : Type} [Fintype X] [Fintype Y] (μ : X → ℝ) (ν : X → Y → ℝ),
      (∀ x, μ x ≠ 0 → ∑ y, ν x y = 1) →
      Audit.A3069s4.finMI (fun x y => μ x * ν x y) = Audit.A3069.mutualInfoPMF μ ν := by
    intro X Y _ _ μ ν hν
    unfold Audit.A3069s4.finMI Audit.A3069.mutualInfoPMF
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    show μ x * ν x y * Real.logb 2 (μ x * ν x y / ((∑ y', μ x * ν x y') * (∑ x', μ x' * ν x' y))) =
      μ x * ν x y * Real.logb 2 (μ x * ν x y / (μ x * (∑ x', μ x' * ν x' y)))
    by_cases hx : μ x = 0
    · simp [hx]
    · have hrow : (∑ y', μ x * ν x y') = μ x := by
        rw [← Finset.mul_sum, hν x hx, mul_one]
      rw [hrow]
  constructor
  · intro h
    intro X Y _ _ μ μ₁ μ₂ ν ν₁ ν₂ hμ hμ₁ hμ₂ hν hν₁ hν₂ t ht0 ht1
    obtain ⟨hμnn, hμsum⟩ := hμ
    obtain ⟨hμ₁nn, hμ₁sum⟩ := hμ₁
    obtain ⟨hμ₂nn, hμ₂sum⟩ := hμ₂
    obtain ⟨hfirst, hsecond⟩ := h (X := X) (Y := Y) t ht0 ht1
    have hνnn : ∀ x y, 0 ≤ ν x y := fun x y => (hν x).1 y
    have hνsum : ∀ x, ∑ y, ν x y = 1 := fun x => (hν x).2
    have hν₁nn : ∀ x y, 0 ≤ ν₁ x y := fun x y => (hν₁ x).1 y
    have hν₁sum : ∀ x, ∑ y, ν₁ x y = 1 := fun x => (hν₁ x).2
    have hν₂nn : ∀ x y, 0 ≤ ν₂ x y := fun x y => (hν₂ x).1 y
    have hν₂sum : ∀ x, ∑ y, ν₂ x y = 1 := fun x => (hν₂ x).2
    have hmixrow : ∀ x, μ x ≠ 0 → ∑ y, ((1 - t) * ν₁ x y + t * ν₂ x y) = 1 := by
      intro x _
      have e1 : ∑ y, (1 - t) * ν₁ x y = 1 - t := by
        rw [← Finset.mul_sum, hν₁sum x, mul_one]
      have e2 : ∑ y, t * ν₂ x y = t := by
        rw [← Finset.mul_sum, hν₂sum x, mul_one]
      rw [Finset.sum_add_distrib, e1, e2]
      ring
    have eμ₁ : Audit.A3069s4.finMI (fun x y => μ₁ x * ν x y) =
        Audit.A3069.mutualInfoPMF μ₁ ν :=
      bridge μ₁ ν (fun x _ => hνsum x)
    have eμ₂ : Audit.A3069s4.finMI (fun x y => μ₂ x * ν x y) =
        Audit.A3069.mutualInfoPMF μ₂ ν :=
      bridge μ₂ ν (fun x _ => hνsum x)
    have emixμ : Audit.A3069s4.finMI (fun x y => ((1 - t) * μ₁ x + t * μ₂ x) * ν x y) =
        Audit.A3069.mutualInfoPMF (fun x => (1 - t) * μ₁ x + t * μ₂ x) ν :=
      bridge (fun x => (1 - t) * μ₁ x + t * μ₂ x) ν (fun x _ => hνsum x)
    have e₁ : Audit.A3069s4.finMI (fun x y => μ x * ν₁ x y) =
        Audit.A3069.mutualInfoPMF μ ν₁ :=
      bridge μ ν₁ (fun x _ => hν₁sum x)
    have e₂ : Audit.A3069s4.finMI (fun x y => μ x * ν₂ x y) =
        Audit.A3069.mutualInfoPMF μ ν₂ :=
      bridge μ ν₂ (fun x _ => hν₂sum x)
    have emixν : Audit.A3069s4.finMI (fun x y => μ x * ((1 - t) * ν₁ x y + t * ν₂ x y)) =
        Audit.A3069.mutualInfoPMF μ (fun x y => (1 - t) * ν₁ x y + t * ν₂ x y) :=
      bridge μ (fun x y => (1 - t) * ν₁ x y + t * ν₂ x y) hmixrow
    have res1 := hfirst μ₁ μ₂ ν hμ₁nn hμ₁sum hμ₂nn hμ₂sum
      (fun x => ⟨hνnn x, hνsum x⟩)
    have res2 := hsecond μ ν₁ ν₂ hμnn hμsum
      (fun x _ => ⟨hν₁nn x, hν₁sum x⟩) (fun x _ => ⟨hν₂nn x, hν₂sum x⟩)
    constructor
    · simp only [eμ₁, eμ₂, emixμ]
      exact res1
    · simp only [e₁, e₂, emixν]
      exact res2
  · intro h
    intro X Y _ _ t ht0 ht1
    constructor
    · intro μ₁ μ₂ ν hμ₁nn hμ₁sum hμ₂nn hμ₂sum hν
      have hνnn : ∀ x y, 0 ≤ ν x y := fun x y => (hν x).1 y
      have hνsum : ∀ x, ∑ y, ν x y = 1 := fun x => (hν x).2
      have hμ₁d : Audit.A3069s4.isDist μ₁ := ⟨hμ₁nn, hμ₁sum⟩
      have hμ₂d : Audit.A3069s4.isDist μ₂ := ⟨hμ₂nn, hμ₂sum⟩
      have hνd : ∀ x, Audit.A3069s4.isDist (ν x) := fun x => ⟨hνnn x, hνsum x⟩
      obtain ⟨res1, _⟩ := h X Y μ₁ μ₁ μ₂ ν ν ν hμ₁d hμ₁d hμ₂d hνd hνd hνd t ht0 ht1
      have eμ₁ : Audit.A3069s4.finMI (fun x y => μ₁ x * ν x y) =
          Audit.A3069.mutualInfoPMF μ₁ ν :=
        bridge μ₁ ν (fun x _ => hνsum x)
      have eμ₂ : Audit.A3069s4.finMI (fun x y => μ₂ x * ν x y) =
          Audit.A3069.mutualInfoPMF μ₂ ν :=
        bridge μ₂ ν (fun x _ => hνsum x)
      have emixμ : Audit.A3069s4.finMI (fun x y => ((1 - t) * μ₁ x + t * μ₂ x) * ν x y) =
          Audit.A3069.mutualInfoPMF (fun x => (1 - t) * μ₁ x + t * μ₂ x) ν :=
        bridge (fun x => (1 - t) * μ₁ x + t * μ₂ x) ν (fun x _ => hνsum x)
      simp only [eμ₁, eμ₂, emixμ] at res1
      exact res1
    · intro μ ν₁ ν₂ hμnn hμsum hν₁c hν₂c
      have hμd : Audit.A3069s4.isDist μ := ⟨hμnn, hμsum⟩
      have hx0ex : ∃ x, μ x ≠ 0 := by
        by_contra hc
        push_neg at hc
        have hz : (∑ x, μ x) = 0 := by simp [hc]
        rw [hμsum] at hz
        norm_num at hz
      obtain ⟨x0, hx0⟩ := hx0ex
      set ν₁e : X → Y → ℝ := fun x y => if μ x ≠ 0 then ν₁ x y else ν₁ x0 y with hν₁e
      set ν₂e : X → Y → ℝ := fun x y => if μ x ≠ 0 then ν₂ x y else ν₂ x0 y with hν₂e
      have hν₁e_eq : ∀ x, μ x ≠ 0 → ν₁e x = ν₁ x := by
        intro x hx
        funext y
        simp [hν₁e, hx]
      have hν₂e_eq : ∀ x, μ x ≠ 0 → ν₂e x = ν₂ x := by
        intro x hx
        funext y
        simp [hν₂e, hx]
      have hν₁e_dist : ∀ x, Audit.A3069s4.isDist (ν₁e x) := by
        intro x
        by_cases hx : μ x ≠ 0
        · rw [hν₁e_eq x hx]
          exact hν₁c x hx
        · have heq : ν₁e x = ν₁ x0 := by
            funext y
            simp [hν₁e, hx]
          rw [heq]
          exact hν₁c x0 hx0
      have hν₂e_dist : ∀ x, Audit.A3069s4.isDist (ν₂e x) := by
        intro x
        by_cases hx : μ x ≠ 0
        · rw [hν₂e_eq x hx]
          exact hν₂c x hx
        · have heq : ν₂e x = ν₂ x0 := by
            funext y
            simp [hν₂e, hx]
          rw [heq]
          exact hν₂c x0 hx0
      obtain ⟨_, res2⟩ := h X Y μ μ μ ν₁e ν₁e ν₂e hμd hμd hμd hν₁e_dist hν₁e_dist hν₂e_dist t ht0 ht1
      have joint₁ : (fun x y => μ x * ν₁e x y) = (fun x y => μ x * ν₁ x y) := by
        funext x y
        by_cases hx : μ x = 0
        · simp [hx]
        · have hy : ν₁e x y = ν₁ x y := by simp [hν₁e, hx]
          rw [hy]
      have joint₂ : (fun x y => μ x * ν₂e x y) = (fun x y => μ x * ν₂ x y) := by
        funext x y
        by_cases hx : μ x = 0
        · simp [hx]
        · have hy : ν₂e x y = ν₂ x y := by simp [hν₂e, hx]
          rw [hy]
      have jointmix : (fun x y => μ x * ((1 - t) * ν₁e x y + t * ν₂e x y)) =
          (fun x y => μ x * ((1 - t) * ν₁ x y + t * ν₂ x y)) := by
        funext x y
        by_cases hx : μ x = 0
        · simp [hx]
        · have hy₁ : ν₁e x y = ν₁ x y := by simp [hν₁e, hx]
          have hy₂ : ν₂e x y = ν₂ x y := by simp [hν₂e, hx]
          rw [hy₁, hy₂]
      have hmixrow : ∀ x, μ x ≠ 0 → ∑ y, ((1 - t) * ν₁ x y + t * ν₂ x y) = 1 := by
        intro x hx
        have h1 : ∑ y, ν₁ x y = 1 := (hν₁c x hx).2
        have h2 : ∑ y, ν₂ x y = 1 := (hν₂c x hx).2
        have e1 : ∑ y, (1 - t) * ν₁ x y = 1 - t := by
          rw [← Finset.mul_sum, h1, mul_one]
        have e2 : ∑ y, t * ν₂ x y = t := by
          rw [← Finset.mul_sum, h2, mul_one]
        rw [Finset.sum_add_distrib, e1, e2]
        ring
      have e₁ : Audit.A3069s4.finMI (fun x y => μ x * ν₁ x y) =
          Audit.A3069.mutualInfoPMF μ ν₁ :=
        bridge μ ν₁ (fun x hx => (hν₁c x hx).2)
      have e₂ : Audit.A3069s4.finMI (fun x y => μ x * ν₂ x y) =
          Audit.A3069.mutualInfoPMF μ ν₂ :=
        bridge μ ν₂ (fun x hx => (hν₂c x hx).2)
      have emixν : Audit.A3069s4.finMI (fun x y => μ x * ((1 - t) * ν₁ x y + t * ν₂ x y)) =
          Audit.A3069.mutualInfoPMF μ (fun x y => (1 - t) * ν₁ x y + t * ν₂ x y) :=
        bridge μ (fun x y => (1 - t) * ν₁ x y + t * ν₂ x y) hmixrow
      rw [jointmix, joint₁, joint₂] at res2
      simp only [e₁, e₂, emixν] at res2
      exact res2

end Sub.S3069s4
