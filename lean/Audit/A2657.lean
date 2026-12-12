import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2657

open Classical

private lemma kst_one_side {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (P : Finset α) (L : Finset β) (I : Finset (α × β))
    (hI : ∀ x ∈ I, x.1 ∈ P ∧ x.2 ∈ L)
    (hiii : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
      ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ) ≤ C₀) :
    (I.card : ℝ) ≤ C₀ ^ ((1 : ℝ) / 2) * (P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) + (L.card : ℝ) := by
  have hI_sub : I ⊆ P ×ˢ L := by
    intro x hx
    exact Finset.mem_product.mpr (hI x hx)
  have hsum_deg : ∑ ℓ ∈ L, ((P.filter (fun p => (p, ℓ) ∈ I)).card : ℝ) = (I.card : ℝ) := by
    have hnat : ∑ ℓ ∈ L, (P.filter (fun p => (p, ℓ) ∈ I)).card = I.card := by
      have h1 : ∑ ℓ ∈ L, (P.filter (fun p => (p, ℓ) ∈ I)).card =
          ∑ ℓ ∈ L, ∑ p ∈ P, (if (p, ℓ) ∈ I then 1 else 0) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have h2 : ∑ p ∈ P, ∑ ℓ ∈ L, (if (p, ℓ) ∈ I then 1 else 0) =
          ∑ x ∈ P ×ˢ L, (if x ∈ I then 1 else 0) := by
        rw [Finset.sum_product]
      rw [h2, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hI_sub]
    exact_mod_cast hnat
  have hsum_sq :
      ∑ ℓ ∈ L, (((P.filter (fun p => (p, ℓ) ∈ I)).card : ℝ) ^ 2) ≤
        C₀ * (P.card : ℝ) ^ 2 + (I.card : ℝ) := by
    have hnat_sq :
        ∑ ℓ ∈ L, ((P.filter (fun p => (p, ℓ) ∈ I)).card : ℝ) ^ 2 =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ) := by
      have hLHS :
          ∀ ℓ ∈ L, ((P.filter (fun p => (p, ℓ) ∈ I)).card : ℝ) ^ 2 =
            ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I then (1 : ℝ) else 0) := by
        intro ℓ _
        rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases h1 : (p₁, ℓ) ∈ I <;> by_cases h2 : (p₂, ℓ) ∈ I <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hLHS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h12 : (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I <;> simp [h12]
    rw [hnat_sq]
    have hsplit :
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ) =
          (∑ p₁ ∈ P, ∑ p₂ ∈ P,
            if p₁ = p₂ then 0 else ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ)) +
          (∑ p₁ ∈ P, ((L.filter (fun ℓ => (p₁, ℓ) ∈ I)).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      have hinner :
          ∑ p₂ ∈ P, ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ) =
            (∑ p₂ ∈ P, if p₁ = p₂ then 0 else ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ)) +
            (∑ p₂ ∈ P, if p₁ = p₂ then ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases hEq : p₁ = p₂ <;> simp [hEq]
      rw [hinner]
      congr 1
      rw [Finset.sum_ite_eq P p₁]
      simp [hp₁]
    rw [hsplit]
    have hdiag : ∑ p₁ ∈ P, ((L.filter (fun ℓ => (p₁, ℓ) ∈ I)).card : ℝ) = (I.card : ℝ) := by
      have hnat : ∑ p₁ ∈ P, (L.filter (fun ℓ => (p₁, ℓ) ∈ I)).card = I.card := by
        have h1 : ∑ p₁ ∈ P, (L.filter (fun ℓ => (p₁, ℓ) ∈ I)).card =
            ∑ p₁ ∈ P, ∑ ℓ ∈ L, (if (p₁, ℓ) ∈ I then 1 else 0) := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.card_filter]
        have h2 : ∑ p₁ ∈ P, ∑ ℓ ∈ L, (if (p₁, ℓ) ∈ I then 1 else 0) =
            ∑ x ∈ P ×ˢ L, (if x ∈ I then 1 else 0) := by
          rw [Finset.sum_product]
        rw [h1, h2, ← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hI_sub]
      exact_mod_cast hnat
    have hoff :
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            (if p₁ = p₂ then 0 else ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ)) ≤
          C₀ * (P.card : ℝ) ^ 2 := by
      calc
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            (if p₁ = p₂ then 0 else ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ))
            ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P, C₀ := by
              refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
              by_cases hEq : p₁ = p₂
              · simp [hEq, hC₀]
              · simp [hEq, hiii p₁ hp₁ p₂ hp₂ hEq]
        _ = C₀ * (P.card : ℝ) ^ 2 := by
              simp [sq, mul_comm, mul_left_comm]
    linarith
  have hcs :
      (I.card : ℝ) ^ 2 ≤
        (L.card : ℝ) * ∑ ℓ ∈ L, (((P.filter (fun p => (p, ℓ) ∈ I)).card : ℝ) ^ 2) := by
    rw [← hsum_deg]
    exact sq_sum_le_card_mul_sum_sq
  have hquad : (I.card : ℝ) ^ 2 ≤ (L.card : ℝ) * (C₀ * (P.card : ℝ) ^ 2 + (I.card : ℝ)) := by
    have hLnn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq hLnn)
  rw [← Real.sqrt_eq_rpow C₀, ← Real.sqrt_eq_rpow (L.card : ℝ)]
  set x : ℝ := (I.card : ℝ)
  set p : ℝ := (P.card : ℝ)
  set l : ℝ := (L.card : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hsqc : Real.sqrt C₀ ^ 2 = C₀ := Real.sq_sqrt hC₀
  have hsql : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl
  have hsc : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg _
  have hsl : 0 ≤ Real.sqrt l := Real.sqrt_nonneg _
  have hsq_le : (x - l / 2) ^ 2 ≤ (l / 2 + Real.sqrt C₀ * p * Real.sqrt l) ^ 2 := by
    have hexp :
        (l / 2 + Real.sqrt C₀ * p * Real.sqrt l) ^ 2 =
          l ^ 2 / 4 + l * Real.sqrt C₀ * p * Real.sqrt l + C₀ * p ^ 2 * l := by
      calc
        (l / 2 + Real.sqrt C₀ * p * Real.sqrt l) ^ 2
            = l ^ 2 / 4 + l * Real.sqrt C₀ * p * Real.sqrt l +
                (Real.sqrt C₀ ^ 2) * p ^ 2 * (Real.sqrt l ^ 2) := by ring
        _ = l ^ 2 / 4 + l * Real.sqrt C₀ * p * Real.sqrt l + C₀ * p ^ 2 * l := by
              rw [hsqc, hsql]
    have hcross : 0 ≤ l * Real.sqrt C₀ * p * Real.sqrt l := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ l / 2 + Real.sqrt C₀ * p * Real.sqrt l := by positivity
  have hstep : x - l / 2 ≤ l / 2 + Real.sqrt C₀ * p * Real.sqrt l := by
    nlinarith [sq_nonneg ((x - l / 2) - (l / 2 + Real.sqrt C₀ * p * Real.sqrt l))]
  linarith

def claim_1 : Prop :=
  ∀ (d : ℕ) (C₀ : ℝ), 1 ≤ C₀ →
    ∀ (P : Finset (Fin d → ℝ)) (L : Finset (Set (Fin d → ℝ)))
      (I : Finset ((Fin d → ℝ) × Set (Fin d → ℝ))),
      (∀ x ∈ I, x.1 ∈ P ∧ x.2 ∈ L ∧ x.1 ∈ x.2) →
      (∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ →
        ((P.filter (fun p => (p, ℓ₁) ∈ I ∧ (p, ℓ₂) ∈ I)).card : ℝ) ≤ C₀) →
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
        ((L.filter (fun ℓ => (p₁, ℓ) ∈ I ∧ (p₂, ℓ) ∈ I)).card : ℝ) ≤ C₀) →
      ((I.card : ℝ) ≤ C₀ ^ ((1 : ℝ) / 2) * (P.card : ℝ) * (L.card : ℝ) ^ ((1 : ℝ) / 2) + (L.card : ℝ)) ∧
      ((I.card : ℝ) ≤ C₀ ^ ((1 : ℝ) / 2) * (L.card : ℝ) * (P.card : ℝ) ^ ((1 : ℝ) / 2) + (P.card : ℝ))

theorem prove_claim_1 : claim_1 := by
  intro d C₀ hC₀ P L I hI hii hiii
  have hC₀_nn : 0 ≤ C₀ := by linarith
  refine ⟨?_, ?_⟩
  · exact kst_one_side C₀ hC₀_nn P L I (fun x hx => ⟨(hI x hx).1, (hI x hx).2.1⟩) hiii
  · let I' : Finset (Set (Fin d → ℝ) × (Fin d → ℝ)) := I.image Prod.swap
    have hcard : I'.card = I.card := Finset.card_image_of_injective I Prod.swap_injective
    have hmem : ∀ p ℓ, (ℓ, p) ∈ I' ↔ (p, ℓ) ∈ I := by
      intro p ℓ
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨⟨p', ℓ'⟩, hx, heq⟩
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hx
      · intro h
        exact Finset.mem_image.mpr ⟨(p, ℓ), h, rfl⟩
    have hI' : ∀ y ∈ I', y.1 ∈ L ∧ y.2 ∈ P := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨(hI x hx).2.1, (hI x hx).1⟩
    have hii' : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ →
        ((P.filter (fun p => (ℓ₁, p) ∈ I' ∧ (ℓ₂, p) ∈ I')).card : ℝ) ≤ C₀ := by
      intro ℓ₁ h1 ℓ₂ h2 hne
      have heq : P.filter (fun p => (ℓ₁, p) ∈ I' ∧ (ℓ₂, p) ∈ I') =
          P.filter (fun p => (p, ℓ₁) ∈ I ∧ (p, ℓ₂) ∈ I) := by
        refine Finset.filter_congr fun p _ => ?_
        rw [hmem p ℓ₁, hmem p ℓ₂]
      rw [heq]
      exact hii ℓ₁ h1 ℓ₂ h2 hne
    have hres := kst_one_side C₀ hC₀_nn L P I' hI' hii'
    rwa [hcard] at hres

end Audit.A2657
