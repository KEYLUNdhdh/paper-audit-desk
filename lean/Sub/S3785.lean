import Mathlib
import Audit.A3782

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3785

open Audit.A3782

theorem refute_claim_8 : ¬ Audit.A3782.claim_8 := by
  intro H
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 6
  let E := GaloisField 2 3
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  letI : Fintype E := Fintype.ofFinite E
  have hF : Fintype.card F = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 6 (by norm_num)
  have hE : Nat.card E = 2 ^ 3 := GaloisField.card 2 3 (by norm_num)
  have hdvd : Module.finrank (ZMod 2) E ∣ Module.finrank (ZMod 2) F := by
    rw [GaloisField.finrank 2 (by norm_num : (3 : ℕ) ≠ 0),
      GaloisField.finrank 2 (by norm_num : (6 : ℕ) ≠ 0)]
    norm_num
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let K : Subfield F := φ.toRingHom.fieldRange
  have hK : Nat.card K = 2 ^ 3 := by
    rw [← hE]
    exact (Nat.card_congr (Equiv.ofInjective φ φ.toRingHom.injective)).symm
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ 3 := by rw [← Nat.card_eq_fintype_card, hK]
  obtain ⟨η, hηK⟩ : ∃ η : F, η ∉ K := by
    by_contra hall
    push_neg at hall
    have hle : Nat.card F ≤ Nat.card K :=
      Nat.card_le_card_of_surjective (fun x : K => (x : F)) (fun y => ⟨⟨y, hall y⟩, rfl⟩)
    rw [hK, Nat.card_eq_fintype_card, hF] at hle
    norm_num at hle
  have hη0 : η ≠ 0 := fun h => hηK (h ▸ K.zero_mem)
  let e : K ≃ Fin (2 ^ 3) := Fintype.equivFinOfCardEq hKc
  let α : Fin (2 ^ 3) → F := fun i => ((e.symm i : K) : F)
  have hα : Function.Injective α := fun i j h => e.symm.injective (Subtype.ext h)
  have hαr : Set.range α = (K : Set F) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [α]⟩
  have hsumK : ∀ x : K, ∑ y : K, ((x - y)⁻¹) ^ (2 ^ (6 - 1)) = 0 := by
    intro x
    have h1 : ∑ y : K, ((x - y)⁻¹) ^ (2 ^ (6 - 1)) = ∑ y : K, (y⁻¹) ^ (2 ^ (6 - 1)) :=
      Equiv.sum_comp (Equiv.subLeft x) (fun y : K => (y⁻¹) ^ (2 ^ (6 - 1)))
    have h2 : ∑ y : K, (y⁻¹) ^ (2 ^ (6 - 1)) = ∑ y : K, y ^ (2 ^ (6 - 1)) :=
      Equiv.sum_comp (Equiv.inv K) (fun y : K => y ^ (2 ^ (6 - 1)))
    rw [h1, h2]
    have hp : ∀ y : K, y ^ (2 ^ (6 - 1)) = y ^ 4 := by
      intro y
      have h8 : y ^ 8 = y := by
        have := FiniteField.pow_card y
        rwa [hKc] at this
      calc y ^ (2 ^ (6 - 1)) = (y ^ 8) ^ 4 := by rw [← pow_mul]; norm_num
        _ = y ^ 4 := by rw [h8]
    simp only [hp]
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by rw [hKc]; norm_num)
  have hv : ∀ i : Fin (2 ^ 3),
      (∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (6 - 1))) = 0 := by
    intro i
    rw [Finset.sum_erase _ (by simp)]
    have hc : ∀ j : Fin (2 ^ 3), ((α i - α j)⁻¹) ^ (2 ^ (6 - 1)) =
        ((((e.symm i - e.symm j)⁻¹) ^ (2 ^ (6 - 1)) : K) : F) := by
      intro j
      simp [α]
    simp only [hc]
    have hz : (∑ j : Fin (2 ^ 3), ((e.symm i - e.symm j)⁻¹) ^ (2 ^ (6 - 1))) = 0 := by
      rw [Equiv.sum_comp e.symm (fun y : K => ((e.symm i - y)⁻¹) ^ (2 ^ (6 - 1)))]
      exact hsumK _
    have hz' := congrArg (fun z : K => (z : F)) hz
    simp only [Subfield.coe_zero] at hz'
    rw [← hz']
    exact (map_sum K.subtype (fun j => ((e.symm i - e.symm j)⁻¹) ^ (2 ^ (6 - 1))) Finset.univ).symm
  obtain ⟨hSD, -⟩ := H 1 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨2, rfl⟩ (by norm_num) F hF K hK α hα hαr η hη0 hηK
  let c : Fin (2 ^ 3) → F := Pi.single 0 1
  have hcd : c ∈ dualCode (tgrsCode (2 ^ (3 - 1)) α
      (fun i => ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (6 - 1))) 1
      (2 ^ (3 - 1) - 1) η) := by
    intro x hx
    obtain ⟨a, rfl⟩ := hx
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * ((∑ k ∈ Finset.univ.erase j, ((α j - α k)⁻¹) ^ (2 ^ (6 - 1))) * _) = 0
    rw [hv j, zero_mul, mul_zero]
  rw [← hSD] at hcd
  obtain ⟨a, ha⟩ := hcd
  have h0 := congr_fun ha 0
  change (∑ k ∈ Finset.univ.erase 0, ((α 0 - α k)⁻¹) ^ (2 ^ (6 - 1))) * _ = c 0 at h0
  rw [hv 0, zero_mul] at h0
  simp [c] at h0

end Sub.S3785
