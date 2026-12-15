import Audit.A1983
import Audit.A1983s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4003

open Audit.A1983 Audit.A1983s3
open scoped Classical
open Finset SimpleGraph Matrix

theorem pairs_count (t : ℕ) :
    (((Icc 1 t) ×ˢ (Icc 1 t)).filter (fun z => z.1 < z.2)).card = t.choose 2 := by
  rw [card_filter, sum_product, sum_comm]
  trans ∑ j ∈ Icc 1 t, (j-1)
  · refine sum_congr rfl fun j hj => ?_
    change (∑ i ∈ Icc 1 t, if i < j then 1 else 0) = _
    rw [← card_filter]
    have he : (Icc 1 t).filter (fun i => i < j) = Ico 1 j := by
      simp only [mem_Icc] at hj
      ext i
      simp only [mem_filter, mem_Icc, mem_Ico]
      omega
    rw [he, Nat.card_Ico]
  · induction t with
    | zero => simp
    | succ t h =>
      rw [sum_Icc_succ_top (by omega), h, Nat.choose_succ_succ t 1, Nat.choose_one_right]
      exact (congrArg (fun y => t.choose 2 + y) (Nat.add_sub_cancel t 1)).trans (Nat.add_comm ..)

theorem div_data {n l : ℕ} (hl : 7 ≤ l) (_hn : 2*l ≤ n-1) :
    let k := l-3
    let s := (n-2)%k
    let f := (n-2)/k
    let t := branchNum n l
    s < k ∧ f*k+s = n-2 ∧ t = if s = 0 then f else f+1 := by
  dsimp only
  let k := l-3
  have hk : 0 < k := by unfold k; omega
  have hs := Nat.mod_lt (n-2) hk
  have he := Nat.div_add_mod (n-2) k
  rw [Nat.mul_comm] at he
  refine ⟨hs, he, ?_⟩
  change ((n-2)+k-1)/k = if (n-2)%k = 0 then (n-2)/k else (n-2)/k+1
  split <;> apply Nat.div_eq_of_lt_le <;> (try simp only [Nat.add_mul, Nat.one_mul]) <;> omega

theorem rails_count {n l : ℕ} (hl : 7 ≤ l) (hn : 2*l ≤ n-1) :
    (railEdges n l).card = n-2 + branchNum n l := by
  let k := l-3
  let s := (n-2)%k
  let f := (n-2)/k
  obtain ⟨hs, he, ht⟩ := div_data hl hn
  rw [railEdges, card_sigma]
  simp only [Nat.card_Icc, Nat.sub_zero, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    Nat.add_sub_cancel]
  suffices ∑ i ∈ Icc 1 (branchNum n l), branchLength n l i = n-2 by rw [this]
  change s < k at hs
  change f*k+s = n-2 at he
  change branchNum n l = (if s = 0 then f else f+1) at ht
  simp only [branchLength, ht]
  by_cases h : s = 0
  · simp only [show (n-2)%(l-3) = 0 from h, h, ite_true, ne_eq, not_true, and_false,
      ite_false, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    exact (Nat.add_zero (f*k)).symm.trans (h ▸ he)
  · simp only [h, ite_false, ne_eq, show ¬(n-2)%(l-3) = 0 from h, not_false_eq_true, and_true]
    rw [sum_Icc_succ_top (Nat.succ_pos f), ite_eq_left rfl]
    have hprev : ∀ i ∈ Icc 1 f, (if i = f+1 then s else k) = k := by
      intro i hi
      exact ite_eq_right (by have := (mem_Icc.mp hi).2; omega)
    rw [sum_const_nat hprev, Nat.card_Icc]
    simpa only [Nat.add_sub_cancel] using he

theorem split_sum {k s : ℕ} (hs : s < k) (x y : ℕ) :
    (∑ j ∈ Icc 1 k, if j ≤ s then x else y) = x*s + y*(k-s) := by
  have h₁ : (Icc 1 k).filter (fun j => j ≤ s) = Icc 1 s := by
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  have h₂ : (Icc 1 k).filter (fun j => ¬j ≤ s) = Ioc s k := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [← sum_filter_add_sum_filter_not _ (fun j => j ≤ s), h₁, h₂]
  have h₃ : ∀ j ∈ Icc 1 s, (if j ≤ s then x else y) = x :=
    fun _ hj => ite_eq_left (mem_Icc.mp hj).2
  have h₄ : ∀ j ∈ Ioc s k, (if j ≤ s then x else y) = y :=
    fun _ hj => ite_eq_right (not_le.mpr (mem_Ioc.mp hj).1)
  rw [sum_const_nat h₃, sum_const_nat h₄, Nat.card_Icc, Nat.card_Ioc, Nat.add_sub_cancel,
    Nat.mul_comm s, Nat.mul_comm (k-s)]

theorem crosses_count {n l : ℕ} (hl : 7 ≤ l) (hn : 2*l ≤ n-1) :
    let k := l-3
    let s := (n-2)%k
    let f := (n-2)/k
    let t := branchNum n l
    (crossEdges n l).card = t.choose 2 * s + f.choose 2 * (k-s) := by
  let k := l-3
  let s := (n-2)%k
  let f := (n-2)/k
  let t := branchNum n l
  obtain ⟨hs, he, ht⟩ := div_data hl hn
  change s < k at hs
  change t = (if s = 0 then f else f+1) at ht
  change (crossEdges n l).card = t.choose 2 * s + f.choose 2 * (k-s)
  rw [crossEdges, card_sigma, ← split_sum hs]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := (mem_Icc.mp hj).2
  rw [← pairs_count t, ← pairs_count f, ← apply_ite Finset.card]
  apply congrArg Finset.card
  ext z
  rcases z with ⟨i, b⟩
  change ((i,b) ∈ ((Icc 1 t) ×ˢ (Icc 1 t)).filter (fun z =>
    z.1 < z.2 ∧ j ≤ branchLength n l z.1 ∧ j ≤ branchLength n l z.2)) ↔ _
  have hlen (i : ℕ) : branchLength n l i = if i = t ∧ s ≠ 0 then s else k := rfl
  split <;> simp only [mem_filter, mem_product, mem_Icc, hlen] <;>
    split_ifs at * <;> omega

theorem printed_gap {n l : ℕ} (hl : 7 ≤ l) (hn : 2*l ≤ n-1) :
    displayedCount n l =
      (1 + (railEdges n l).card + (crossEdges n l).card) + 1 +
        2 * Nat.choose ((n-2)/(l-3)) 2 := by
  rw [rails_count hl hn, crosses_count hl hn]
  unfold displayedCount
  dsimp only
  obtain ⟨hs, he, _⟩ := div_data hl hn
  have h₁ : (n-2) - ((n-2)/(l-3))*(l-3) = (n-2)%(l-3) := by omega
  have h₂ : (l+1+((n-2)/(l-3))*(l-3))-n = ((l-3)-(n-2)%(l-3))+2 := by omega
  rw [h₁, h₂, Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_comm _ 2]
  omega

theorem sixteen_counts :
    1 + (railEdges 16 7).card + (crossEdges 16 7).card = countExistingEdges ∧
    displayedCount 16 7 = countPrintedEdges ∧
    countExistingEdges = 37 ∧ countPrintedEdges = 44 := by
  decide

theorem complete_tracks :
    1 + (railEdges 18 7).card + (crossEdges 18 7).card = 45 ∧
      displayedCount 18 7 = 58 := by
  decide

theorem solution : Audit.A1983.claim_3 ↔ Audit.A1983s3.claim_1 := by
  obtain ⟨he, hp, _, _⟩ := sixteen_counts
  unfold Audit.A1983.claim_3
  rw [← he, ← hp]
  constructor
  · intro h
    have hg := printed_gap (n := 16) (l := 7) (by decide) (by decide)
    omega
  · exact fun h => h 16 7 (by decide) (by decide)

end Sub.S4003
