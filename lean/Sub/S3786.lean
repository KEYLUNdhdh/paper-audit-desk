import Mathlib
import Audit.A3775

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3786

open Audit.A3775

theorem seqAt_rev_lt {L : ℕ} (Y : Fin L → ℂ) (n : ℕ) (h : n < L) :
    seqAt (fun i => Y (Fin.rev i)) n = seqAt Y (L - 1 - n) := by
  unfold seqAt
  rw [dif_pos h, dif_pos (by omega)]
  show Y (Fin.rev ⟨n, h⟩) = _
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

theorem accf_rev_pos {L : ℕ} (Y : Fin L → ℂ) (k : ℕ) (hk : k < L) :
    accf L (fun i => Y (Fin.rev i)) (fun i => Y (Fin.rev i)) (k : ℤ)
      = starRingEnd ℂ (accf L Y Y (k : ℤ)) := by
  unfold accf
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  simp only [Int.toNat_natCast, map_sum, map_mul, Complex.conj_conj]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [seqAt_rev_lt Y _ (by omega), seqAt_rev_lt Y _ (by omega)]
  rw [show L - 1 - (L - k - 1 - i + k) = i by omega, show L - 1 - (L - k - 1 - i) = i + k by omega]
  ring

theorem accf_conj_rev_pos {L : ℕ} (Y : Fin L → ℂ) (k : ℕ) (hk : k < L) :
    accf L (fun i => starRingEnd ℂ (Y (Fin.rev i))) (fun i => starRingEnd ℂ (Y (Fin.rev i))) (k : ℤ)
      = accf L Y Y (k : ℤ) := by
  have := accf_rev_pos (fun i => starRingEnd ℂ (Y i)) k hk
  rw [this]
  unfold accf
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  simp only [Int.toNat_natCast, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold seqAt
  split_ifs <;> simp

theorem prove_claim_2 : Audit.A3775.claim_2 := by
  intro q L _ c d hcd u hu1 hu2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, u = (k : ℤ) := ⟨u.toNat, by omega⟩
  have hk : k < L := by omega
  have h0 := hcd.2.2 (k : ℤ) (by omega) hu2 (by omega)
  refine ⟨?_, ?_⟩
  · rw [accf_conj_rev_pos (fun i => xi q (d i)) k hk, accf_conj_rev_pos (fun i => xi q (c i)) k hk, add_comm]
    exact h0
  · rw [accf_rev_pos (fun i => xi q (d i)) k hk, accf_rev_pos (fun i => xi q (c i)) k hk, ← map_add, add_comm, h0, map_zero]

theorem seqAt_neg {L : ℕ} (Y : Fin L → ℂ) (n : ℕ) : seqAt (fun i => -Y i) n = -seqAt Y n := by
  unfold seqAt; split_ifs <;> simp

theorem seqAt_conj {L : ℕ} (Y : Fin L → ℂ) (n : ℕ) :
    seqAt (fun i => starRingEnd ℂ (Y i)) n = starRingEnd ℂ (seqAt Y n) := by
  unfold seqAt; split_ifs <;> simp

theorem accf_negseq {L : ℕ} (X Y : Fin L → ℂ) (u : ℤ) :
    accf L X (fun i => -Y i) u = -accf L X Y u := by
  unfold accf
  split_ifs <;> simp [seqAt_neg, Finset.sum_neg_distrib]

theorem accf_negseq' {L : ℕ} (X Y : Fin L → ℂ) (u : ℤ) :
    accf L (fun i => -X i) Y u = -accf L X Y u := by
  unfold accf
  split_ifs <;> simp [seqAt_neg, Finset.sum_neg_distrib]

theorem accf_neg_shift {L : ℕ} (Y : Fin L → ℂ) (k : ℕ) (hk : 0 < k) (hkL : k < L) :
    accf L Y Y (-(k : ℤ)) = starRingEnd ℂ (accf L Y Y (k : ℤ)) := by
  unfold accf
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  simp only [neg_neg, Int.toNat_natCast, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem accf_conj_rev_all {L : ℕ} (Y : Fin L → ℂ) (u : ℤ) (hu : |u| < (L : ℤ)) :
    accf L (fun i => starRingEnd ℂ (Y (Fin.rev i))) (fun i => starRingEnd ℂ (Y (Fin.rev i))) u
      = accf L Y Y u := by
  rcases le_or_gt 0 u with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, u = (k : ℤ) := ⟨u.toNat, by omega⟩
    exact accf_conj_rev_pos Y k (by rw [abs_of_nonneg h] at hu; omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, u = -(k : ℤ) := ⟨(-u).toNat, by omega⟩
    have hk : k < L := by rw [abs_of_neg h] at hu; omega
    rw [accf_neg_shift _ k (by omega) hk, accf_neg_shift _ k (by omega) hk,
      accf_conj_rev_pos Y k hk]

theorem mate_zero {L : ℕ} (C D : Fin L → ℂ) (u : ℤ) :
    accf L C (fun i => starRingEnd ℂ (D (Fin.rev i))) u
      + accf L D (fun i => -starRingEnd ℂ (C (Fin.rev i))) u = 0 := by
  rw [accf_negseq, ← sub_eq_add_neg, sub_eq_zero]
  unfold accf
  split_ifs with h1 h2
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : seqAt (fun i => starRingEnd ℂ (D (Fin.rev i))) (L - u.toNat - 1 - i)
        = starRingEnd ℂ (seqAt D (i + u.toNat)) := by
      rw [seqAt_rev_lt (fun i => starRingEnd ℂ (D i)) _ (by omega), seqAt_conj]
      congr 2; omega
    have e2 : seqAt (fun i => starRingEnd ℂ (C (Fin.rev i))) i
        = starRingEnd ℂ (seqAt C (L - u.toNat - 1 - i + u.toNat)) := by
      rw [seqAt_rev_lt (fun i => starRingEnd ℂ (C i)) _ (by omega), seqAt_conj]
      congr 2; omega
    rw [e1, e2]; simp only [Complex.conj_conj]; ring
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : seqAt (fun i => starRingEnd ℂ (D (Fin.rev i))) (L - (-u).toNat - 1 - i + (-u).toNat)
        = starRingEnd ℂ (seqAt D i) := by
      rw [seqAt_rev_lt (fun i => starRingEnd ℂ (D i)) _ (by omega), seqAt_conj]
      congr 2; omega
    have e2 : seqAt (fun i => starRingEnd ℂ (C (Fin.rev i))) (i + (-u).toNat)
        = starRingEnd ℂ (seqAt C (L - (-u).toNat - 1 - i)) := by
      rw [seqAt_rev_lt (fun i => starRingEnd ℂ (C i)) _ (by omega), seqAt_conj]
      congr 2; omega
    rw [e1, e2]; simp only [Complex.conj_conj]; ring
  · rfl

theorem prove_claim_3 : Audit.A3775.claim_3 := by
  intro q L Z _ c d hcd
  obtain ⟨hZL, h0, hu⟩ := hcd
  have hL0 : |(0 : ℤ)| < (L : ℤ) ∨ L = 0 := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exact Or.inr h
    · left; simp only [abs_zero]; exact_mod_cast h
  refine ⟨⟨hZL, ?_, ?_⟩, fun u _ => mate_zero (fun i => xi q (c i)) (fun i => xi q (d i)) u⟩
  · rcases hL0 with hL0 | hL0
    · rw [accf_negseq (fun i => -starRingEnd ℂ (xi q (c (Fin.rev i))))
        (fun i => starRingEnd ℂ (xi q (c (Fin.rev i)))),
        accf_negseq' (fun i => starRingEnd ℂ (xi q (c (Fin.rev i))))
        (fun i => starRingEnd ℂ (xi q (c (Fin.rev i)))), neg_neg,
        accf_conj_rev_all (fun i => xi q (d i)) 0 hL0,
        accf_conj_rev_all (fun i => xi q (c i)) 0 hL0, add_comm]
      exact h0
    · subst hL0
      simp [accf]
  · intro u h1 h2 h3
    have hu' : |u| < (L : ℤ) := by rw [abs_lt]; omega
    rw [accf_negseq (fun i => -starRingEnd ℂ (xi q (c (Fin.rev i))))
        (fun i => starRingEnd ℂ (xi q (c (Fin.rev i)))),
      accf_negseq' (fun i => starRingEnd ℂ (xi q (c (Fin.rev i))))
        (fun i => starRingEnd ℂ (xi q (c (Fin.rev i)))), neg_neg,
      accf_conj_rev_all (fun i => xi q (d i)) u hu', accf_conj_rev_all (fun i => xi q (c i)) u hu',
      add_comm]
    exact hu u h1 h2 h3

end Sub.S3786
