import Mathlib
import Audit.A3391
import Audit.A3391s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3391s12

private lemma n1_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (u a b : F) :
    Audit.A3391.N1_count n u a b = Audit.A3391s12.N1Q u a b n := by
  unfold Audit.A3391.N1_count Audit.A3391s12.N1Q Audit.A3391.nhF Audit.A3391s12.fuQ
  rw [← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]

private lemma n2_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (u a b : F) :
    Audit.A3391.N2_count n u a b = Audit.A3391s12.N2Q u a b n := by
  unfold Audit.A3391.N2_count Audit.A3391s12.N2Q Audit.A3391.nhF Audit.A3391s12.fuQ
  rw [← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  simp [Finset.mem_filter, Finset.mem_univ]

private lemma chi_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x = Audit.A3391s12.chiQ x := by
  unfold Audit.A3391s12.chiQ
  change quadraticCharFun F x = _
  unfold quadraticCharFun
  rfl

private lemma charP_three {F : Type} [Field F] [Fintype F]
    {n : ℕ} (hcard : Fintype.card F = 3 ^ n) : CharP F 3 := by
  have hrc := ringChar.charP F
  have hzero : (Fintype.card F : F) = 0 := by
    rw [← nsmul_one, card_nsmul_eq_zero]
  have hdvd : ringChar F ∣ 3 ^ n := by
    rw [← hcard]
    exact ringChar.dvd hzero
  have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have heq : ringChar F = 3 :=
    ((Nat.dvd_prime (by norm_num)).mp (hprime.dvd_of_dvd_pow hdvd)).resolve_left hprime.ne_one
  rwa [heq] at hrc

theorem solution : Audit.A3391.claim_12 ↔ Audit.A3391s12.claim_1 := by
  constructor
  · intro h K _ _ _ n hn_pos hn_odd hcard _ u a b ha
    obtain ⟨h1, h2, h3⟩ := h n hn_odd hn_pos hcard u a ha
    have h1b := h1 b
    rw [n1_eq, chi_eq] at h1b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hu, hb⟩
      rw [h1b, if_pos ⟨hb, hu⟩]
    · rintro ⟨hu, hb⟩
      rw [h1b, if_neg (fun h => hu h.2), if_pos ⟨hu, hb⟩]
    · rintro ⟨h_not1, h_not2⟩
      rw [h1b, if_neg (fun h => h_not1 ⟨h.2, h.1⟩), if_neg h_not2]
    · rintro ⟨rfl, hu⟩
      rw [← n2_eq]
      exact h2 hu
    · rintro ⟨rfl, hchi, hu1, hu2⟩
      rw [← n2_eq]
      refine h3 ⟨?_, hu1, hu2⟩
      unfold Audit.A3391.inU0
      rwa [chi_eq, chi_eq]
  · intro h n hn_odd hn_pos F _ _ _ hcard u a ha
    haveI : CharP F 3 := charP_three hcard
    refine ⟨fun b => ?_, fun hu => ?_, fun ⟨hin, hu1, hu2⟩ => ?_⟩
    · obtain ⟨h1, h2, h3, -, -⟩ := h F n hn_pos hn_odd hcard ‹_› u a b ha
      rw [n1_eq, chi_eq]
      split_ifs with c1 c2
      · exact h1 ⟨c1.2, c1.1⟩
      · exact h2 c2
      · exact h3 ⟨fun ⟨hu, hb⟩ => c1 ⟨hb, hu⟩, c2⟩
    · obtain ⟨-, -, -, h4, -⟩ := h F n hn_pos hn_odd hcard ‹_› u a 0 ha
      rw [n2_eq]
      exact h4 ⟨rfl, hu⟩
    · obtain ⟨-, -, -, -, h5⟩ := h F n hn_pos hn_odd hcard ‹_› u a 0 ha
      rw [n2_eq]
      refine h5 ⟨rfl, ?_, hu1, hu2⟩
      unfold Audit.A3391.inU0 at hin
      rwa [← chi_eq, ← chi_eq]

end Sub.S3391s12
