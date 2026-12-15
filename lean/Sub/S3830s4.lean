import Mathlib
import Audit.A3830
import Audit.A3830s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3830s4

theorem solution : Audit.A3830.claim_4 ↔ Audit.A3830s4.claim_1 := by
  constructor
  · intro h4 s hs p e N R K K1 hprime hpinj he hK hK3 hlcm hN hKle α hα Zx hZx
    obtain ⟨hle, hex⟩ := hZx
    refine h4 s p e K N R ?_ α hα K1 hKle Zx ?_
    · refine ⟨hs, ?_, ?_, he, hK, hlcm, hN⟩
      · intro a b hab
        by_contra hne
        exact hpinj a b hne hab
      · intro i
        refine ⟨(hprime i).1, ?_⟩
        intro h2
        obtain ⟨t, ht⟩ := (hprime i).2
        omega
    · exact ⟨hex, hle⟩
  · intro h1 s p e K N R hStd α hα K1 hKle Zx hZx
    obtain ⟨hs, hinj, hprime, he, hK, hlcm, hN⟩ := hStd
    obtain ⟨hex, hle⟩ := hZx
    refine h1 s hs p e N R K K1 ?_ ?_ he hK ?_ hlcm hN hKle α hα Zx ?_
    · intro i
      obtain ⟨hp, hp2⟩ := hprime i
      refine ⟨hp, ?_⟩
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · exact ⟨p i / 2, by omega⟩
    · intro i j hij hpij
      exact hij (hinj hpij)
    · have i0 : Fin s := ⟨0, hs⟩
      have hp3 : 3 ≤ p i0 := by
        have h2le := (hprime i0).1.two_le
        have hne := (hprime i0).2
        omega
      have hpow : p i0 ≤ p i0 ^ e i0 := Nat.le_self_pow (by have h1e := he i0; omega) _
      have hdvd : p i0 ^ e i0 ∣ ∏ i, p i ^ e i :=
        Finset.dvd_prod_of_mem (fun i => p i ^ e i) (Finset.mem_univ i0)
      have hpos : 0 < ∏ i, p i ^ e i :=
        Finset.prod_pos (fun i _ => pow_pos (hprime i).1.pos _)
      have hprod : p i0 ^ e i0 ≤ ∏ i, p i ^ e i := Nat.le_of_dvd hpos hdvd
      omega
    · exact ⟨hle, hex⟩

end Sub.S3830s4
