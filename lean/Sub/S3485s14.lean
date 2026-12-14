import Mathlib
import Audit.A3485
import Audit.A3485s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s14

theorem solution : Audit.A3485.claim_14 ↔ Audit.A3485s14.claim_1 := by
  have aux : ∀ (n d e δ : ℕ) (r s : ℤ),
      (∑ j ∈ Finset.Ioc 0 (n / δ), Audit.A3485.plane d e r s (δ * j)) =
        (((Finset.Icc 1 (n / δ)).filter (fun j : ℕ => (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]))).card : ℂ) := by
    intro n d e δ r s
    have hcond : ∀ j : ℕ, (((δ * j : ℕ) : ZMod d) = (r : ZMod d) ∧ (((δ * j : ℕ) : ZMod e) = (s : ZMod e))) ↔ ((((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)])) := by
      intro j
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      norm_cast
    have hplane : ∀ j : ℕ, Audit.A3485.plane d e r s (δ * j) = (if (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]) then (1 : ℂ) else 0) := by
      intro j
      unfold Audit.A3485.plane
      by_cases hc : (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)])
      · rw [if_pos ((hcond j).mpr hc), if_pos hc]
      · rw [if_neg (fun hh => hc ((hcond j).mp hh)), if_neg hc]
    have hset : Finset.Ioc 0 (n / δ) = Finset.Icc 1 (n / δ) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    calc (∑ j ∈ Finset.Ioc 0 (n / δ), Audit.A3485.plane d e r s (δ * j)) =
          ∑ j ∈ Finset.Icc 1 (n / δ), (if (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]) then (1 : ℂ) else 0) := by
          rw [hset]
          apply Finset.sum_congr rfl
          intro j _
          exact hplane j
      _ = (((Finset.Icc 1 (n / δ)).filter (fun j : ℕ => (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]))).card : ℂ) := by
          rw [← Finset.sum_filter]
          simp
  constructor
  · intro h14 n d e r s δ hd he hr hs hdiv hδ hδd hδe
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      simp
    · have hδd' : δ.Coprime d := hδd
      have hδe' : δ.Coprime e := hδe
      have hcop : δ.Coprime (d * e) := hδd'.mul_right hδe'
      have h := h14 n d e δ hn hd he hδ r s hr hs hdiv
      rw [if_pos hcop, aux n d e δ r s] at h
      have h2 : ((((Finset.Icc 1 (n / δ)).filter (fun j : ℕ => (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) ∧ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]))).card : ℚ) : ℂ) = (((n : ℚ) / ((δ : ℚ) * ((Nat.lcm d e : ℕ) : ℚ)) : ℚ) : ℂ) := by
        push_cast
        exact h
      exact_mod_cast h2
  · intro h1 n d e δ hn hd he hδ r s hr hs hdiv
    by_cases hcop : δ.Coprime (d * e)
    · rw [if_pos hcop, aux n d e δ r s]
      have hδd : Nat.gcd δ d = 1 := hcop.coprime_dvd_right (dvd_mul_right d e)
      have hδe : Nat.gcd δ e = 1 := hcop.coprime_dvd_right (dvd_mul_left e d)
      have h := h1 n d e r s δ hd he hr hs hdiv hδ hδd hδe
      have h2 := congrArg (fun q : ℚ => (q : ℂ)) h
      push_cast at h2
      exact h2
    · rw [if_neg hcop, aux n d e δ r s]
      have hcases : ¬ δ.Coprime d ∨ ¬ δ.Coprime e := by
        by_contra hc
        push_neg at hc
        exact hcop (hc.1.mul_right hc.2)
      rcases hcases with hdnc | henc
      · have himp : ∀ j : ℕ, ¬ (((δ : ℤ) * (j : ℤ)) ≡ r [ZMOD (d : ℤ)]) := by
          intro j hj
          set g := Nat.gcd δ d with hg
          have hgδ : (g : ℤ) ∣ (δ : ℤ) := by exact_mod_cast Nat.gcd_dvd_left δ d
          have hgd : (g : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.gcd_dvd_right δ d
          have h1dvd : (d : ℤ) ∣ r - (δ : ℤ) * (j : ℤ) := Int.modEq_iff_dvd.mp hj
          have hg1 : (g : ℤ) ∣ r - (δ : ℤ) * (j : ℤ) := dvd_trans hgd h1dvd
          have hg2 : (g : ℤ) ∣ (δ : ℤ) * (j : ℤ) := dvd_mul_of_dvd_left hgδ (j : ℤ)
          have hgr : (g : ℤ) ∣ r := by
            have hsum := dvd_add hg1 hg2
            simpa using hsum
          have hg_r : g ∣ r.natAbs := by
            have hh : (g : ℤ).natAbs ∣ r.natAbs := Int.natAbs_dvd_natAbs.mpr hgr
            simpa using hh
          have hg_gcd : g ∣ Nat.gcd r.natAbs d := Nat.dvd_gcd hg_r (Nat.gcd_dvd_right δ d)
          have hr1 : Nat.gcd r.natAbs d = 1 := hr
          rw [hr1] at hg_gcd
          have hg1' : g = 1 := Nat.dvd_one.mp hg_gcd
          exact hdnc hg1'
        simp only [Nat.cast_eq_zero, Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        rw [Finset.mem_filter] at hj
        exact himp j hj.2.1
      · have himp : ∀ j : ℕ, ¬ (((δ : ℤ) * (j : ℤ)) ≡ s [ZMOD (e : ℤ)]) := by
          intro j hj
          set g := Nat.gcd δ e with hg
          have hgδ : (g : ℤ) ∣ (δ : ℤ) := by exact_mod_cast Nat.gcd_dvd_left δ e
          have hge : (g : ℤ) ∣ (e : ℤ) := by exact_mod_cast Nat.gcd_dvd_right δ e
          have h1dvd : (e : ℤ) ∣ s - (δ : ℤ) * (j : ℤ) := Int.modEq_iff_dvd.mp hj
          have hg1 : (g : ℤ) ∣ s - (δ : ℤ) * (j : ℤ) := dvd_trans hge h1dvd
          have hg2 : (g : ℤ) ∣ (δ : ℤ) * (j : ℤ) := dvd_mul_of_dvd_left hgδ (j : ℤ)
          have hgs : (g : ℤ) ∣ s := by
            have hsum := dvd_add hg1 hg2
            simpa using hsum
          have hg_s : g ∣ s.natAbs := by
            have hh : (g : ℤ).natAbs ∣ s.natAbs := Int.natAbs_dvd_natAbs.mpr hgs
            simpa using hh
          have hg_gcd : g ∣ Nat.gcd s.natAbs e := Nat.dvd_gcd hg_s (Nat.gcd_dvd_right δ e)
          have hs1 : Nat.gcd s.natAbs e = 1 := hs
          rw [hs1] at hg_gcd
          have hg1' : g = 1 := Nat.dvd_one.mp hg_gcd
          exact henc hg1'
        simp only [Nat.cast_eq_zero, Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        rw [Finset.mem_filter] at hj
        exact himp j hj.2.2

end Sub.S3485s14
