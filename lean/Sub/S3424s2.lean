import Mathlib
import Audit.A3424
import Audit.A3424s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3424s2

theorem solution : Audit.A3424.claim_2 ↔ Audit.A3424s2.claim_1 := by
  have hpow2 : ∀ (p e : ℕ), 2 ≤ p → 1 ≤ e → 2 ≤ p ^ e := by
    intro p e hp he
    calc
      2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hcoset : ∀ (q m i : ℕ), 2 ≤ q → 1 < m →
      Audit.A3424.qCoset q m i =
        Audit.A3424s2.qCyclotomicCoset q (q ^ m - 1) i := by
    intro q m i hq hm
    have hmpos : 0 < m := by omega
    have hpowge : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq m
    have h4 : 4 ≤ q ^ m := by
      have h1 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1 ⊢
      exact le_trans h1 hpowge
    have hmlt : m < q ^ m := lt_of_lt_of_le Nat.lt_two_pow_self hpowge
    have hn1 : 1 < q ^ m - 1 := by omega
    have hmlen : m ≤ q ^ m - 1 := by omega
    have hle1 : 1 ≤ q ^ m := by omega
    have hmeqm : q ^ m ≡ 1 [MOD q ^ m - 1] :=
      ((Nat.modEq_iff_dvd' hle1).mpr (dvd_refl (q ^ m - 1))).symm
    have hper : ∀ ℓ : ℕ, (i * q ^ ℓ) % (q ^ m - 1) =
        (i * q ^ (ℓ % m)) % (q ^ m - 1) := by
      intro ℓ
      have hℓ : ℓ = ℓ % m + m * (ℓ / m) := (Nat.mod_add_div ℓ m).symm
      have hpow : q ^ ℓ = q ^ (ℓ % m) * (q ^ m) ^ (ℓ / m) := by
        conv_lhs => rw [hℓ]
        rw [pow_add, pow_mul]
      have hme1 : (q ^ m) ^ (ℓ / m) ≡ 1 [MOD q ^ m - 1] := by
        simpa using hmeqm.pow (ℓ / m)
      have hme2 : q ^ ℓ ≡ q ^ (ℓ % m) [MOD q ^ m - 1] := by
        rw [hpow]
        have hmul := (Nat.ModEq.refl (q ^ (ℓ % m))).mul hme1
        simpa using hmul
      have hme3 := (Nat.ModEq.refl i).mul hme2
      exact hme3
    apply Finset.ext
    intro x
    simp only [Audit.A3424.qCoset, Audit.A3424s2.qCyclotomicCoset,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, lt_of_lt_of_le hℓ hmlen, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ % m, Nat.mod_lt ℓ hmpos, (hper ℓ).symm⟩
  have hleader : ∀ (q m i : ℕ), 2 ≤ q → 1 < m →
      (Audit.A3424.isCosetLeader q m i ↔
        Audit.A3424s2.isQCosetLeader q (q ^ m - 1) i) := by
    intro q m i hq hm
    have hce := hcoset q m i hq hm
    have hpowge : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq m
    have h4 : 4 ≤ q ^ m := by
      have h1 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1 ⊢
      exact le_trans h1 hpowge
    have hnpos : 0 < q ^ m - 1 := by omega
    unfold Audit.A3424.isCosetLeader Audit.A3424s2.isQCosetLeader
    rw [hce]
    constructor
    · intro h
      refine ⟨?_, h.2⟩
      simp only [Audit.A3424s2.qCyclotomicCoset, Finset.mem_image,
        Finset.mem_range]
      refine ⟨0, hnpos, ?_⟩
      simp [Nat.mod_eq_of_lt h.1]
    · intro h
      refine ⟨?_, h.2⟩
      have hmem := h.1
      simp only [Audit.A3424s2.qCyclotomicCoset, Finset.mem_image,
        Finset.mem_range] at hmem
      obtain ⟨ℓ, hℓ, hℓeq⟩ := hmem
      rw [← hℓeq]
      exact Nat.mod_lt _ hnpos
  constructor
  · intro h p q m hc
    obtain ⟨hp, ⟨e, he1, heq⟩, hm⟩ := hc
    have hq2 : 2 ≤ q := heq ▸ hpow2 p e hp.two_le he1
    have hpp : IsPrimePow q := ⟨p, e, hp.prime, by omega, heq⟩
    obtain ⟨hlead, hmax, hcard⟩ := h q m hpp hm
    have hle := hleader q m (Audit.A3424.delta1 q m) hq2 hm
    refine ⟨⟨hle.mp hlead, ?_⟩, ?_⟩
    · intro i hi_n hi_lead
      exact hmax i ((hleader q m i hq2 hm).mpr hi_lead)
    · have hc2 : (Audit.A3424.qCoset q m (Audit.A3424.delta1 q m)).card = m := hcard
      rw [hcoset q m (Audit.A3424.delta1 q m) hq2 hm] at hc2
      exact hc2
  · intro h q m hpp hm
    obtain ⟨p, k, hpprime, hkpos, hpk⟩ := hpp
    have hp : Nat.Prime p := Nat.prime_iff.mpr hpprime
    have hq2 : 2 ≤ q := hpk ▸ hpow2 p k hp.two_le hkpos
    have hc : Audit.A3424s2.PaperConvention p q m :=
      ⟨hp, ⟨k, hkpos, hpk⟩, hm⟩
    obtain ⟨⟨hlead, hmax⟩, hcard⟩ := h p q m hc
    have hle := hleader q m (Audit.A3424.delta1 q m) hq2 hm
    refine ⟨hle.mpr hlead, ?_, ?_⟩
    · intro x hx
      exact hmax x hx.1 ((hleader q m x hq2 hm).mp hx)
    · have hc2 : (Audit.A3424.qCoset q m (Audit.A3424.delta1 q m)).card = m := by
        rw [hcoset q m (Audit.A3424.delta1 q m) hq2 hm]
        exact hcard
      exact hc2

end Sub.S3424s2
