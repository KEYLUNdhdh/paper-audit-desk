import Mathlib
import Audit.A3485
import Audit.A3485s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s17

theorem solution : Audit.A3485.claim_17 ↔ Audit.A3485s17.claim_1 := by
  have key1 : ∀ δ d : ℕ, ∀ r : ℤ,
      ((∃ j : ℤ, (δ : ℤ) * j ≡ r [ZMOD (d : ℤ)]) ↔ ((Nat.gcd δ d : ℤ) ∣ r)) := by
    intro δ d r
    constructor
    · intro h
      obtain ⟨j, hj⟩ := h
      have hdvd : (d : ℤ) ∣ r - (δ : ℤ) * j := Int.modEq_iff_dvd.mp hj
      have hgδ : ((Nat.gcd δ d : ℤ) ∣ (δ : ℤ)) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left δ d)
      have hgd : ((Nat.gcd δ d : ℤ) ∣ (d : ℤ)) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right δ d)
      have hg1 : ((Nat.gcd δ d : ℤ) ∣ r - (δ : ℤ) * j) := dvd_trans hgd hdvd
      have hg2 : ((Nat.gcd δ d : ℤ) ∣ (δ : ℤ) * j) := dvd_mul_of_dvd_left hgδ j
      have := dvd_add hg1 hg2
      simpa using this
    · intro h
      obtain ⟨k, hk⟩ := h
      have hgcd : Int.gcd (δ : ℤ) (d : ℤ) = Nat.gcd δ d := by simp [Int.gcd]
      obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (δ : ℤ) * a + (d : ℤ) * b = ((Nat.gcd δ d : ℤ)) := by
        refine ⟨Int.gcdA (δ : ℤ) (d : ℤ), Int.gcdB (δ : ℤ) (d : ℤ), ?_⟩
        rw [← Int.gcd_eq_gcd_ab (δ : ℤ) (d : ℤ), hgcd]
      refine ⟨a * k, ?_⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨b * k, ?_⟩
      linear_combination hk - k * hab
  have key2 : ∀ δ d : ℕ, ∀ r : ℤ, r.natAbs.Coprime d →
      (((Nat.gcd δ d : ℤ) ∣ r) ↔ Nat.Coprime δ d) := by
    intro δ d r hcop
    constructor
    · intro hdvd
      have h1 : Nat.gcd δ d ∣ r.natAbs := by
        have h2 : ((Nat.gcd δ d : ℤ)).natAbs ∣ r.natAbs :=
          Int.natAbs_dvd_natAbs.mpr hdvd
        simpa using h2
      have h3 : Nat.gcd δ d ∣ d := Nat.gcd_dvd_right δ d
      have h4 : Nat.gcd δ d ∣ Nat.gcd r.natAbs d := Nat.dvd_gcd h1 h3
      have hg1 : Nat.gcd δ d = 1 := by
        have h5 : Nat.gcd r.natAbs d = 1 := hcop
        rw [h5] at h4
        exact Nat.dvd_one.mp h4
      exact hg1
    · intro hcopδ
      have hg1 : Nat.gcd δ d = 1 := hcopδ
      rw [hg1]
      simp
  constructor
  · intro _ n δ d r hδ hd hg
    have hcop : r.natAbs.Coprime d := by
      have h1 : Int.gcd r (d : ℤ) = Nat.gcd r.natAbs d := by simp [Int.gcd]
      have h2 : Nat.gcd r.natAbs d = 1 := by rw [← h1]; exact hg
      exact h2
    rw [key1 δ d r]
    constructor
    · intro hdvd
      have hg1 : Nat.gcd δ d = 1 := (key2 δ d r hcop).mp hdvd
      exact ⟨hdvd, hg1⟩
    · intro h
      exact h.1
  · intro _ n d δ hn hd hδ r hcop
    constructor
    · exact key1 δ d r
    · exact key2 δ d r hcop

end Sub.S3485s17
