import Mathlib
import Audit.A3458
import Audit.A3458s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3458s4

theorem solution : Audit.A3458.claim_4 ↔ Audit.A3458s4.claim_1 := by
  constructor
  · intro _ G _ _ p hp
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Finite G := by infer_instance
    have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    rw [← hcard]
    constructor
    · intro hdvd
      have hex : ∃ x : G, orderOf x = p := by
        first
          | exact exists_prime_orderOf_dvd_card p hdvd
          | exact Sylow.exists_prime_orderOf_dvd_card p hdvd
          | exact Cauchy.exists_prime_orderOf_dvd_card p hdvd
          | exact?
      obtain ⟨x, hx⟩ := hex
      have hd : orderOf x ∣ Monoid.exponent G := by
        first
          | exact Monoid.orderOf_dvd_exponent x
          | exact orderOf_dvd_exponent x
          | exact?
      rwa [hx] at hd
    · intro hdvd
      have hexp : Monoid.exponent G ∣ Nat.card G := by
        rw [hcard]
        first
          | exact Monoid.exponent_dvd_card
          | exact exponent_dvd_card
          | (apply Monoid.exponent_dvd_of_forall_pow_eq_one; intro g; exact pow_card_eq_one)
          | exact?
      exact dvd_trans hdvd hexp
  · intro _ G _ _ p hp
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fintype G := Fintype.ofFinite G
    have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
    constructor
    · intro hdvd
      rw [hcard] at hdvd
      have hex : ∃ x : G, orderOf x = p := by
        first
          | exact exists_prime_orderOf_dvd_card p hdvd
          | exact Sylow.exists_prime_orderOf_dvd_card p hdvd
          | exact Cauchy.exists_prime_orderOf_dvd_card p hdvd
          | exact?
      obtain ⟨x, hx⟩ := hex
      have hd : orderOf x ∣ Monoid.exponent G := by
        first
          | exact Monoid.orderOf_dvd_exponent x
          | exact orderOf_dvd_exponent x
          | exact?
      rwa [hx] at hd
    · intro hdvd
      have hexp : Monoid.exponent G ∣ Nat.card G := by
        rw [hcard]
        first
          | exact Monoid.exponent_dvd_card
          | exact exponent_dvd_card
          | (apply Monoid.exponent_dvd_of_forall_pow_eq_one; intro g; exact pow_card_eq_one)
          | exact?
      exact dvd_trans hdvd hexp

end Sub.S3458s4
