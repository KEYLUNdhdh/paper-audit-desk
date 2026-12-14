import Mathlib
import Audit.A3485
import Audit.A3485s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3485s2

theorem solution : Audit.A3485.claim_2 ↔ Audit.A3485s2.claim_1 := by
  have key : ∀ n d e : ℕ, ∀ r s : ℤ,
      Audit.A3485.unitSum n (Audit.A3485.plane d e r s) =
        (((∑ a ∈ ((Finset.Icc 1 n).filter (fun a => Nat.Coprime a n ∧
          (a : ℤ) ≡ r [ZMOD (d : ℤ)] ∧ (a : ℤ) ≡ s [ZMOD (e : ℤ)])), (1 : ℚ)) : ℚ) : ℂ) := by
    intro n d e r s
    have hz1 : ∀ a : ℕ, ((a : ZMod d) = (r : ZMod d)) ↔ (a : ℤ) ≡ r [ZMOD (d : ℤ)] := by
      intro a
      simpa using (ZMod.intCast_eq_intCast_iff (a := (a : ℤ)) (b := r) (c := d))
    have hz2 : ∀ a : ℕ, ((a : ZMod e) = (s : ZMod e)) ↔ (a : ℤ) ≡ s [ZMOD (e : ℤ)] := by
      intro a
      simpa using (ZMod.intCast_eq_intCast_iff (a := (a : ℤ)) (b := s) (c := e))
    have hrange : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext a
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hset : (Finset.Ioc 0 n).filter (fun a => Nat.Coprime a n ∧
        (a : ZMod d) = (r : ZMod d) ∧ (a : ZMod e) = (s : ZMod e)) =
        (Finset.Icc 1 n).filter (fun a => Nat.Coprime a n ∧
          (a : ℤ) ≡ r [ZMOD (d : ℤ)] ∧ (a : ℤ) ≡ s [ZMOD (e : ℤ)]) := by
      rw [hrange]
      apply Finset.filter_congr
      intro a _
      rw [hz1 a, hz2 a]
    rw [Audit.A3485.unitSum]
    simp only [Audit.A3485.plane]
    rw [← Finset.sum_filter, Finset.filter_filter, hset]
    simp
  constructor
  · intro h2 n d e r s hd he
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have h := h2 n d e hn0 hd he r s
      rw [key n d e r s] at h
      by_cases hc : r.natAbs.Coprime d ∧ s.natAbs.Coprime e ∧
          ((d.gcd e : ℕ) : ℤ) ∣ r - s
      · rw [if_pos hc] at h ⊢
        have hcast : (((Nat.totient n : ℚ) / (Nat.totient (d * e) : ℚ) *
            (Nat.gcd d e : ℚ) : ℚ) : ℂ) =
            (Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) *
            (Nat.gcd d e : ℂ) := by
          push_cast
          ring
        rw [← hcast] at h
        exact_mod_cast h
      · rw [if_neg hc] at h ⊢
        exact_mod_cast h
  · intro h1 n d e hn hd he r s
    have h := h1 n d e r s hd he
    rw [key n d e r s]
    by_cases hc : r.natAbs.Coprime d ∧ s.natAbs.Coprime e ∧
        ((d.gcd e : ℕ) : ℤ) ∣ r - s
    · rw [if_pos hc] at h ⊢
      rw [h]
      push_cast
      ring
    · rw [if_neg hc] at h ⊢
      rw [h]
      simp

end Sub.S3485s2
