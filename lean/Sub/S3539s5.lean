import Mathlib
import Audit.A3539
import Audit.A3539s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s5

theorem solution : Audit.A3539.claim_5 ↔ Audit.A3539s5.claim_1 := by
  have hnatAbsPow : ∀ b k : ℕ, 1 ≤ b → (((b : ℤ) ^ k - 1).natAbs) = b ^ k - 1 := by
    intro b k hb1
    have hle : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    have eq : ((b : ℤ) ^ k - 1) = ((b ^ k - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hle, Nat.cast_pow, Nat.cast_one]
    rw [eq]
    simp
  have hnatAbsSub : ∀ b : ℕ, 1 ≤ b → (((b : ℤ) - 1).natAbs) = b - 1 := by
    intro b hb1
    have eq : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hb1, Nat.cast_one]
    rw [eq]
    simp
  have hconv : ∀ p n : ℕ, Nat.Prime p → n ≠ 0 → padicValNat p n = n.factorization p := by
    intro p n hp hn
    simp [padicValNat, Nat.factorization_def n hp, hn]
  constructor
  · intro h5 p a k hp ha2 hk hodd hdvd
    set b := a.toNat with hbdef
    have hb : (b : ℤ) = a := by omega
    have hb2 : 2 ≤ b := by omega
    have hdvdNat : p ∣ b - 1 := by
      have hdvdZ : (p : ℤ) ∣ ((b - 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_sub (by omega : 1 ≤ b), Nat.cast_one, hb]
        exact hdvd
      exact_mod_cast hdvdZ
    have hf := h5 p b k hp hodd hb2 (by omega) hdvdNat
    have e1 : (a ^ k - 1).natAbs = b ^ k - 1 := by
      rw [← hb]
      exact hnatAbsPow b k (by omega)
    have e2 : (a - 1).natAbs = b - 1 := by
      rw [← hb]
      exact hnatAbsSub b (by omega)
    rw [e1, e2]
    have hbk : 2 ≤ b ^ k := by
      calc 2 ≤ b ^ 1 := by simpa using hb2
        _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hconv p (b ^ k - 1) hp (by omega), hconv p (b - 1) hp (by omega),
      hconv p k hp (by omega)]
    exact hf
  · intro h1 p a k hp hodd ha2 hk1 hdvdNat
    have hdvdZ : (p : ℤ) ∣ (a : ℤ) - 1 := by
      have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by
        rw [Int.ofNat_sub (by omega : 1 ≤ a), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hdvdNat
    have hpad := h1 p (a : ℤ) k hp (by omega) (by omega) hodd hdvdZ
    rw [hnatAbsPow a k (by omega), hnatAbsSub a (by omega)] at hpad
    have hak : 2 ≤ a ^ k := by
      calc 2 ≤ a ^ 1 := by simpa using ha2
        _ ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk1
    rw [hconv p (a ^ k - 1) hp (by omega), hconv p (a - 1) hp (by omega),
      hconv p k hp (by omega)] at hpad
    exact hpad

end Sub.S3539s5
