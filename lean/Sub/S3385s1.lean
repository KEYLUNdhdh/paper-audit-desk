import Mathlib
import Audit.A3385
import Audit.A3385s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3385s1

theorem solution : Audit.A3385.claim_1 ↔ Audit.A3385s1.claim_1 := by
  have hA : Audit.A3385.claim_1 := by
    intro m s k _
    have hpow : ∀ n : ℕ, (n : ℝ) ^ n ≠ 0 := by
      intro n
      cases n with
      | zero => simp
      | succ n => positivity
    have hfac : ∀ n : ℕ, (Nat.factorial n : ℝ) ≠ 0 := fun n =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hF : (∏ i, (Nat.factorial (k i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hfac (k i))
    have hP : (∏ i, (k i : ℝ) ^ (k i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hpow (k i))
    simp only [Audit.A3385.probBij, Audit.A3385.probSplit]
    rw [Finset.prod_div_distrib]
    field_simp [hpow m, hF, hP] <;> try ring
  have hB : Audit.A3385s1.claim_1 := by
    intro m s X ks hcond
    obtain ⟨hm, _, _, hpos, _⟩ := hcond
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM : (m : ℚ) ^ m ≠ 0 := pow_ne_zero _ hm'
    have hF : (∏ i, (Nat.factorial (ks i) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hP : (∏ i, (ks i : ℚ) ^ (ks i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ =>
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have h := hpos i; omega)))
    simp only [Audit.A3385s1.bijectionProbability, Audit.A3385s1.splitProbability,
      Audit.A3385s1.partBijectionProbability, Audit.A3385s1.natPowRat,
      Audit.A3385s1.factorialRat, Audit.A3385s1.multinomial]
    rw [Finset.prod_div_distrib]
    field_simp [hM, hF, hP] <;> try ring
  exact iff_of_true hA hB

end Sub.S3385s1
