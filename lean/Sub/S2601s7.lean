import Mathlib
import Audit.A2601
import Audit.A2601s7

set_option autoImplicit false

namespace Sub.S2601s7

theorem solution : Audit.A2601.claim_7 ↔ Audit.A2601s7.claim_1 := by
  constructor
  · intro _
    intro rr s n L B a Rval rSeq rhoi rho0 _ _ _ hBpos _ _ hL1 _ hn0 hnform _ _ _ _ _ _
    exfalso
    have h0mem : 0 ∈ Audit.A2601s7.PsiDef B := by
      show (Nat.totient 0 : ℝ) ≤ B
      simp only [Nat.totient_zero, Nat.cast_zero]
      exact hBpos.le
    obtain ⟨p, hpa, hpb⟩ := Nat.exists_infinite_primes (L + 2)
    have hdvd : p - 1 ∣ L := hL1 0 p h0mem (by assumption) (dvd_zero p)
    have hL0 : L = 0 := by
      by_contra hne
      have hle : p - 1 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
      omega
    obtain ⟨t, htpos, hneq⟩ := hnform
    have hneq0 : n = 0 := by
      rw [hneq, hL0]
      simp
    omega
  · intro _
    exact Audit.A2601.prove_claim_7

end Sub.S2601s7
