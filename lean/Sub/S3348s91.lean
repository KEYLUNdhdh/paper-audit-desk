import Mathlib
import Audit.A3348
import Audit.A3348s91

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s91

theorem solution : Audit.A3348.claim_91 ↔ Audit.A3348s91.claim_1 := by
  constructor
  · intro _h p q k instK F instF instFin instDec y x x' hp hchar hcard hkpos hpk hx hx' h0
    funext i
    by_cases hi : i = 0
    · subst hi
      exact h0
    · have h1 := hx i hi
      have h2 := hx' i hi
      rw [h0] at h1
      linear_combination -h1 + h2
  · intro _h1 F instF instFin p instChar n b a y hdiv hsumy hy
    have hcast : (((n + 1 : ℕ) : F)) = 0 := (CharP.cast_eq_zero_iff F p (n + 1)).mpr hdiv
    have hna : (n + 1) • a = 0 := by
      rw [nsmul_eq_mul, hcast, zero_mul]
    refine ⟨Fin.cons a (fun i => a - y i), ?_, ?_⟩
    · unfold Audit.A3348.systemS
      refine ⟨by simp, ?_, ?_, hy⟩
      · have hsum : ∑ i, Fin.cons a (fun i => a - y i) i = a + ∑ i : Fin n, (a - y i) := by
          rw [Fin.sum_univ_succ]
          simp
        have hsum2 : ∑ i : Fin n, (a - y i) = n • a - ∑ i, y i := by
          rw [Finset.sum_sub_distrib]
          congr 1
          simp [Finset.sum_const, Finset.card_univ]
        rw [hsum, hsum2, hsumy]
        have heq : a + (n • a - -b) = (n + 1) • a + b := by
          rw [add_nsmul, one_nsmul]
          abel
        rw [heq, hna, zero_add]
      · intro i
        simp only [Fin.cons_zero, Fin.cons_succ]
        abel
    · intro x hx
      unfold Audit.A3348.systemS at hx
      obtain ⟨hx0, hxsum, hxdiff, _hallowed⟩ := hx
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [hx0]
      · have hex : ∃ j : Fin n, j.succ = i := ⟨i.pred hi, Fin.succ_pred i hi⟩
        obtain ⟨j, rfl⟩ := hex
        simp only [Fin.cons_succ]
        have hd := hxdiff j
        rw [hx0] at hd
        linear_combination -hd

end Sub.S3348s91
