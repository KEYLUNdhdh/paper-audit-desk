import Mathlib
import Audit.A3475
import Audit.A3475s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3475s6

theorem solution : Audit.A3475.claim_6 ↔ Audit.A3475s6.claim_1 := by
  constructor
  · intro h6 m k K _ _ hcard γ c hγ hc1 hc2
    by_cases hm : m = 0
    · subst hm
      norm_num at hcard
      obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.mp hcard
      have h01 : (0 : K) = 1 := (hx0 0).trans (hx0 1).symm
      exact (zero_ne_one h01).elim
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      letI : DecidableEq K := Classical.decEq K
      have hunif := h6 k m hmpos K hcard γ c hγ hc1 hc2
      unfold Audit.A3475.cDiffUniformity at hunif
      have hle : ∀ a b : K, Audit.A3475.cDiffCount (fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) c a b ≤ 1 := by
        intro a b
        have h := Finset.le_sup (s := Finset.univ) (f := fun ab : K × K => Audit.A3475.cDiffCount (fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) c ab.1 ab.2) (Finset.mem_univ (a, b))
        rw [hunif] at h
        exact h
      intro a
      have hinj : Function.Injective (fun x : K => Audit.A3475s6.polyF m k γ (x + a) - c * Audit.A3475s6.polyF m k γ x) := by
        intro x y hxy
        by_contra hne
        have hle1 := hle a ((fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) (x + a) - c * (fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) x)
        have h2 : 2 ≤ Audit.A3475.cDiffCount (fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) c a ((fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) (x + a) - c * (fun x : K => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) x) := by
          unfold Audit.A3475.cDiffCount
          apply Finset.one_lt_card.mpr
          refine ⟨x, ?_, y, ?_, hne⟩
          · simp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hxy.symm
        omega
      exact Finite.injective_iff_bijective.mp hinj
  · intro h1 k m _ F _ _ _ hcard γ c d hγ hc1 hc2
    have hbij := h1 m k F hcard γ c hγ hc1 hc2
    have hall : ∀ a b : F, Audit.A3475.cDiffCount (fun x : F => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) c a b = 1 := by
      intro a b
      have hb := hbij a
      obtain ⟨x0, hx0⟩ := hb.2 b
      have hfilter : Finset.univ.filter (fun x : F => (fun x : F => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) (x + a) - c * (fun x : F => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) x = b) = {x0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx
          apply hb.1
          exact hx.trans hx0.symm
        · intro hx
          subst hx
          exact hx0
      unfold Audit.A3475.cDiffCount
      rw [hfilter]
      simp
    unfold Audit.A3475.cDiffUniformity
    apply le_antisymm
    · apply Finset.sup_le
      rintro ⟨a, b⟩ _
      exact le_of_eq (hall a b)
    · have h := Finset.le_sup (s := Finset.univ) (f := fun ab : F × F => Audit.A3475.cDiffCount (fun x : F => x + γ * Audit.A3475.absTrace 2 (2 * m) (x ^ (2 ^ k + 1))) c ab.1 ab.2) (Finset.mem_univ (0, 0))
      rw [hall 0 0] at h
      exact h

end Sub.S3475s6
