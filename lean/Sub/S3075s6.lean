import Mathlib
import Audit.A3075
import Audit.A3075s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3075s6

theorem solution : Audit.A3075.claim_6 ↔ Audit.A3075s6.claim_1 := by
  have hqne : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F ≠ 0 := by
    intro F _ _
    exact Fintype.card_ne_zero
  have hform : ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
      (n : ℕ) [NeZero n] (c1 c2 : ZMod n → K) (ρ : K ≃+* K) (k : ZMod n) (a : K) (i : ZMod n),
      Audit.A3075.applyEquiv (Fintype.card F) n c1 c2 ρ
          (fun r => if r = k then a else 0) i =
        Audit.A3075s6.compQ (Fintype.card F) c1
          (fun j => ρ (Audit.A3075s6.monoCoeff a k j)) c2 i := by
    intro F K _ _ _ _ _ n _ c1 c2 ρ k a i
    have hq : Fintype.card F ≠ 0 := hqne F
    have hexp : ∀ j : ZMod n, (Fintype.card F) ^ j.val ≠ 0 := fun j => pow_ne_zero _ hq
    have hinner : ∀ t : ZMod n,
        (∑ j : ZMod n, ρ (if j = k then a else 0) * c2 (t - j) ^ ((Fintype.card F) ^ j.val)) =
          ρ a * c2 (t - k) ^ ((Fintype.card F) ^ k.val) := by
      intro t
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · simp
    have hleft : Audit.A3075.applyEquiv (Fintype.card F) n c1 c2 ρ
          (fun r => if r = k then a else 0) i =
        ∑ j : ZMod n, c1 j * (ρ a) ^ ((Fintype.card F) ^ j.val) *
          c2 (i - j - k) ^ ((Fintype.card F) ^ (j.val + k.val)) := by
      unfold Audit.A3075.applyEquiv Audit.A3075.compLinPoly Audit.A3075.mapLinPoly
      apply Finset.sum_congr rfl
      intro j _
      rw [hinner (i - j), mul_pow, ← pow_mul, ← pow_add, add_comm k.val j.val]
      ring
    have hright : Audit.A3075s6.compQ (Fintype.card F) c1
          (fun j => ρ (Audit.A3075s6.monoCoeff a k j)) c2 i =
        ∑ j : ZMod n, c1 j * (ρ a) ^ ((Fintype.card F) ^ j.val) *
          c2 (i - j - k) ^ ((Fintype.card F) ^ (j.val + k.val)) := by
      unfold Audit.A3075s6.compQ Audit.A3075s6.monoCoeff
      apply Finset.sum_congr rfl
      intro j _
      have hm : (∑ m : ZMod n, ∑ s : ZMod n,
            if s + m + j = i then
              c1 j * (ρ (if m = k then a else 0)) ^ ((Fintype.card F) ^ j.val) *
                c2 s ^ ((Fintype.card F) ^ (j.val + m.val))
            else 0) =
          ∑ s : ZMod n,
            if s + k + j = i then
              c1 j * (ρ a) ^ ((Fintype.card F) ^ j.val) *
                c2 s ^ ((Fintype.card F) ^ (j.val + k.val))
            else 0 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk
          apply Finset.sum_eq_zero
          intro s _
          by_cases hs : s + m + j = i
          · rw [if_pos hs]
            have hz : (ρ (if m = k then a else 0)) ^ ((Fintype.card F) ^ j.val) = 0 := by
              rw [if_neg hmk]
              have hz2 : (0 : K) ^ ((Fintype.card F) ^ j.val) = 0 := zero_pow (hexp j)
              simp [hz2]
            rw [hz]
            simp
          · rw [if_neg hs]
        · simp
      rw [hm]
      have hs0 : (∑ s : ZMod n,
            if s + k + j = i then
              c1 j * (ρ a) ^ ((Fintype.card F) ^ j.val) *
                c2 s ^ ((Fintype.card F) ^ (j.val + k.val))
            else 0) =
          if (i - j - k) + k + j = i then
            c1 j * (ρ a) ^ ((Fintype.card F) ^ j.val) *
              c2 (i - j - k) ^ ((Fintype.card F) ^ (j.val + k.val))
          else 0 := by
        rw [Finset.sum_eq_single (i - j - k)]
        · intro s _ hsne
          rw [if_neg]
          intro hcond
          apply hsne
          linear_combination hcond
        · simp
      rw [hs0, if_pos (show (i - j - k) + k + j = i by ring)]
    rw [hleft, hright]
  have hset : ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
      (n : ℕ) [NeZero n] (c1 c2 : ZMod n → K) (ρ : K ≃+* K) (k : ZMod n),
      {i : ZMod n | ∃ a : K, Audit.A3075.applyEquiv (Fintype.card F) n c1 c2 ρ
          (fun r => if r = k then a else 0) i ≠ 0} =
        Audit.A3075s6.supportSet (Fintype.card F) c1 c2 ρ k := by
    intro F K _ _ _ _ _ n _ c1 c2 ρ k
    ext i
    simp only [Set.mem_setOf_eq]
    show (∃ a : K, Audit.A3075.applyEquiv (Fintype.card F) n c1 c2 ρ
          (fun r => if r = k then a else 0) i ≠ 0) ↔
        ∃ a : K, Audit.A3075s6.compQ (Fintype.card F) c1
          (fun j => ρ (Audit.A3075s6.monoCoeff a k j)) c2 i ≠ 0
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rwa [hform F K n c1 c2 ρ k a i] at ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rwa [hform F K n c1 c2 ρ k a i]⟩
  have hswap : ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
      (n : ℕ) [NeZero n] (c1 c2 : ZMod n → K) (ρ : K ≃+* K) (k : ZMod n),
      Audit.A3075s6.supportSet (Fintype.card F) c1 c2 ρ k =
        Audit.A3075s6.supportSet (Fintype.card F) c1 c2 (RingEquiv.refl K) k := by
    intro F K _ _ _ _ _ n _ c1 c2 ρ k
    ext i
    show (∃ a : K, Audit.A3075s6.compQ (Fintype.card F) c1
          (fun j => ρ (Audit.A3075s6.monoCoeff a k j)) c2 i ≠ 0) ↔
        ∃ a : K, Audit.A3075s6.compQ (Fintype.card F) c1
          (fun j => (RingEquiv.refl K) (Audit.A3075s6.monoCoeff a k j)) c2 i ≠ 0
    have hcomp : ∀ a : K,
        Audit.A3075s6.compQ (Fintype.card F) c1
            (fun j => ρ (Audit.A3075s6.monoCoeff a k j)) c2 i =
          Audit.A3075s6.compQ (Fintype.card F) c1
            (fun j => (RingEquiv.refl K) (Audit.A3075s6.monoCoeff (ρ a) k j)) c2 i := by
      intro a
      have hfun : (fun j => ρ (Audit.A3075s6.monoCoeff a k j)) =
          (fun j => (RingEquiv.refl K) (Audit.A3075s6.monoCoeff (ρ a) k j)) := by
        funext j
        by_cases hj : j = k <;> simp [hj, Audit.A3075s6.monoCoeff]
      rw [hfun]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨ρ a, by rwa [hcomp a] at ha⟩
    · rintro ⟨b, hb⟩
      refine ⟨ρ.symm b, ?_⟩
      rw [hcomp (ρ.symm b)]
      simpa using hb
  constructor
  · intro h6
    intro F K _ _ _ _ _ n _ hn hfin L1 L2 c1 c2 _ _ ρ _ k kbar _ _
    have h6' := h6 F K n hn hfin c1 c2 ρ ((k : ZMod n)) ((kbar : ZMod n))
    dsimp only at h6'
    rw [← hset F K n c1 c2 ρ ((kbar : ZMod n)), ← hset F K n c1 c2 ρ ((k : ZMod n))]
    have hfun : (fun i : ZMod n => i + (((kbar : ZMod n)) - ((k : ZMod n)))) =
        (fun i : ZMod n => i + ((kbar : ZMod n)) - ((k : ZMod n))) := by
      funext i
      ring
    rw [hfun]
    exact h6'
  · intro h1
    intro K L _ _ _ _ _ n hn
    haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    dsimp only
    intro hfin c1 c2 ρ k kbar
    have h1' := h1 K L n hn hfin
      (fun x => ∑ i, c1 i * x ^ ((Fintype.card K) ^ i.val))
      (fun x => ∑ i, c2 i * x ^ ((Fintype.card K) ^ i.val))
      c1 c2 (fun x => rfl) (fun x => rfl)
      (RingEquiv.refl L) (fun x => rfl) k.val kbar.val (ZMod.val_lt k) (ZMod.val_lt kbar)
    have hkcast : ((k.val : ℕ) : ZMod n) = k := by simp
    have hkbarcast : ((kbar.val : ℕ) : ZMod n) = kbar := by simp
    rw [hkcast, hkbarcast] at h1'
    rw [hset K L n c1 c2 ρ kbar, hset K L n c1 c2 ρ k,
      hswap K L n c1 c2 ρ kbar, hswap K L n c1 c2 ρ k]
    have hfun : (fun i : ZMod n => i + kbar - k) =
        (fun i : ZMod n => i + (kbar - k)) := by
      funext i
      ring
    rw [hfun]
    exact h1'

end Sub.S3075s6
