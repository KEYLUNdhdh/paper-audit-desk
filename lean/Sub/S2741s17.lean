import Mathlib
import Audit.A2741
import Audit.A2741s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2741s17

open scoped BigOperators

theorem solution : Audit.A2741.claim_17 ↔ Audit.A2741s17.claim_1 := by
  have hdual : ∀ {F : Type} [Field F] {n : ℕ} (t : ℕ) (C : Submodule F (Fin n → F)),
      Audit.A2741.dual t C = Audit.A2741s17.hermOrth t C := by
    intro F _ n t C
    ext x
    have hlin : ∀ u : Fin n → F, Audit.A2741s17.hermLin t u x = ∑ i, (u i) ^ t * x i := by
      intro u
      simp [Audit.A2741s17.hermLin]
    simp only [Audit.A2741s17.hermOrth, Submodule.mem_iInf, LinearMap.mem_ker, hlin]
    constructor
    · intro hx u hu
      have hsum : (∑ i, (u i) ^ t * x i) = ∑ j, x j * (u j) ^ t := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      rw [hsum]
      exact hx u hu
    · intro hx y hy
      have hsum : (∑ j, x j * (y j) ^ t) = ∑ i, (y i) ^ t * x i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      rw [hsum]
      exact hx y hy
  have hgrs : ∀ {F : Type} [Field F] {n : ℕ} (k : ℕ) (γ w : Fin n → F),
      Audit.A2741.grs k γ w = Audit.A2741s17.GRS γ w k := by
    intro F _ n k γ w
    rfl
  have hdim_eq : ∀ {F : Type} [Field F] {n : ℕ} (q k : ℕ) (γ w : Fin n → F),
      Audit.A2741.hdim q (Audit.A2741.grs k γ w) = Audit.A2741s17.hullDimGRS q γ w k := by
    intro F _ n q k γ w
    unfold Audit.A2741.hdim Audit.A2741s17.hullDimGRS
    rw [hgrs k γ w, hdual q]
  have hSeq_eq : ∀ {F : Type} [Field F] {n : ℕ} (q : ℕ) (γ w : Fin n → F) (k : ℕ),
      Audit.A2741.hSeq q γ w k = (Audit.A2741s17.hullDimGRS q γ w k : ℤ) := by
    intro F _ n q γ w k
    unfold Audit.A2741.hSeq
    rw [hdim_eq q k γ w]
  have hpp_of_nat : ∀ q : ℕ, Audit.A2741s17.IsPrimePowNat q → IsPrimePow q := by
    intro q hq
    obtain ⟨p, e, hp, he, heq⟩ := hq
    exact ⟨p, e, hp.prime, he, heq.symm⟩
  have hpp_to_nat : ∀ q : ℕ, IsPrimePow q → Audit.A2741s17.IsPrimePowNat q := by
    intro q hq
    obtain ⟨p, e, hp, he, heq⟩ := hq
    exact ⟨p, e, Nat.prime_iff.mpr hp, he, heq.symm⟩
  have hpp_sq : ∀ q : ℕ, IsPrimePow q → IsPrimePow (q ^ 2) := by
    intro q hq
    obtain ⟨p, e, hp, he, heq⟩ := hq
    refine ⟨p, e * 2, hp, Nat.mul_pos he (by norm_num), ?_⟩
    rw [pow_mul, heq]
  constructor
  · intro h17 q r n hq2 hqpp hr1 hrle hcop hlen K _ _ hcard
    have hppq : IsPrimePow q := hpp_of_nat q hqpp
    obtain ⟨γ, w, hnodes, hsteps⟩ := h17 q n r K hppq hq2 ⟨hpp_sq q hppq, hcard⟩ ⟨hr1, hrle, hlen⟩ hcop
    refine ⟨γ, w, hnodes.1, hnodes.2, ?_, ?_⟩
    · have h0 : (Audit.A2741s17.hullDimGRS q γ w 0 : ℤ) = 0 := by
        rw [← hSeq_eq q γ w 0]
        exact hsteps.1
      exact_mod_cast h0
    · intro k hk1 hkn
      obtain ⟨i, hi0, hi1, hi2, hA, hB, hC⟩ := hsteps.2 k hk1 hkn
      refine ⟨i, hi0, hi1, hi2, ?_, ?_, ?_⟩
      · intro hkEq
        have h := hA hkEq
        rwa [hSeq_eq q γ w k, hSeq_eq q γ w (k - 1)] at h
      · intro hlt
        have h := hB hlt.1 hlt.2
        rwa [hSeq_eq q γ w k, hSeq_eq q γ w (k - 1)] at h
      · intro hlt
        have h := hC hlt.1 hlt.2
        rw [← hSeq_eq q γ w k, ← hSeq_eq q γ w (k - 1)]
        exact h
  · intro h1 q n r F _ _ hpp hq2 halph hlen hcop
    obtain ⟨hr1, hrle, hdisj⟩ := hlen
    obtain ⟨γ, w, hne, hinj, h0, hstep⟩ := h1 q r n hq2 (hpp_to_nat q hpp) hr1 hrle hcop hdisj F halph.2
    refine ⟨γ, w, ⟨hne, hinj⟩, ⟨?_, ?_⟩⟩
    · rw [hSeq_eq q γ w 0, h0]
      simp
    · intro k hk1 hkn
      obtain ⟨i, hi0, hi1, hi2, hA, hB, hC⟩ := hstep k hk1 hkn
      refine ⟨i, hi0, hi1, hi2, ?_, ?_, ?_⟩
      · intro hkEq
        have h := hA hkEq
        rwa [hSeq_eq q γ w k, hSeq_eq q γ w (k - 1)]
      · intro hlt hle
        have h := hB ⟨hlt, hle⟩
        rwa [hSeq_eq q γ w k, hSeq_eq q γ w (k - 1)]
      · intro hlt hle
        have h := hC ⟨hlt, hle⟩
        rwa [hSeq_eq q γ w k, hSeq_eq q γ w (k - 1)]

end Sub.S2741s17
