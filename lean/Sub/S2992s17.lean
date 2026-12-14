import Mathlib
import Audit.A2992
import Audit.A2992s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2992s17

lemma grs_eq {F : Type} [Field F] {n : ℕ} (k : ℕ) (γ w : Fin n → F) :
    Audit.A2992.grs k γ w = Audit.A2992s17.GRS γ w k := by
  have hfun : (fun i : Fin k => Audit.A2992.vand k γ w i) =
      (fun j : Fin k => fun i : Fin n => γ i * w i ^ (j : ℕ)) := by
    funext i j
    simp [Audit.A2992.vand]
  unfold Audit.A2992.grs Audit.A2992s17.GRS
  rw [hfun]

lemma dual_eq {F : Type} [Field F] {n : ℕ} (q : ℕ) (C : Audit.A2992.Code F n) :
    Audit.A2992.dual q C = Audit.A2992s17.hermOrth q C := by
  ext x
  simp only [Audit.A2992.dual, Audit.A2992s17.hermOrth, Submodule.mem_iInf,
    LinearMap.mem_ker, Audit.A2992s17.hermLin, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    Submodule.mem_mk, Set.mem_setOf_eq]
  constructor
  · intro hx u hu
    rw [← hx u hu]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro hx u hu
    rw [← hx u hu]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma hull_eq {F : Type} [Field F] {n : ℕ} (q : ℕ) (γ w : Fin n → F) (k : ℕ) :
    Audit.A2992s17.hullDimGRS q γ w k = Audit.A2992.hdim q (Audit.A2992.grs k γ w) := by
  unfold Audit.A2992s17.hullDimGRS Audit.A2992.hdim
  rw [← grs_eq, ← dual_eq]

lemma hull_int_eq {F : Type} [Field F] {n : ℕ} (q : ℕ) (γ w : Fin n → F) (k : ℕ) :
    (Audit.A2992s17.hullDimGRS q γ w k : ℤ) = Audit.A2992.hSeq q γ w k := by
  unfold Audit.A2992.hSeq
  rw [hull_eq]

theorem solution : Audit.A2992.claim_17 ↔ Audit.A2992s17.claim_1 := by
  constructor
  · intro h
    intro q r n hq2 hppNat hr1 hr2 hcop hn K _ _ hcard
    have hpp : IsPrimePow q := by
      obtain ⟨p, e, hp, he, hpe⟩ := hppNat
      exact ⟨p, e, Nat.prime_iff.mp hp, he, by rw [← hpe]⟩
    have hppsq : IsPrimePow (q ^ 2) := by
      obtain ⟨p, e, hp, he, hpe⟩ := hppNat
      refine ⟨p, e + e, Nat.prime_iff.mp hp, by omega, ?_⟩
      rw [pow_add, ← hpe, pow_two]
    have halpha : Audit.A2992.alphabet K (q ^ 2) := ⟨hppsq, hcard⟩
    have hlen : Audit.A2992.lengthChoice q n r := ⟨hr1, hr2, hn⟩
    obtain ⟨γ, w, hnodes, hsteps⟩ := h q n r K hpp hq2 halpha hlen hcop
    refine ⟨γ, w, hnodes.1, hnodes.2, ?_, ?_⟩
    · have hz : (Audit.A2992s17.hullDimGRS q γ w 0 : ℤ) = 0 := by
        rw [hull_int_eq]
        exact hsteps.1
      exact_mod_cast hz
    · intro k hk1 hkn
      obtain ⟨i, hi0, hlt, hle, hstep1, hstep2, hstep3⟩ := hsteps.2 k hk1 hkn
      refine ⟨i, hi0, hlt, hle, ?_, ?_, ?_⟩
      · intro hk
        simp only [hull_int_eq]
        exact hstep1 hk
      · intro hk
        simp only [hull_int_eq]
        exact hstep2 hk.1 hk.2
      · intro hk
        simp only [hull_int_eq]
        exact hstep3 hk.1 hk.2
  · intro h
    intro q n r F _ _ hpp hq2 halpha hlen hcop
    have hppNat : Audit.A2992s17.IsPrimePowNat q := by
      obtain ⟨p, e, hp, he, hpe⟩ := hpp
      exact ⟨p, e, Nat.prime_iff.mpr hp, he, hpe.symm⟩
    obtain ⟨γ, w, hγ, hw, h0, hsteps⟩ :=
      h q r n hq2 hppNat hlen.1 hlen.2.1 hcop hlen.2.2 F halpha.2
    refine ⟨γ, w, ⟨hγ, hw⟩, ⟨?_, ?_⟩⟩
    · have hz : Audit.A2992.hSeq q γ w 0 = 0 := by
        rw [← hull_int_eq, h0]
        simp
      exact hz
    · intro k hk1 hkn
      obtain ⟨i, hi0, hlt, hle, hstep1, hstep2, hstep3⟩ := hsteps k hk1 hkn
      refine ⟨i, hi0, hlt, hle, ?_, ?_, ?_⟩
      · intro hk
        simp only [← hull_int_eq]
        exact hstep1 hk
      · intro hgt hle2
        simp only [← hull_int_eq]
        exact hstep2 ⟨hgt, hle2⟩
      · intro hgt hle2
        simp only [← hull_int_eq]
        exact hstep3 ⟨hgt, hle2⟩

end Sub.S2992s17
