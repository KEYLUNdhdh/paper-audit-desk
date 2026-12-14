import Mathlib
import Audit.A3539
import Audit.A3539s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s2

private lemma isUnit_of_isUnit_map_aux {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (hf : Function.Injective f) {p : Polynomial K}
    (hu : IsUnit (p.map f)) : IsUnit p := by
  have hmapne : p.map f ≠ 0 := fun h0 => hu.ne_zero (by rw [h0])
  have hne : p ≠ 0 := fun h0 => hmapne (by rw [h0, Polynomial.map_zero])
  have hdeg : p.natDegree = 0 := by
    obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp hu
    have h1 : (p.map f).natDegree = 0 := by rw [← hCr, Polynomial.natDegree_C]
    rwa [Polynomial.natDegree_map_eq_of_injective hf p] at h1
  have hcoeff : p.coeff 0 ≠ 0 := by
    intro hc
    exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, Polynomial.C_0])
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff)

private lemma irreducible_map_aux {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {p : Polynomial K} (hp : Irreducible p) :
    Irreducible (p.map e.toRingHom) := by
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id K := by
    ext x
    simp
  rcases hp with ⟨hpu, hpfac⟩
  refine ⟨?_, ?_⟩
  · intro hu
    exact hpu (isUnit_of_isUnit_map_aux e.toRingHom e.injective hu)
  · intro a b hab
    have h1 : (p.map e.toRingHom).map e.symm.toRingHom = p := by
      rw [Polynomial.map_map, hcomp, Polynomial.map_id]
    rw [hab, Polynomial.map_mul] at h1
    rcases hpfac h1.symm with hu | hu
    · exact Or.inl (isUnit_of_isUnit_map_aux e.symm.toRingHom e.symm.injective hu)
    · exact Or.inr (isUnit_of_isUnit_map_aux e.symm.toRingHom e.symm.injective hu)

private lemma sparsePred_map_aux {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {n : ℕ} (h : Audit.A3539.sparsePred L n) :
    Audit.A3539.sparsePred K n := by
  intro g hgirr hgdvd
  have hmapX : ((Polynomial.X ^ n - 1 : Polynomial K)).map e.toRingHom =
      (Polynomial.X ^ n - 1 : Polynomial L) := by
    simp
  have hdvd : g.map e.toRingHom ∣ (Polynomial.X ^ n - 1 : Polynomial L) := by
    rw [← hmapX]
    exact Polynomial.map_dvd e.toRingHom hgdvd
  have hcard := h (g.map e.toRingHom) (irreducible_map_aux e hgirr) hdvd
  rwa [Polynomial.support_map_of_injective g e.injective] at hcard

theorem solution : Audit.A3539.claim_2 ↔ Audit.A3539s2.claim_1 := by
  constructor
  · intro h2
    intro q r e K _ _ hr hrodd he hq hcard
    classical
    haveI : Fintype K := Fintype.ofFinite K
    have hfin := h2 r e (ULift K) hr hrodd (by omega)
      (by rw [Nat.card_ulift, hcard, hq])
    refine Set.Finite.subset hfin ?_
    intro p hp
    obtain ⟨hpprime, hpthree⟩ := hp
    obtain ⟨_hppos, hpforall⟩ := hpthree
    refine ⟨hpprime, ?_⟩
    apply sparsePred_map_aux ULift.ringEquiv
    intro g hgirr hgdiv
    exact hpforall g hgirr hgdiv
  · intro _hs2
    exact Audit.A3539.prove_claim_2

end Sub.S3539s2
