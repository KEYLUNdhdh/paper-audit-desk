import Mathlib
import Audit.A3348
import Audit.A3348s90

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s90

open Finset Matrix

theorem aux_mul_self {p k : ℕ} (i0 : Fin k) (x : Fin k → ZMod p) :
    (Audit.A3348s90.coeffMat p k i0 *ᵥ x) i0 = ∑ j, x j := by
  simp [Matrix.mulVec, dotProduct, Audit.A3348s90.coeffMat]

theorem aux_mul_ne {p k : ℕ} {i0 i : Fin k} (hi : i ≠ i0) (x : Fin k → ZMod p) :
    (Audit.A3348s90.coeffMat p k i0 *ᵥ x) i = x i0 - x i := by
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      j ∉ ({i0, i} : Finset (Fin k)) →
      Audit.A3348s90.coeffMat p k i0 i j * x j = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [Audit.A3348s90.coeffMat, hi, hj.1, hj.2]
  have hsum : (∑ j, Audit.A3348s90.coeffMat p k i0 i j * x j) =
      ∑ j ∈ ({i0, i} : Finset (Fin k)), Audit.A3348s90.coeffMat p k i0 i j * x j :=
    (Finset.sum_subset (Finset.subset_univ _) hzero).symm
  rw [Matrix.mulVec, dotProduct, hsum,
    Finset.sum_pair (fun h => hi h.symm)]
  simp [Audit.A3348s90.coeffMat, hi, sub_eq_add_neg]

theorem aux_rank {p k : ℕ} [Fact p.Prime] (i0 : Fin k) (hdvd : p ∣ k) :
    Matrix.rank (Audit.A3348s90.coeffMat p k i0) = k - 1 := by
  have hcast : (k : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p k).mpr hdvd
  set v : Fin k → ZMod p := fun _ => 1 with hvdef
  have hvne : v ≠ 0 := by
    intro hv
    have h := congrFun hv i0
    simp [hvdef] at h
  have hv0 : Matrix.mulVecLin (Audit.A3348s90.coeffMat p k i0) v = 0 := by
    funext i
    simp only [Matrix.mulVecLin_apply, Pi.zero_apply]
    by_cases hi : i = i0
    · subst hi
      rw [aux_mul_self]
      simp [hvdef, Finset.sum_const, Finset.card_univ, hcast]
    · rw [aux_mul_ne hi]
      simp [hvdef]
  have hker : LinearMap.ker (Matrix.mulVecLin (Audit.A3348s90.coeffMat p k i0)) =
      Submodule.span (ZMod p) {v} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hfx : ∀ i, (Audit.A3348s90.coeffMat p k i0 *ᵥ x) i = 0 := by
        intro i
        have h := congrFun hx i
        simpa [Matrix.mulVecLin_apply] using h
      rw [Submodule.mem_span_singleton]
      refine ⟨x i0, ?_⟩
      funext i
      by_cases hi : i = i0
      · subst hi
        simp [hvdef]
      · have h := hfx i
        rw [aux_mul_ne hi] at h
        have hxi : x i = x i0 := by
          have := sub_eq_zero.mp h
          exact this.symm
        simp [hvdef, Pi.smul_apply, hxi]
    · intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [LinearMap.mem_ker, map_smul, hv0, smul_zero]
  have hkerfin : Module.finrank (ZMod p)
      (LinearMap.ker (Matrix.mulVecLin (Audit.A3348s90.coeffMat p k i0))) = 1 := by
    rw [hker]
    exact finrank_span_singleton hvne
  have hnull := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (Audit.A3348s90.coeffMat p k i0))
  rw [hkerfin] at hnull
  have hfin : Module.finrank (ZMod p) (Fin k → ZMod p) = k := by simp
  rw [hfin] at hnull
  have hkpos : 0 < k := by
    have h := i0.isLt
    omega
  show Module.finrank (ZMod p)
      (LinearMap.range (Matrix.mulVecLin (Audit.A3348s90.coeffMat p k i0))) = k - 1
  omega

theorem aux_system {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]
    {n : ℕ} {b : F} {y : Fin n → F} (hdvd : p ∣ n + 1) :
    ((∃ x : Fin (n + 1) → F, Audit.A3348.systemS b x y) ↔
      (∑ i, y i) = -b ∧ Audit.A3348.allowedYS y) := by
  have hn0 : ((n + 1 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (n + 1)).mpr hdvd
  have hn0' : (n : F) + 1 = 0 := by
    have h := hn0
    push_cast at h
    exact h
  constructor
  · rintro ⟨x, hsum, hdiff, hallow⟩
    refine ⟨?_, hallow⟩
    have hxsucc : ∀ i, x i.succ = x 0 - y i := by
      intro i
      have hi := hdiff i
      linear_combination -hi
    rw [Fin.sum_univ_succ] at hsum
    rw [Finset.sum_congr rfl (fun i _ => hxsucc i),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hz : ((n : F) + 1) * x 0 = 0 := by rw [hn0']; simp
    linear_combination -hsum + hz
  · rintro ⟨hsumy, hallow⟩
    refine ⟨Fin.cons 0 (fun i => -y i), ?_, ?_, hallow⟩
    · rw [Fin.sum_univ_succ]
      simp [Finset.sum_neg_distrib, hsumy]
    · intro i
      simp

theorem solution : Audit.A3348.claim_90 ↔ Audit.A3348s90.claim_1 := by
  constructor
  · intro _
    intro p _ k i0 hdvd
    exact aux_rank i0 hdvd
  · intro _
    intro F _ _ p _ n b y hdvd
    exact aux_system hdvd

end Sub.S3348s90
