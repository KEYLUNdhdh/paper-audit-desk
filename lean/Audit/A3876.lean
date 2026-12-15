import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3876

universe u

/- 论文中“strongly nil-clean”：幂等元与 nilpotent 之和，且二者交换。 -/
def stronglyNilClean {R : Type u} [Ring R] (x : R) : Prop :=
  ∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ Commute e n ∧ x = e + n

/- 论文中“unipotent”：x = 1 + n，n 为 nilpotent。 -/
def unipotent {R : Type u} [Ring R] (x : R) : Prop :=
  ∃ n : R, IsNilpotent n ∧ x = 1 + n

/- Lemma 2.2：一个单位是强 nil-clean 的当且仅当它是 unipotent。 -/
def claim_1 : Prop :=
  ∀ {R : Type u} [Ring R] (u : R), IsUnit u → (stronglyNilClean u ↔ unipotent u)

theorem prove_claim_1 : claim_1 := by
  intro R _ u hu
  constructor
  · rintro ⟨e, n, he, hn, hen, hu_eq⟩
    let f : R := 1 - e
    have hef : IsIdempotentElem f := he.one_sub
    have hfe : f * e = 0 := by
      rw [show f = 1 - e from rfl, sub_mul, one_mul, he.eq, sub_self]
    have hfn_comm : Commute f n := by
      rw [show f = 1 - e from rfl]
      exact (Commute.one_left n).sub_left hen
    have heu_comm : Commute e u := by
      rw [hu_eq]
      unfold Commute SemiconjBy
      calc
        e * (e + n) = e * e + e * n := by rw [mul_add]
        _ = e + n * e := by rw [he.eq, hen.eq]
        _ = (e + n) * e := by rw [add_mul, he.eq]
    have hnu_comm : Commute n u := by
      rw [hu_eq]
      unfold Commute SemiconjBy
      calc
        n * (e + n) = n * e + n * n := by rw [mul_add]
        _ = e * n + n * n := by rw [hen.eq]
        _ = (e + n) * n := by rw [add_mul]
    have hfu_comm : Commute f u := by
      rw [show f = 1 - e from rfl]
      exact (Commute.one_left u).sub_left heu_comm
    let U : Rˣ := hu.unit
    have hUval : (U : R) = u := hu.unit_spec
    have hfU_comm : Commute f (U : R) := by simpa [hUval] using hfu_comm
    have hnU_comm : Commute n (U : R) := by simpa [hUval] using hnu_comm
    have hfUinv_comm : Commute f (↑U⁻¹ : R) := hfU_comm.units_inv_right
    have hnUinv_comm : Commute n (↑U⁻¹ : R) := hnU_comm.units_inv_right
    have hfnUinv_comm : Commute (f * n) (↑U⁻¹ : R) :=
      hfUinv_comm.mul_left hnUinv_comm
    have hf_eq : f = (f * n) * (↑U⁻¹ : R) := by
      calc
        f = f * 1 := by rw [mul_one]
        _ = f * ((U : R) * (↑U⁻¹ : R)) := by simp
        _ = (f * (U : R)) * (↑U⁻¹ : R) := by rw [mul_assoc]
        _ = (f * u) * (↑U⁻¹ : R) := by rw [hUval]
        _ = (f * (e + n)) * (↑U⁻¹ : R) := by rw [hu_eq]
        _ = (f * e + f * n) * (↑U⁻¹ : R) := by rw [mul_add]
        _ = (f * n) * (↑U⁻¹ : R) := by rw [hfe, zero_add]
    have hfn_nil : IsNilpotent (f * n) := hfn_comm.isNilpotent_mul_left hn
    have hf_nil : IsNilpotent f := by
      rw [hf_eq]
      exact hfnUinv_comm.isNilpotent_mul_right hfn_nil
    have hf_zero : f = 0 := hef.eq_zero_of_isNilpotent hf_nil
    have he_one : e = 1 := by
      have hsub : (1 : R) - e = 0 := by simpa [f] using hf_zero
      exact (sub_eq_zero.mp hsub).symm
    refine ⟨n, hn, ?_⟩
    simpa [he_one] using hu_eq
  · rintro ⟨n, hn, hu_eq⟩
    refine ⟨1, n, ?_, hn, ?_, hu_eq⟩
    · exact IsIdempotentElem.one
    · exact Commute.one_left n

end Audit.A3876
