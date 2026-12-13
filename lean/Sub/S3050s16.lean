import Mathlib
import Audit.A3050
import Audit.A3050s16

set_option autoImplicit false

namespace Sub.S3050s16

theorem solution : Audit.A3050.claim_16 ↔ Audit.A3050s16.claim_1 := by
  constructor
  · intro _
    intro D J d p inst Ps _hdeg
    haveI : Fact (Nat.Prime p) := inst
    have hp : Nat.Prime p := Fact.out
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have heval : ∀ (P : MvPolynomial (Fin D) ℤ) (x : Fin D → ZMod p),
        Audit.A3050s16.evalModP P p x =
          MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p)) P) := by
      intro P x
      simp [Audit.A3050s16.evalModP]
    have hcp_le : Audit.A3050s16.c_p Ps p ≤ 1 := by
      unfold Audit.A3050s16.c_p
      rw [div_le_one (by positivity)]
      have hcard : (Finset.univ.filter (fun x : Fin D → ZMod p =>
          ∀ j, Audit.A3050s16.evalModP (Ps j) p x = 0)).card ≤ p ^ D := by
        calc (Finset.univ.filter (fun x : Fin D → ZMod p =>
              ∀ j, Audit.A3050s16.evalModP (Ps j) p x = 0)).card
            ≤ Finset.univ.card := Finset.card_filter_le _ _
          _ = p ^ D := by simp [Fintype.card_fun, ZMod.card]
      exact_mod_cast hcard
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hall
      have hfilt : Finset.univ.filter (fun x : Fin D → ZMod p =>
          ∀ j, Audit.A3050s16.evalModP (Ps j) p x = 0) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro x _ j
        have h0 : MvPolynomial.map (Int.castRingHom (ZMod p)) (Ps j) = 0 := hall j
        rw [heval, h0]
        simp
      unfold Audit.A3050s16.c_p
      rw [hfilt]
      simp [Fintype.card_fun, ZMod.card, hp_ne]
    · intro hex
      obtain ⟨j, hj⟩ := hex
      have h0 : MvPolynomial.map (Int.castRingHom (ZMod p)) (Ps j) = 0 := hj
      have hempty : Finset.univ.filter (fun x : Fin D → ZMod p =>
          ∀ j, Audit.A3050s16.evalModP (Ps j) p x ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hall
        apply hall j
        rw [heval, h0]
        simp
      unfold Audit.A3050s16.c_p_compl
      rw [hempty]
      simp
    · intro hex
      obtain ⟨j, c, hc_ne, hjc⟩ := hex
      have hempty : Finset.univ.filter (fun x : Fin D → ZMod p =>
          ∀ j, Audit.A3050s16.evalModP (Ps j) p x = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hall
        have hx := hall j
        rw [heval, hjc, MvPolynomial.eval_C] at hx
        exact hc_ne hx
      unfold Audit.A3050s16.c_p
      rw [hempty]
      simp
    · intro _
      refine ⟨(p : ℝ), hp_pos, ?_⟩
      calc Audit.A3050s16.c_p Ps p ≤ 1 := hcp_le
        _ = (p : ℝ) / (p : ℝ) := (div_self hp_ne).symm
    · intro _
      refine ⟨(p : ℝ) ^ 2, by positivity, ?_⟩
      calc Audit.A3050s16.c_p Ps p ≤ 1 := hcp_le
        _ = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := (div_self (by positivity)).symm
  · intro _
    exact Audit.A3050.prove_claim_16

end Sub.S3050s16
