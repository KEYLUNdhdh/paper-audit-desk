import Mathlib
import Audit.A2670
import Audit.A2670s1

set_option autoImplicit false

namespace Sub.S2670s1

theorem solution : Audit.A2670.claim_1 ↔ Audit.A2670s1.claim_1 := by
  refine ⟨fun _ => ?_, fun _ => Audit.A2670.prove_claim_1⟩
  intro a b c r1 r2 r3 Y S N Z G1 G2 mu hmu X C U1 U2 U3 hU1 hU2 hU3 hX
  have hmune : mu ≠ 0 := ne_of_gt hmu
  have hdiff : ∀ T1 T2 : Audit.A2670s1.Tensor3 a b c,
      Audit.A2670s1.objective1 Y T1 S N Z G1 G2 mu - Audit.A2670s1.objective1 Y T2 S N Z G1 G2 mu =
      mu * Audit.A2670s1.frobSq (fun i j k => T1 i j k - (1 / 2 : ℝ) * (Y i j k - S i j k - N i j k + Z i j k + (G1 i j k - G2 i j k) / mu)) - mu * Audit.A2670s1.frobSq (fun i j k => T2 i j k - (1 / 2 : ℝ) * (Y i j k - S i j k - N i j k + Z i j k + (G1 i j k - G2 i j k) / mu)) := by
    intro T1 T2
    unfold Audit.A2670s1.objective1 Audit.A2670s1.innerTensor Audit.A2670s1.frobSq
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    field_simp [hmune]
    ring
  constructor
  · intro h C' U1' U2' U3' hU1' hU2' hU3'
    have hle := h (Audit.A2670s1.tucker3 C' U1' U2' U3') C' U1' U2' U3' hU1' hU2' hU3' rfl
    rw [hX] at hle
    have hd := hdiff (Audit.A2670s1.tucker3 C U1 U2 U3) (Audit.A2670s1.tucker3 C' U1' U2' U3')
    unfold Audit.A2670s1.objective2
    linarith
  · intro h X' C' U1' U2' U3' hU1' hU2' hU3' hXeq
    have hle := h C' U1' U2' U3' hU1' hU2' hU3'
    unfold Audit.A2670s1.objective2 at hle
    have hd := hdiff (Audit.A2670s1.tucker3 C U1 U2 U3) (Audit.A2670s1.tucker3 C' U1' U2' U3')
    rw [hX, hXeq]
    linarith

end Sub.S2670s1
