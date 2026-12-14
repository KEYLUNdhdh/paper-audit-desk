import Mathlib
import Audit.A2710
import Audit.A2710s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s12

theorem solution : Audit.A2710.claim_12 ↔ Audit.A2710s12.claim_1 := by
  constructor
  · intro h n hn a b ha hb C τ hτ η hη
    have hC : ∀ i j, 0 ≤ C i j + ∑ i, ∑ j, |C i j| := by
      intro i j
      have h1 : |C i j| ≤ ∑ j, |C i j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (C i j)) (Finset.mem_univ j)
      have h2 : ∑ j, |C i j| ≤ ∑ i, ∑ j, |C i j| :=
        Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (C i j)))
          (Finset.mem_univ i)
      have h3 := neg_abs_le (C i j)
      linarith
    obtain ⟨μ, hμ, h1⟩ :=
      h n ⟨a, b, fun i j => C i j + ∑ i, ∑ j, |C i j|, τ, hn, ha, hb, hC, hτ⟩ η hη
    refine ⟨μ, hμ, ?_⟩
    intro X Y hX hY t ht0 ht1
    have h2 : Audit.A2710.Ug
        ⟨a, b, fun i j => C i j + ∑ i, ∑ j, |C i j|, τ, hn, ha, hb, hC, hτ⟩ η
        (fun i j => t * X i j + (1 - t) * Y i j) ≤
        t * Audit.A2710.Ug
          ⟨a, b, fun i j => C i j + ∑ i, ∑ j, |C i j|, τ, hn, ha, hb, hC, hτ⟩ η X +
        (1 - t) * Audit.A2710.Ug
          ⟨a, b, fun i j => C i j + ∑ i, ∑ j, |C i j|, τ, hn, ha, hb, hC, hτ⟩ η Y -
        μ / 2 * t * (1 - t) * (∑ i, ∑ j, (X i j - Y i j) ^ 2) :=
      h1 X Y hX hY t ht0 ht1
    have key : ∀ Z : Fin n → Fin n → ℝ,
        Audit.A2710.Ug ⟨a, b, fun i j => C i j + ∑ i, ∑ j, |C i j|, τ, hn, ha, hb, hC, hτ⟩ η Z
          = Audit.A2710s12.gFun C a b τ η Z
            + (∑ i, ∑ j, |C i j|) * (∑ i, ∑ j, Z i j) := by
      intro Z
      have hcost : ∑ i, ∑ j, (C i j + ∑ i, ∑ j, |C i j|) * Z i j
          = (∑ i, ∑ j, C i j * Z i j)
            + (∑ i, ∑ j, |C i j|) * (∑ i, ∑ j, Z i j) := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold Audit.A2710.Ug Audit.A2710.Uf Audit.A2710.Ucost Audit.A2710.UK
        Audit.A2710.Ukl Audit.A2710.Urows Audit.A2710.Ucols Audit.A2710.UH
        Audit.A2710s12.gFun Audit.A2710s12.innerM Audit.A2710s12.entH
        Audit.A2710s12.KLvec Audit.A2710s12.rowSum Audit.A2710s12.colSum
      dsimp only
      rw [hcost]
      ring
    have hT : (∑ i, ∑ j, (t * X i j + (1 - t) * Y i j))
        = t * (∑ i, ∑ j, X i j) + (1 - t) * (∑ i, ∑ j, Y i j) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [key (fun i j => t * X i j + (1 - t) * Y i j), key X, key Y, hT] at h2
    linarith
  · intro h m P η hη
    obtain ⟨μ, hμ, h1⟩ := h m P.size P.a P.b P.pa P.pb P.cost P.τ P.pt η hη
    refine ⟨μ, hμ, ?_⟩
    intro X Y hX hY t ht0 ht1
    have h2 := h1 X Y hX hY t ht0 ht1
    have key : ∀ Z : Fin m → Fin m → ℝ,
        Audit.A2710.Ug P η Z = Audit.A2710s12.gFun P.cost P.a P.b P.τ η Z := by
      intro Z
      unfold Audit.A2710.Ug Audit.A2710.Uf Audit.A2710.Ucost Audit.A2710.UK
        Audit.A2710.Ukl Audit.A2710.Urows Audit.A2710.Ucols Audit.A2710.UH
        Audit.A2710s12.gFun Audit.A2710s12.innerM Audit.A2710s12.entH
        Audit.A2710s12.KLvec Audit.A2710s12.rowSum Audit.A2710s12.colSum
      ring
    rw [key (Audit.A2710.Umix t X Y), key X, key Y]
    exact h2

end Sub.S2710s12
