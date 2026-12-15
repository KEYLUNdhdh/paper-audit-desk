import Mathlib
import Audit.A3829

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3860

open Audit.A3829

theorem prove_claim_1 : Audit.A3829.claim_1 := by
  intro S A _ _ _ _ M π β μ q0 γ k hπ hβ hβpos hμ hγ0 hγ1 hk hμne past
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- Dprev at level k' with the original `past` sequence (independent of the updated α)
  set Dprev : S → ℝ := fun s' =>
    PolicyExp (π k' s') (CQLIter M π β μ γ past q0 k' s')
      - PolicyExp (π k' s') (TrueIterSeq M π γ q0 k' s') with hDprev
  set Δ : S → ℝ := fun s => ∑ a, (μ (k' + 1) s a - β s a) ^ 2 / β s a with hΔdef
  set Bv : S → ℝ := fun s => ∑ a, (β s a - μ (k' + 1) s a)
    * (γ * ∑ s', M.trans s a s' * Dprev s') with hBvdef
  have hΔpos : ∀ s, 0 < Δ s := by
    intro s
    have hex : ∃ a, μ (k' + 1) s a ≠ β s a := by
      by_contra hcon
      push Not at hcon
      exact hμne s (funext hcon)
    obtain ⟨a₀, ha₀⟩ := hex
    apply Finset.sum_pos' (fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hβpos s a)))
    exact ⟨a₀, Finset.mem_univ a₀,
      div_pos (pow_two_pos_of_ne_zero (sub_ne_zero.mpr ha₀)) (hβpos s a₀)⟩
  refine ⟨(∑ s, |Bv s| / Δ s) + 1, ?_⟩
  intro α hα αseq s
  have hαseqk : Function.update past (k' + 1) α (k' + 1) = α :=
    Function.update_self _ _ _
  have hαseqne : ∀ n : ℕ, n ≠ k' + 1 → Function.update past (k' + 1) α n = past n :=
    fun n hn => Function.update_of_ne hn _ _
  have hindep : ∀ n : ℕ, n ≤ k' →
      CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 n
        = CQLIter M π β μ γ past q0 n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n ≤ k' := by omega
      simp only [CQLIter]
      rw [ih hn', hαseqne (n + 1) (by omega)]
  have hgap : (PolicyExp (β s) (CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 (k' + 1) s)
        - PolicyExp (μ (k' + 1) s) (CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 (k' + 1) s))
      - (PolicyExp (β s) (TrueIterSeq M π γ q0 (k' + 1) s)
        - PolicyExp (μ (k' + 1) s) (TrueIterSeq M π γ q0 (k' + 1) s))
      = Bv s + α * Δ s := by
    have hpt : ∀ a : A,
        CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 (k' + 1) s a
          - TrueIterSeq M π γ q0 (k' + 1) s a
        = γ * ∑ s', M.trans s a s' * Dprev s'
          - α * ((μ (k' + 1) s a - β s a) / β s a) := by
      intro a
      have hsumdiff : (∑ s', M.trans s a s'
            * PolicyExp (π k' s') (CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 k' s'))
          - (∑ s', M.trans s a s'
            * PolicyExp (π k' s') (TrueIterSeq M π γ q0 k' s'))
          = ∑ s', M.trans s a s' * Dprev s' := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s' _
        rw [hindep k' le_rfl]
        simp only [hDprev]
        ring
      simp only [CQLIter, TrueIterSeq, Bellman, PolicyExp]
      simp only [PolicyExp] at hsumdiff
      rw [hαseqk] at *
      linear_combination γ * hsumdiff
    have hgap1 : (PolicyExp (β s) (CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 (k' + 1) s)
          - PolicyExp (μ (k' + 1) s) (CQLIter M π β μ γ (Function.update past (k' + 1) α) q0 (k' + 1) s))
        - (PolicyExp (β s) (TrueIterSeq M π γ q0 (k' + 1) s)
          - PolicyExp (μ (k' + 1) s) (TrueIterSeq M π γ q0 (k' + 1) s))
        = ∑ a, (β s a - μ (k' + 1) s a)
          * (γ * ∑ s', M.trans s a s' * Dprev s'
            - α * ((μ (k' + 1) s a - β s a) / β s a)) := by
      simp only [PolicyExp, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← hpt a]
      ring
    rw [hgap1]
    have hterm : ∀ a : A, (β s a - μ (k' + 1) s a)
        * (γ * ∑ s', M.trans s a s' * Dprev s'
          - α * ((μ (k' + 1) s a - β s a) / β s a))
        = (β s a - μ (k' + 1) s a) * (γ * ∑ s', M.trans s a s' * Dprev s')
          + α * ((μ (k' + 1) s a - β s a) ^ 2 / β s a) := by
      intro a
      have hβa : β s a ≠ 0 := ne_of_gt (hβpos s a)
      field_simp
      ring
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hsingle : |Bv s| / Δ s ≤ ∑ t, |Bv t| / Δ t :=
    Finset.single_le_sum (fun t _ => div_nonneg (abs_nonneg _) (le_of_lt (hΔpos t)))
      (Finset.mem_univ s)
  have hαΔ : |Bv s| < α * Δ s := by
    have h1 : |Bv s| / Δ s < α := by linarith
    exact (div_lt_iff₀ (hΔpos s)).mp h1
  have hpos : 0 < Bv s + α * Δ s := by
    have := neg_lt_of_abs_lt hαΔ
    linarith
  linarith [hgap]

end Sub.S3860
