import Mathlib
import Audit.A3004
import Audit.A3004s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s11

theorem solution : Audit.A3004.claim_11 ↔ Audit.A3004s11.claim_1 := by
  have hdelta : ∀ k : ℕ, Audit.A3004.deltaPoly k = Audit.A3004s11.deltaPoly k := by
    intro k
    unfold Audit.A3004.deltaPoly Audit.A3004s11.deltaPoly
    congr 1
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    apply Finset.prod_congr
    · ext j
      simp [Finset.mem_Ioi]
    · intro j _
      by_cases h : i < j <;> simp [h]
  have halg : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (εU : Fin k → ℤˣ) (εB : Fin k → Bool),
      (∀ i, εB i = decide (εU i = -1)) → ∀ P : MvPolynomial (Fin k) ℚ,
      Audit.A3004.signedActPoly (π, εU) P =
        MvPolynomial.aeval (Audit.A3004s11.signedSubst k π εB) P := by
    intro k π εU εB hε P
    have hEq : ((Audit.A3004.signedActPoly (π, εU) :
        MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ) =
        MvPolynomial.aeval (Audit.A3004s11.signedSubst k π εB)) := by
      apply MvPolynomial.algHom_ext
      intro j
      rcases Int.units_eq_one_or (εU (π j)) with h | h <;>
        simp [h, hε (π j), Audit.A3004.signedActPoly, Audit.A3004.permActPoly,
          Audit.A3004.signActPoly, Audit.A3004.signActHom, Audit.A3004.signVar,
          Audit.A3004s11.signedSubst]
    exact DFunLike.congr_fun hEq P
  have hscalar : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (εU : Fin k → ℤˣ) (εB : Fin k → Bool),
      (∀ i, εB i = decide (εU i = -1)) →
      (((Audit.A3004.signedSign (π, εU) : ℤ) : MvPolynomial (Fin k) ℚ) =
        MvPolynomial.C (((Equiv.Perm.sign π : ℤ) : ℚ) *
          (-1) ^ (Finset.univ.filter (fun i => εB i)).card)) := by
    intro k π εU εB hε
    have hprod : ∏ i : Fin k, ((εU i : ℤˣ) : ℤ) =
        (-1 : ℤ) ^ (Finset.univ.filter (fun i => εB i)).card := by
      have step : ∏ i : Fin k, ((εU i : ℤˣ) : ℤ) =
          ∏ i : Fin k, (if εB i then (-1 : ℤ) else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        rcases Int.units_eq_one_or (εU i) with h | h <;> simp [h, hε i]
      rw [step, ← Finset.prod_filter, Finset.prod_const]
    have hint : ((Audit.A3004.signedSign (π, εU) : ℤˣ) : ℤ) =
        ((Equiv.Perm.sign π : ℤ)) * (-1) ^ (Finset.univ.filter (fun i => εB i)).card := by
      simp [Audit.A3004.signedSign, hprod]
    calc (((Audit.A3004.signedSign (π, εU) : ℤ) : MvPolynomial (Fin k) ℚ))
        = MvPolynomial.C (((Audit.A3004.signedSign (π, εU) : ℤ) : ℚ)) := by simp
      _ = MvPolynomial.C (((Equiv.Perm.sign π : ℤ) : ℚ) *
            (-1) ^ (Finset.univ.filter (fun i => εB i)).card) := by
          congr 1
          rw [hint]
          push_cast
          ring
  constructor
  · intro hA k f hf
    obtain ⟨q, hq⟩ := hA k f (by
      intro g
      obtain ⟨π, εU⟩ := g
      have hf' := hf π (fun i => decide (εU i = -1))
      rw [halg k π εU _ (fun i => rfl) f, hscalar k π εU _ (fun i => rfl)]
      exact hf')
    exact ⟨q, by rw [hq, hdelta k]⟩
  · intro hB k P hP
    obtain ⟨q, hq⟩ := hB k P (by
      intro π εB
      have hε : ∀ i, εB i = decide ((fun j => if εB j then (-1 : ℤˣ) else 1) i = -1) := by
        intro i
        cases h : εB i <;> simp [h]
      have hPg := hP (π, fun j => if εB j then (-1 : ℤˣ) else 1)
      rw [halg k π _ εB hε P, hscalar k π _ εB hε] at hPg
      exact hPg)
    exact ⟨q, by rw [hq, hdelta k]⟩

end Sub.S3004s11
