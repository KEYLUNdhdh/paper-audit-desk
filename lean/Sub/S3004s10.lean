import Mathlib
import Audit.A3004
import Audit.A3004s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s10

theorem solution : Audit.A3004.claim_10 ↔ Audit.A3004s10.claim_1 := by
  have hrename : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (f : MvPolynomial (Fin k) ℚ),
      Audit.A3004.permActPoly π f = MvPolynomial.aeval (fun i => MvPolynomial.X (π i)) f := by
    intro k π f
    have h : (MvPolynomial.renameEquiv ℚ π).toAlgHom
        = MvPolynomial.aeval (fun i => MvPolynomial.X (π i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    have h2 := congrArg
      (fun g : MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ => g f) h
    exact h2
  have hsign : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (f : MvPolynomial (Fin k) ℚ),
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * f
        = ((Equiv.Perm.sign π : ℤ) : ℚ) • f := by
    intro k π f
    rw [Algebra.smul_def, map_intCast]
  have hcond : ∀ (k : ℕ) (f : MvPolynomial (Fin k) ℚ),
      (∀ π : Equiv.Perm (Fin k),
        Audit.A3004.permActPoly π f
          = ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin k) ℚ) * f)
        ↔ Audit.A3004s10.antisymmetricPoly k f := by
    intro k f
    constructor
    · intro h π
      have hπ := h π
      rw [hrename, hsign] at hπ
      exact hπ
    · intro h π
      have hπ := h π
      rw [hrename, hsign]
      exact hπ
  have hvander : ∀ k : ℕ,
      Audit.A3004.vandermondePoly k = Audit.A3004s10.vandermondeProd k := by
    intro k
    have hstep : Audit.A3004s10.vandermondeProd k
        = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
            (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin k) ℚ) := by
      have h1 : Audit.A3004s10.vandermondeProd k
          = ∏ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ,
              if p.1 < p.2 then
                (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin k) ℚ)
              else 1 := by
        unfold Audit.A3004s10.vandermondeProd
        rw [← Finset.univ_product_univ (α := Fin k) (β := Fin k), Finset.prod_filter]
      rw [h1, Finset.prod_product]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_filter]
      apply Finset.prod_congr
      · ext j
        simp
      · intro j _
        rfl
    rw [hstep]
    rfl
  constructor
  · intro h k f hf
    obtain ⟨q, hq⟩ := h k f ((hcond k f).mpr hf)
    exact ⟨q, by rw [hq, hvander k]⟩
  · intro h k P hP
    obtain ⟨q, hq⟩ := h k P ((hcond k P).mp hP)
    rw [hq, hvander k]
    exact Dvd.intro q rfl

end Sub.S3004s10
