import Mathlib
import Audit.A3004
import Audit.A3004s6

set_option autoImplicit false

namespace Sub.S3004s6

theorem solution : Audit.A3004.claim_6 ↔ Audit.A3004s6.claim_1 := by
  have key : ∀ {k : ℕ} {R : Type} [CommRing R] (v : Fin k → R),
      (∑ π : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign π : ℤ) : R) * ∏ i : Fin k, (v (π i)) ^ i.val) =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    intro k R _ v
    have h := Matrix.det_vandermonde v
    rw [Matrix.det_apply] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro π _
    simp [Matrix.vandermonde, Units.smul_def, zsmul_eq_mul]
  have h6 : Audit.A3004.claim_6 := by
    intro k
    have hterm : ∀ π : Equiv.Perm (Fin k),
        Audit.A3004.permActPoly π (∏ i : Fin k, MvPolynomial.X i ^ i.val) =
          ∏ i : Fin k, (MvPolynomial.X (π i)) ^ i.val := by
      intro π
      simp [Audit.A3004.permActPoly]
    simpa [Audit.A3004.vandermondePoly, hterm] using
      key (fun i : Fin k => MvPolynomial.X i)
  have h1 : Audit.A3004s6.claim_1 := by
    intro k _ x
    have hIoi : ∀ i : Fin k,
        (Finset.univ.filter (fun j : Fin k => i < j)) = Finset.Ioi i := by
      intro i
      ext j
      simp
    simpa [Audit.A3004s6.permutedMonomial, Audit.A3004s6.vandermondeProduct, hIoi] using
      key x
  exact ⟨fun _ => h1, fun _ => h6⟩

end Sub.S3004s6
