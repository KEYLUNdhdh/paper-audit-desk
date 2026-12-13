import Mathlib
import Audit.A3132
import Audit.A3132s6

set_option autoImplicit false

namespace Sub.S3132s6

theorem solution : Audit.A3132.claim_6 ↔ Audit.A3132s6.claim_1 := by
  constructor
  · intro _
    intro n
    obtain ⟨h1, h2, h3, h4⟩ := Audit.A3132.prove_claim_6 n
    have hd : ∀ g : Equiv.Perm (Fin n),
        Audit.A3132s6.deltaFn g = Audit.A3132.gDelta g := by
      intro g
      unfold Audit.A3132s6.deltaFn Audit.A3132.gDelta
      split_ifs <;> rfl
    simp_rw [hd]
    have hB1sum :
        (∑ γ1 : Equiv.Perm (Fin n), ∑ γ2 : Equiv.Perm (Fin n),
          ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
          ∑ σ3 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
          Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
          Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹)) =
        ∑ γ2 : Equiv.Perm (Fin n),
          ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
          ∑ σ3 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ2 * γ2 * σ2⁻¹) *
          Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ3 * γ2 * σ3⁻¹) := by
      calc
        (∑ γ1 : Equiv.Perm (Fin n), ∑ γ2 : Equiv.Perm (Fin n),
          ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
          ∑ σ3 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
          Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
          Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹))
            = ∑ γ2 : Equiv.Perm (Fin n), ∑ γ1 : Equiv.Perm (Fin n),
                ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
                ∑ σ3 : Equiv.Perm (Fin n),
                Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
                Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
                Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹) := Finset.sum_comm
        _ = ∑ γ2 : Equiv.Perm (Fin n), ∑ σ1 : Equiv.Perm (Fin n),
              ∑ γ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
              ∑ σ3 : Equiv.Perm (Fin n),
              Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
              Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
              Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹) := by
              refine Finset.sum_congr rfl fun γ2 _ => Finset.sum_comm
        _ = ∑ γ2 : Equiv.Perm (Fin n),
              ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
              ∑ σ3 : Equiv.Perm (Fin n),
              Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ2 * γ2 * σ2⁻¹) *
              Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ3 * γ2 * σ3⁻¹) := by
              refine Finset.sum_congr rfl fun γ2 _ =>
                Finset.sum_congr rfl fun σ1 _ => ?_
              have hterm : ∀ γ1 σ2 σ3 : Equiv.Perm (Fin n),
                  Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
                  Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
                  Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹) =
                  if γ1 = σ1 * γ2⁻¹ * σ1⁻¹ then
                    Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ2 * γ2 * σ2⁻¹) *
                    Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ3 * γ2 * σ3⁻¹)
                  else 0 := by
                intro γ1 σ2 σ3
                by_cases hγ : γ1 = σ1 * γ2⁻¹ * σ1⁻¹
                · rw [if_pos hγ, hγ]
                  have e1 : (σ1 * γ2⁻¹ * σ1⁻¹) * σ1 * γ2 * σ1⁻¹ = 1 := by group
                  simp [Audit.A3132.gDelta, e1]
                · rw [if_neg hγ]
                  have e1 : γ1 * σ1 * γ2 * σ1⁻¹ ≠ 1 := by
                    intro he
                    apply hγ
                    calc γ1 = (γ1 * σ1 * γ2 * σ1⁻¹) * (σ1 * γ2⁻¹ * σ1⁻¹) := by group
                      _ = 1 * (σ1 * γ2⁻¹ * σ1⁻¹) := by rw [he]
                      _ = σ1 * γ2⁻¹ * σ1⁻¹ := one_mul _
                  simp [Audit.A3132.gDelta, e1]
              calc
                (∑ γ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n),
                  ∑ σ3 : Equiv.Perm (Fin n),
                  Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
                  Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
                  Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹))
                    = ∑ σ2 : Equiv.Perm (Fin n), ∑ γ1 : Equiv.Perm (Fin n),
                        ∑ σ3 : Equiv.Perm (Fin n),
                        Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
                        Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
                        Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹) :=
                      Finset.sum_comm
                _ = ∑ σ2 : Equiv.Perm (Fin n), ∑ σ3 : Equiv.Perm (Fin n),
                      ∑ γ1 : Equiv.Perm (Fin n),
                      Audit.A3132.gDelta (γ1 * σ1 * γ2 * σ1⁻¹) *
                      Audit.A3132.gDelta (γ1 * σ2 * γ2 * σ2⁻¹) *
                      Audit.A3132.gDelta (γ1 * σ3 * γ2 * σ3⁻¹) := by
                      refine Finset.sum_congr rfl fun σ2 _ => Finset.sum_comm
                _ = ∑ σ2 : Equiv.Perm (Fin n), ∑ σ3 : Equiv.Perm (Fin n),
                      Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ2 * γ2 * σ2⁻¹) *
                      Audit.A3132.gDelta (σ1 * γ2⁻¹ * σ1⁻¹ * σ3 * γ2 * σ3⁻¹) := by
                      refine Finset.sum_congr rfl fun σ2 _ =>
                        Finset.sum_congr rfl fun σ3 _ => ?_
                      simp_rw [hterm]
                      simp
    have hB3sum :
        (∑ γ : Equiv.Perm (Fin n),
          ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹)) =
        ∑ γ : Equiv.Perm (Fin n),
          ∑ τ0 : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n),
          ∑ τ2 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
          Audit.A3132.gDelta (τ0 * τ1 * τ2) := by
      have hterm : ∀ γ τ1 τ2 τ0 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
          Audit.A3132.gDelta (τ0 * τ1 * τ2) =
          if τ0 = (τ1 * τ2)⁻¹ then
            Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
            Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹)
          else 0 := by
        intro γ τ1 τ2 τ0
        by_cases hτ : τ0 = (τ1 * τ2)⁻¹
        · rw [if_pos hτ, hτ]
          have e1 : (τ1 * τ2)⁻¹ * τ1 * τ2 = 1 := by group
          simp [Audit.A3132.gDelta, e1]
        · rw [if_neg hτ]
          have e1 : τ0 * τ1 * τ2 ≠ 1 := by
            intro he
            apply hτ
            calc τ0 = (τ0 * τ1 * τ2) * (τ1 * τ2)⁻¹ := by group
              _ = 1 * (τ1 * τ2)⁻¹ := by rw [he]
              _ = (τ1 * τ2)⁻¹ := one_mul _
          simp [Audit.A3132.gDelta, e1]
      have hinner : ∀ γ τ1 τ2 : Equiv.Perm (Fin n),
          (∑ τ0 : Equiv.Perm (Fin n),
            Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
            Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
            Audit.A3132.gDelta (τ0 * τ1 * τ2)) =
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) := by
        intro γ τ1 τ2
        simp_rw [hterm γ τ1 τ2]
        simp
      calc
        (∑ γ : Equiv.Perm (Fin n),
          ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹))
            = ∑ γ : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n),
                ∑ τ2 : Equiv.Perm (Fin n), ∑ τ0 : Equiv.Perm (Fin n),
                Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
                Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
                Audit.A3132.gDelta (τ0 * τ1 * τ2) := by
                refine Finset.sum_congr rfl fun γ _ =>
                  Finset.sum_congr rfl fun τ1 _ =>
                  Finset.sum_congr rfl fun τ2 _ => (hinner γ τ1 τ2).symm
        _ = ∑ γ : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n),
              ∑ τ0 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
              Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
              Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
              Audit.A3132.gDelta (τ0 * τ1 * τ2) := by
              refine Finset.sum_congr rfl fun γ _ =>
                Finset.sum_congr rfl fun τ1 _ => Finset.sum_comm
        _ = ∑ γ : Equiv.Perm (Fin n),
              ∑ τ0 : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n),
              ∑ τ2 : Equiv.Perm (Fin n),
              Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
              Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
              Audit.A3132.gDelta (τ0 * τ1 * τ2) := by
              refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    have hB3 :
        (1 / (Nat.factorial n : ℚ)) *
          ∑ γ : Equiv.Perm (Fin n),
          ∑ τ1 : Equiv.Perm (Fin n), ∑ τ2 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) =
        (1 / (Nat.factorial n : ℚ)) *
          ∑ γ : Equiv.Perm (Fin n),
          ∑ τ0 : Equiv.Perm (Fin n), ∑ τ1 : Equiv.Perm (Fin n),
          ∑ τ2 : Equiv.Perm (Fin n),
          Audit.A3132.gDelta (γ * τ1 * γ⁻¹ * τ1⁻¹) *
          Audit.A3132.gDelta (γ * τ2 * γ⁻¹ * τ2⁻¹) *
          Audit.A3132.gDelta (τ0 * τ1 * τ2) := by
      rw [hB3sum]
    refine ⟨?_, ?_, hB3, ?_⟩
    · rw [hB1sum]
    · rw [← h1, h2]
    · refine hB3.symm.trans ?_
      rw [← h2, h3]
  · intro _
    exact Audit.A3132.prove_claim_6

end Sub.S3132s6
