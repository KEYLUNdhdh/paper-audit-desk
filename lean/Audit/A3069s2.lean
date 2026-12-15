import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s2

noncomputable def jointDist (m n : ℕ) : Type :=
  {p : Fin m → Fin n → ℝ //
    (∀ i j, 0 ≤ p i j) ∧ ∑ i : Fin m, ∑ j : Fin n, p i j = 1}

noncomputable def margX {m n : ℕ} (p : jointDist m n) (i : Fin m) : ℝ :=
  ∑ j : Fin n, p.1 i j

noncomputable def margY {m n : ℕ} (p : jointDist m n) (j : Fin n) : ℝ :=
  ∑ i : Fin m, p.1 i j

noncomputable def mutualInformation {m n : ℕ} (p : jointDist m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    if p.1 i j = 0 then 0 else
      p.1 i j *
          (Real.log (p.1 i j) - Real.log (margX p i) - Real.log (margY p j)) /
            Real.log 2

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (p : ℕ → jointDist m n) (q : jointDist m n),
    (∀ i : Fin m, ∀ j : Fin n,
      Filter.Tendsto (fun k => (p k).1 i j) Filter.atTop
        (nhds (q.1 i j))) →
    Filter.Tendsto (fun k => mutualInformation (p k)) Filter.atTop
      (nhds (mutualInformation q))

end Audit.A3069s2
