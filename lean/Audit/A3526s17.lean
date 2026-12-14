import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s17

noncomputable def nuStar {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  sSup {x : ℝ | ∃ w : Finset (Fin n) → ℝ, (∀ G ∈ F, 0 ≤ w G ∧ w G ≤ 1) ∧ (∀ i : Fin n, ∑ G ∈ F.filter (fun G => i ∈ G), w G ≤ 1) ∧ x = ∑ G ∈ F, w G}
noncomputable def deltaD {n : ℕ} (F : Finset (Finset (Fin n))) (d : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset (Fin n), S.card = d ∧ c = (F.filter (fun G => S ⊆ G)).card}
noncomputable def mStar (n k s : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ F : Finset (Finset (Fin n)), (∀ G ∈ F, G.card = k) ∧ nuStar F < (s : ℝ) + 1 ∧ c = F.card}
noncomputable def mdStar (n k s d : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ F : Finset (Finset (Fin n)), (∀ G ∈ F, G.card = k) ∧ nuStar F < (s : ℝ) + 1 ∧ c = deltaD F d}
def claim_1 : Prop :=
  ∀ n k s d : ℕ, mdStar n k s d ≤ mStar (n - d) (k - d) s

end Audit.A3526s17
