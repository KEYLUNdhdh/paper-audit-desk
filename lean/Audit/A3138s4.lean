import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s4

noncomputable def avgNat (K : ℕ) (f : ℤ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc (1 : ℤ) (K : ℤ), f m) / (K : ℝ)

def claim_1 : Prop :=
  ∀ η0 η1 η2 η3 η4 η5 η6 η7 : ℝ,
    0 < η7 ∧ η7 < η6 ∧ η6 < η5 ∧ η5 < η4 ∧ η4 < η3 ∧ η3 < η2 ∧ η2 < η1 ∧ η1 < η0 ∧ η0 < 1 →
  ∀ Mseq Hseq : ℕ → ℕ,
    (∀ N : ℕ, Mseq N = Nat.floor ((N : ℝ) ^ η0)) →
    (∀ N : ℕ, Hseq N = Nat.floor ((N : ℝ) ^ η7)) →
  ∀ x : ℕ → ℤ → ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ m : ℤ, |x N m| ≤ C * (N : ℝ) ^ ε) →
    (∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N →
        avgNat (Mseq N) (x N) =
          avgNat (Hseq N) (fun h => avgNat (Mseq N) (fun m => x N (m + h))) + e N) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N →
        |avgNat (Mseq N) (x N)| ^ 2 ≤
          C * avgNat (Hseq N) (fun h => avgNat (Hseq N)
            (fun h' => avgNat (Mseq N) (fun m => x N (m + h) * x N (m + h')))) + |e N|)

end Audit.A3138s4
