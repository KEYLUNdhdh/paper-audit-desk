import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s3

noncomputable def fourier (N : ℕ) (hN : 0 < N) (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ t : Fin N, f t * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) * (t : ℂ)) / (N : ℂ))

noncomputable def TV (N : ℕ) (hN : 2 ≤ N) (f : Fin N → ℂ) : ℝ :=
  ∑ t : Fin N, ‖f t - f ⟨(t.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩‖

def uniqueTVMin (N : ℕ) (hN : 2 ≤ N) (f : Fin N → ℂ) (Ω : Finset (Fin N)) : Prop :=
  (∀ g : Fin N → ℂ, (∀ k ∈ Ω, fourier N (by omega) g k = fourier N (by omega) f k) → TV N hN f ≤ TV N hN g)
  ∧ (∀ g : Fin N → ℂ,
    ((∀ k ∈ Ω, fourier N (by omega) g k = fourier N (by omega) f k) ∧ TV N hN g = TV N hN f) → g = f)

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N) (τ : ℝ) (hτ : 0 < τ ∧ τ < 1) (M : ℝ) (hM : 0 < M)
    (α : ℝ → ℝ) (f : Fin N → ℂ),
    (let hN' : 0 < N := by omega;
     let T := Finset.univ.filter (fun t : Fin N => f t ≠ f ⟨(t.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩)
     (T.card : ℝ) ≤ α M * (Real.log (N : ℝ))⁻¹ * τ * (N : ℝ))
    → (∀ h : ℝ, 0 < h → ∃ Ω : Finset (Fin N),
        (∀ k : Fin N, (if f ⟨(k.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ = f k then 1 - τ else τ) = τ)
        ∧ (Finset.univ.filter (fun k : Fin N => f k ≠ f ⟨(k.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩)).card ≤ α M * (Real.log (N : ℝ))⁻¹ * τ * (N : ℝ)
        ∧ uniqueTVMin N hN f Ω
        ∧ ∑ t : Fin N, f t = fourier N (by omega) f ⟨0, by omega⟩)
    → ∃ C : ℝ, 0 < C ∧ True

end Audit.A3832s3
