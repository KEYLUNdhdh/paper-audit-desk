import Mathlib

set_option autoImplicit false

namespace Audit.A2582s15

noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
noncomputable def seqCorr (q L : ℕ) [NeZero q] (a b : ℕ → ZMod q) (τ : ℤ) : ℂ :=
  if 0 ≤ τ then
    Finset.sum (Finset.range (L - τ.toNat)) (fun i => xi q ^ (((a i).val : ℤ) - ((b (i + τ.toNat)).val : ℤ)))
  else
    Finset.sum (Finset.range ((L : ℤ) + τ).toNat) (fun i => xi q ^ (((a (i + (-τ).toNat)).val : ℤ) - ((b i).val : ℤ)))
noncomputable def matCorr (q L N : ℕ) [NeZero q] (A B : ℕ → ℕ → ZMod q) (τ : ℤ) : ℂ :=
  Finset.sum (Finset.range N) (fun n => seqCorr q L (A n) (B n) τ)
def interleave {q : ℕ} (a b : ℕ → ZMod q) : ℕ → ZMod q :=
  fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)
def interMat {q : ℕ} (S : ℕ → ℕ → ℕ → ZMod q) (m : ℕ) : ℕ → ℕ → ZMod q :=
  fun k => interleave (S m (2 * k)) (S m (2 * k + 1))
def IsCSS (q L N : ℕ) [NeZero q] (A : ℕ → ℕ → ZMod q) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → matCorr q L N A A τ = 0
def IsCCC (q L M : ℕ) [NeZero q] (S : ℕ → ℕ → ℕ → ZMod q) : Prop :=
  (∀ m : ℕ, m < M → matCorr q L M (S m) (S m) 0 = (M : ℂ) * (L : ℂ)) ∧
  (∀ m : ℕ, m < M → IsCSS q L M (S m)) ∧
  (∀ m1 m2 : ℕ, m1 < M → m2 < M → m1 ≠ m2 → ∀ τ : ℤ, matCorr q L M (S m1) (S m2) τ = 0)
def claim_1 : Prop :=
  ∀ (q M L : ℕ) [NeZero q], Even M →
  ∀ S : ℕ → ℕ → ℕ → ZMod q,
  IsCCC q L M S →
  (∀ m : ℕ, m < M → IsCSS q L M (S m)) →
  ∀ m1 m2 : ℕ, m1 < M → m2 < M → m1 ≠ m2 →
  ∀ τ : ℤ, Even τ → matCorr q (2 * L) (M / 2) (interMat S m1) (interMat S m2) τ = 0

end Audit.A2582s15
