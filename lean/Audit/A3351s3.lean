import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s3

noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I / ↑q)
def seqVal {q L : ℕ} (a : Fin L → ZMod q) (i : ℕ) : ZMod q :=
  if h : i < L then a ⟨i, h⟩ else 0
noncomputable def Rseq {q L : ℕ} (a b : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ (L : ℤ) - 1 then
    ∑ i ∈ Finset.range (L - τ.toNat),
      xi q ^ (((seqVal a i).val : ℤ) - ((seqVal b (i + τ.toNat)).val : ℤ))
  else if 1 - (L : ℤ) ≤ τ ∧ τ ≤ -1 then
    ∑ i ∈ Finset.range ((L : ℤ) + τ).toNat,
      xi q ^ (((seqVal a (i + (-τ).toNat)).val : ℤ) - ((seqVal b i).val : ℤ))
  else 0
noncomputable def Rset {q N L : ℕ} (A B : Fin N → Fin L → ZMod q) (τ : ℤ) : ℂ :=
  ∑ n, Rseq (A n) (B n) τ
noncomputable def IsZCCS (q M N L Z : ℕ)
    (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  ∀ i j τ,
    (i = j → τ = 0 → Rset (S i) (S j) τ = ((N * L : ℕ) : ℂ)) ∧
    (i = j → 1 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → Rset (S i) (S j) τ = 0) ∧
    (i ≠ j → 0 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → Rset (S i) (S j) τ = 0)
def IsOptimalZCCS (M N L Z : ℕ) : Prop :=
  M = N * (L / Z)
noncomputable def claim_1 : Prop :=
  ∀ (q M N L Z : ℕ) (S : Fin M → Fin N → Fin L → ZMod q),
    IsZCCS q M N L Z S →
    M ≤ N * (L / Z) ∧ (M = N * (L / Z) → IsOptimalZCCS M N L Z)

end Audit.A3351s3
