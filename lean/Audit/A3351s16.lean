import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s16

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
noncomputable def IsMOCSS (q M N L : ℕ)
    (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  IsZCCS q M N L L S
noncomputable def IsCCC (q M L : ℕ)
    (S : Fin M → Fin M → Fin L → ZMod q) : Prop :=
  IsMOCSS q M M L S
def concatSeq {q L1 L2 : ℕ} (a : Fin L1 → ZMod q) (b : Fin L2 → ZMod q) :
    Fin (L1 + L2) → ZMod q :=
  fun j => if h : j.val < L1 then a ⟨j.val, h⟩
    else b ⟨j.val - L1, by have hj := j.isLt; omega⟩
def negSeq {q L : ℕ} (b : Fin L → ZMod q) : Fin L → ZMod q :=
  fun j => -(b j)
def constructC {q M L1 L2 : ℕ}
    (A : Fin M → Fin M → Fin L1 → ZMod q)
    (B : Fin M → Fin M → Fin L2 → ZMod q) :
    Fin M → Fin (2 * M) → Fin (L1 + L2) → ZMod q :=
  fun m r => if h : r.val < M then
      concatSeq (A m ⟨r.val, h⟩) (B m ⟨r.val, h⟩)
    else
      concatSeq (A m ⟨r.val - M, by have hr := r.isLt; omega⟩)
        (negSeq (B m ⟨r.val - M, by have hr := r.isLt; omega⟩))
noncomputable def claim_1 : Prop :=
  ∀ (q M L1 L2 : ℕ)
    (A : Fin M → Fin M → Fin L1 → ZMod q)
    (B : Fin M → Fin M → Fin L2 → ZMod q),
    IsCCC q M L1 A → IsCCC q M L2 B →
    IsMOCSS q M (2 * M) (L1 + L2) (constructC A B)

end Audit.A3351s16
