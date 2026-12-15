import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s6

noncomputable def expct {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

def mval {S d : ℕ} (m : Fin d → Fin S) (i : Fin d) : ℤ :=
  (m i).val + 1

noncomputable def stepsPow {d N S : ℕ} [NeZero N] (a : Fin d → ℤ) (g : ZMod N → ℝ) : ℝ :=
  expct fun p : (Fin d → Fin S) × (Fin d → Fin S) × ZMod N =>
    ∏ ω : Fin d → Bool,
      g (p.2.2 - ((∑ i, (if ω i then mval p.2.1 i else mval p.1 i) * a i : ℤ) : ZMod N))

def evalStep {t d : ℕ} (Q : Fin d → MvPolynomial (Fin (t + 1)) ℤ)
    (h : Fin t → ℤ) (W : ℤ) (j : Fin d) : ℤ :=
  MvPolynomial.eval (Fin.snoc h W) (Q j)

noncomputable def avgPow {t d N : ℕ} [NeZero N] (M H W : ℕ)
    (Q : Fin d → MvPolynomial (Fin (t + 1)) ℤ) (g : ZMod N → ℝ) : ℝ :=
  expct fun h : Fin t → Fin H =>
    stepsPow (S := Nat.sqrt M)
      (fun j => evalStep Q (fun i => (h i).val + 1) (W : ℤ) j) g

noncomputable def avgNorm {t d N : ℕ} [NeZero N] (M H W : ℕ)
    (Q : Fin d → MvPolynomial (Fin (t + 1)) ℤ) (g : ZMod N → ℝ) : ℝ :=
  (avgPow M H W Q g) ^ (((2 : ℝ) ^ d)⁻¹)

def IsConcat {k : ℕ} (tSeq dSeq : Fin k → ℕ)
    (Qseq : ∀ i, Fin (dSeq i) → MvPolynomial (Fin (tSeq i + 1)) ℤ)
    (Qcat : Fin (∑ i, dSeq i) → MvPolynomial (Fin ((∑ i, tSeq i) + 1)) ℤ) : Prop :=
  ∀ (i : Fin k) (j : Fin (dSeq i)) (h : Fin (∑ i, tSeq i) → ℤ) (W : ℤ),
    evalStep Qcat h W (finSigmaFinEquiv ⟨i, j⟩) =
      evalStep (Qseq i) (fun r => h (finSigmaFinEquiv ⟨i, r⟩)) W j

def claim_1 : Prop :=
  ∀ (N M H W k : ℕ) [NeZero N], 1 ≤ k →
  ∀ (tSeq dSeq : Fin k → ℕ)
    (Qseq : ∀ i, Fin (dSeq i) → MvPolynomial (Fin (tSeq i + 1)) ℤ)
    (Qcat : Fin (∑ i, dSeq i) → MvPolynomial (Fin ((∑ i, tSeq i) + 1)) ℤ),
    IsConcat tSeq dSeq Qseq Qcat →
    ∀ (i : Fin k) (g : ZMod N → ℝ),
      avgNorm M H W (Qseq i) g ≤ avgNorm M H W Qcat g

end Audit.A3138s6
