import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s6

noncomputable def stepQ {K : Type} [Field K] (pseq : ℕ → Polynomial K) (nu : ℕ → ℕ) (j : ℕ) : Polynomial K :=
  ∏ i ∈ Finset.Icc 1 j, pseq i ^ nu i

noncomputable def multiplicityOf {K : Type} [Field K] [DecidableEq K] (n : ℕ) (dseq : ℕ → Polynomial K) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun i : ℕ => ((Finset.Icc 1 n).filter fun k : ℕ => dseq k = dseq i).card

noncomputable def fiberSet {K : Type} [Field K] (Q Qprev : Polynomial K) (f : Polynomial K ⧸ Ideal.span {Q}) : Set (Polynomial K ⧸ Ideal.span {Q}) :=
  {x | ∃ z, x - f = (Ideal.Quotient.mk (Ideal.span {Q}) Qprev) * z}

noncomputable def coverStepSet {K : Type} [Field K] (n : ℕ) (aseq dseq : ℕ → Polynomial K) (Q Qprev Qcurr : Polynomial K) : Set (Polynomial K ⧸ Ideal.span {Q}) :=
  {x | ∃ i, 1 ≤ i ∧ i ≤ n ∧ dseq i ∣ Qcurr ∧ ¬ dseq i ∣ Qprev ∧ ∃ z, x - (Ideal.Quotient.mk (Ideal.span {Q}) (aseq i)) = (Ideal.Quotient.mk (Ideal.span {Q}) (dseq i)) * z}

noncomputable def alphaFun {K : Type} [Field K] (n : ℕ) (aseq dseq : ℕ → Polynomial K) (Q Qprev Qcurr : Polynomial K) (f : Polynomial K ⧸ Ideal.span {Q}) : ℝ :=
  (Nat.card {x // x ∈ fiberSet Q Qprev f ∩ coverStepSet n aseq dseq Q Qprev Qcurr} : ℝ) / (Nat.card {x // x ∈ fiberSet Q Qprev f} : ℝ)

noncomputable def distortionFactor (al del indv : ℝ) : ℝ :=
  if al < del then (1 - indv) / (1 - al) else (al - indv * del) / (al * (1 - del))

noncomputable def probSeq {K : Type} [Field K] [DecidableEq K] (n : ℕ) (aseq dseq pseq : ℕ → Polynomial K) (nu : ℕ → ℕ) (delta : ℕ → ℝ) (Q : Polynomial K) : ℕ → (Polynomial K ⧸ Ideal.span {Q}) → ℝ
  | 0 => fun _ => 1 / (Nat.card (Polynomial K ⧸ Ideal.span {Q}) : ℝ)
  | t + 1 => fun f => probSeq n aseq dseq pseq nu delta Q t f * distortionFactor (alphaFun n aseq dseq Q (stepQ pseq nu t) (stepQ pseq nu (t + 1)) f) (delta (t + 1)) ((coverStepSet n aseq dseq Q (stepQ pseq nu t) (stepQ pseq nu (t + 1))).indicator (fun _ => (1 : ℝ)) f)

noncomputable def moment1 {K : Type} [Field K] [DecidableEq K] (n : ℕ) (aseq dseq pseq : ℕ → Polynomial K) (nu : ℕ → ℕ) (delta : ℕ → ℝ) (Q : Polynomial K) (j : ℕ) : ℝ :=
  ∑' f, alphaFun n aseq dseq Q (stepQ pseq nu (j - 1)) (stepQ pseq nu j) f * probSeq n aseq dseq pseq nu delta Q (j - 1) f

def partialPlusEq {K : Type} [Field K] (d : Polynomial K) (m : ℕ) : Prop :=
  (∃ p, Irreducible p ∧ p ∣ d ∧ p.natDegree = m) ∧ ∀ p, Irreducible p → p ∣ d → p.natDegree ≤ m

def claim_1 : Prop :=
  ∀ {K : Type} [Field K] [Fintype K] [DecidableEq K] (n J : ℕ) (aseq dseq pseq : ℕ → Polynomial K) (nu : ℕ → ℕ) (delta : ℕ → ℝ) (Q : Polynomial K) (s : ℕ) (j : ℕ),
    0 < n →
    (∀ i, 1 ≤ i → i ≤ n → (dseq i).Monic) →
    1 < (Fintype.card K) ^ (dseq 1).natDegree →
    (∀ i k, 1 ≤ i → i ≤ k → k ≤ n → (Fintype.card K) ^ (dseq i).natDegree ≤ (Fintype.card K) ^ (dseq k).natDegree) →
    s = multiplicityOf n dseq →
    (∀ i, 1 ≤ i → i ≤ n → dseq i ∣ Q) →
    (∀ r, (∀ i, 1 ≤ i → i ≤ n → dseq i ∣ r) → Q ∣ r) →
    Q = stepQ pseq nu J →
    (∀ i, 1 ≤ i → i ≤ J → Irreducible (pseq i) ∧ (pseq i).Monic ∧ 0 < nu i) →
    (∀ i k, 1 ≤ i → i ≤ k → k ≤ J → (Fintype.card K) ^ (pseq i).natDegree ≤ (Fintype.card K) ^ (pseq k).natDegree) →
    (∀ i k, 1 ≤ i → i ≤ J → 1 ≤ k → k ≤ J → i ≠ k → pseq i ≠ pseq k) →
    (∀ i, 1 ≤ i → i ≤ J → 0 ≤ delta i ∧ delta i ≤ 1 / 2) →
    1 ≤ j ∧ j ≤ J →
    (∀ i, 1 ≤ i → i < j → delta i = 0) →
    moment1 n aseq dseq pseq nu delta Q j ≤ (s : ℝ) * ∑' d : {d : Polynomial K // (dseq 1).natDegree ≤ d.natDegree ∧ partialPlusEq d (pseq j).natDegree}, (((Fintype.card K : ℝ) ^ d.val.natDegree)⁻¹)

end Audit.A2648s6
