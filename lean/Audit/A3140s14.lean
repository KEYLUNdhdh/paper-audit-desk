import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s14

def weightOf (p : ℕ) (ι : Type*) [Fintype ι] (f : ι → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i => f i ≠ 0)).card

def DQ {p : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : K → ZMod p) : Finset K :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ H x = 0)

noncomputable def codeOf {p : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Fintype K]
    [DecidableEq K] (H : K → ZMod p) (b : K) : DQ H → ZMod p :=
  fun d => Algebra.trace (ZMod p) K (b * d.1)

noncomputable def codeSet {p : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Fintype K]
    [DecidableEq K] (H : K → ZMod p) : Finset (DQ H → ZMod p) :=
  Finset.univ.image (codeOf H)

noncomputable def Aof {p : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Fintype K]
    [DecidableEq K] (H : K → ZMod p) (w : ℕ) : ℕ :=
  ((codeSet H).filter (fun c => weightOf p (DQ H) c = w)).card

noncomputable def numNonzeroWeights {p : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Fintype K] [DecidableEq K] (H : K → ZMod p) : ℕ :=
  (((codeSet H).image (weightOf p (DQ H))).filter (fun w => w ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p : ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] [Fintype K]
      [DecidableEq K],
    Nat.Prime p → Odd p →
    ∀ (ℓ s : ℕ) (bseq : ℕ → ZMod p) (u : ℕ → K) (H : K → ZMod p),
      Fintype.card K = p ^ (2 * ℓ + 1) →
      1 ≤ s → s ≤ 2 * ℓ → Nat.Coprime s (2 * ℓ + 1) →
      bseq 0 = 1 →
      (∀ i : ℕ, bseq ((i * s) % (2 * ℓ + 1)) = (-1) ^ i) →
      (∀ i : ℕ, 1 ≤ i → i ≤ ℓ → bseq i = bseq (2 * ℓ + 1 - i)) →
      (2 : K) * u 0 = algebraMap (ZMod p) K (bseq 0) →
      u 0 = algebraMap (ZMod p) K (((p + 1) / 2 : ℕ) : ZMod p) →
      (∀ i : ℕ, 1 ≤ i → i ≤ ℓ → u i = algebraMap (ZMod p) K (bseq (2 * i))) →
      (∀ x : K, H x = Algebra.trace (ZMod p) K
        (∑ i ∈ Finset.range (ℓ + 1), u i * x ^ ((p ^ (2 * i) + 1) / 2))) →
      (DQ (fun x => H (x ^ 2))).card = p ^ (2 * ℓ) - 1 ∧
      (codeSet (fun x => H (x ^ 2))).card = p ^ (2 * ℓ + 1) ∧
      numNonzeroWeights (fun x => H (x ^ 2)) = 3 ∧
      Aof (fun x => H (x ^ 2)) 0 = 1 ∧
      Aof (fun x => H (x ^ 2))
          ((p - 1) * (p ^ (2 * ℓ - 1) - p ^ (ℓ - 1))) =
        ((p - 1) / 2) * (p ^ (2 * ℓ) + p ^ ℓ) ∧
      Aof (fun x => H (x ^ 2)) ((p - 1) * p ^ (2 * ℓ - 1)) =
        p ^ (2 * ℓ) - 1 ∧
      Aof (fun x => H (x ^ 2))
          ((p - 1) * (p ^ (2 * ℓ - 1) + p ^ (ℓ - 1))) =
        ((p - 1) / 2) * (p ^ (2 * ℓ) - p ^ ℓ)

end Audit.A3140s14
