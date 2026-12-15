import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s3

open Classical

noncomputable def Qseq {F : Type} [Field F] (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (j : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.range j, p i ^ ν i

noncomputable def QuotOf {F : Type} [Field F] (Q : Polynomial F) : Type :=
  Polynomial F ⧸ Ideal.span {Q}

noncomputable def FibRel {F : Type} [Field F] [DecidableEq F] (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (J k : ℕ) (f x : QuotOf (Qseq p ν J)) : Prop :=
  ∃ g h : Polynomial F, (Ideal.Quotient.mk (Ideal.span {Qseq p ν J}) g : QuotOf (Qseq p ν J)) = x ∧ (Ideal.Quotient.mk (Ideal.span {Qseq p ν J}) h : QuotOf (Qseq p ν J)) = f ∧ Qseq p ν k ∣ g - h

noncomputable def MemB {F : Type} [Field F] [DecidableEq F] (n : ℕ) (a d : ℕ → Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (J k : ℕ) (x : QuotOf (Qseq p ν J)) : Prop :=
  ∃ i : ℕ, i < n ∧ d i ∣ Qseq p ν (k + 1) ∧ ¬ d i ∣ Qseq p ν k ∧ ∃ g : Polynomial F, (Ideal.Quotient.mk (Ideal.span {Qseq p ν J}) g : QuotOf (Qseq p ν J)) = x ∧ d i ∣ g - a i

noncomputable def AlphaFun {F : Type} [Field F] [DecidableEq F] (n : ℕ) (a d : ℕ → Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (J k : ℕ) (f : QuotOf (Qseq p ν J)) : ℝ :=
  (Nat.card {x : QuotOf (Qseq p ν J) // FibRel p ν J k f x ∧ MemB n a d p ν J k x} : ℝ) / (Nat.card {x : QuotOf (Qseq p ν J) // FibRel p ν J k f x} : ℝ)

noncomputable def Pfun {F : Type} [Field F] [DecidableEq F] (n : ℕ) (a d : ℕ → Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (J : ℕ) (δ : ℕ → ℝ) : ℕ → QuotOf (Qseq p ν J) → ℝ
  | 0, _ => (Nat.card (QuotOf (Qseq p ν J)) : ℝ)⁻¹
  | k + 1, f => Pfun n a d p ν J δ k f * (if AlphaFun n a d p ν J k f < δ k then (if MemB n a d p ν J k f then (0 : ℝ) else 1) / (1 - AlphaFun n a d p ν J k f) else (AlphaFun n a d p ν J k f - (if MemB n a d p ν J k f then δ k else 0)) / (AlphaFun n a d p ν J k f * (1 - δ k)))

noncomputable def Mfun {F : Type} [Field F] [DecidableEq F] (n : ℕ) (a d : ℕ → Polynomial F) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (J k e : ℕ) (δ : ℕ → ℝ) : ℝ :=
  ∑ᶠ f : QuotOf (Qseq p ν J), (AlphaFun n a d p ν J k f) ^ e * Pfun n a d p ν J δ k f

def IsCovering {F : Type} [Field F] (n : ℕ) (a d : ℕ → Polynomial F) : Prop :=
  ∀ f : Polynomial F, ∃ i : ℕ, i < n ∧ d i ∣ f - a i

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n J s : ℕ) (a d p : ℕ → Polynomial F) (ν : ℕ → ℕ) (δ : ℕ → ℝ),
    0 < n →
    0 < J →
    0 < s →
    (∀ i : ℕ, i < n → (d i).Monic) →
    (∀ i : ℕ, i < n → (∀ e : Polynomial F, ((Finset.range n).filter (fun t : ℕ => d t = e)).card ≤ s)) →
    (∃ e : Polynomial F, ((Finset.range n).filter (fun t : ℕ => d t = e)).card = s) →
    1 < (Fintype.card F) ^ (d 0).natDegree →
    (∀ i j : ℕ, i < j → j < n → (Fintype.card F) ^ (d i).natDegree ≤ (Fintype.card F) ^ (d j).natDegree) →
    (∀ i : ℕ, i < J → Irreducible (p i)) →
    (∀ i : ℕ, i < J → (p i).Monic) →
    (∀ i : ℕ, i < J → 0 < ν i) →
    (∀ i j : ℕ, i < J → j < J → i ≠ j → p i ≠ p j) →
    (∀ i j : ℕ, i < j → j < J → (p i).natDegree ≤ (p j).natDegree) →
    (∀ i : ℕ, i < n → d i ∣ Qseq p ν J) →
    (∀ e : Polynomial F, (∀ i : ℕ, i < n → d i ∣ e) → Qseq p ν J ∣ e) →
    (∀ i : ℕ, i < J → 0 ≤ δ i ∧ δ i ≤ 1 / 2) →
    (∑ k ∈ Finset.range J, min (Mfun n a d p ν J k 1 δ) (Mfun n a d p ν J k 2 δ / (4 * δ k * (1 - δ k)))) < 1 →
    ¬ IsCovering n a d

end Audit.A2648s3
