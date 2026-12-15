import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s18

def hammingWeight {n : Nat} {K : Type} [Zero K] [DecidableEq K] (c : Fin n → K) : Nat :=
  (Finset.univ.filter fun i => c i ≠ 0).card

def isCodeWithParameters {n k d : Nat} {K : Type} [Field K] [DecidableEq K] [Fintype K]
    (C : Submodule K (Fin n → K)) : Prop :=
  Module.finrank K C = k ∧
  (∀ c : Fin n → K, c ∈ C → c ≠ 0 → d ≤ hammingWeight c) ∧
  (∃ c : Fin n → K, c ∈ C ∧ c ≠ 0 ∧ hammingWeight c = d)

def isHermitianSelfOrthogonal {n q : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ c : Fin n → K, c ∈ C → ∀ e : Fin n → K, e ∈ C →
    ∑ i : Fin n, c i * (e i) ^ q = 0

def isHermitianLCD {n q : Nat} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ x : Fin n → K, x ∈ C →
    (∀ c : Fin n → K, c ∈ C → ∑ i : Fin n, x i * (c i) ^ q = 0) → x = 0

def scaledBlockMatrix {n k : Nat} {K : Type} [Field K]
    (P : Matrix (Fin k) (Fin (n - k)) K) (α : K) : Matrix (Fin k) (Fin n) K :=
  Matrix.of fun i j =>
    if h : j.val < k then
      (if i.val = j.val then (1 : K) else 0)
    else
      α * P i ⟨j.val - k, by have hj := j.isLt; omega⟩

def codeGeneratedByScaledBlock {n k : Nat} {K : Type} [Field K]
    (P : Matrix (Fin k) (Fin (n - k)) K) (α : K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun i => scaledBlockMatrix P α i)

def isPrimitiveElement {K : Type} [Field K] (γ : K) : Prop :=
  γ ≠ 0 ∧ ∀ x : K, x ≠ 0 → ∃ i : Nat, γ ^ i = x

def claim_1 : Prop :=
  ∀ (p m q : Nat), Nat.Prime p → 0 < m → q = p ^ m →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = q ^ 2 →
  ∀ (n k d : Nat), k ≤ n →
  ∀ (P : Matrix (Fin k) (Fin (n - k)) K)
  (C : Submodule K (Fin n → K)),
    C = codeGeneratedByScaledBlock P 1 →
    isCodeWithParameters (C := C) (k := k) (d := d) →
    isHermitianSelfOrthogonal (q := q) (C := C) →
  ∀ (γ : K), isPrimitiveElement γ →
  ∀ (α : K), α ≠ 0 →
    (∀ i : Nat, i ≤ q → α ≠ γ ^ ((q - 1) * i)) →
    isCodeWithParameters (C := codeGeneratedByScaledBlock P α) (k := k) (d := d) ∧
    isHermitianLCD (q := q) (C := codeGeneratedByScaledBlock P α)

end Audit.A3454s18
