import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774

/-- c-DDT entry: number of x with F(x+a) - c F(x) = b. -/
def cDDT {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => f (x + a) - c * f x = b)).card

/-- c-omega_i: number of b with c-DDT(1, b) = i. -/
def cOmega {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => cDDT f c 1 b = i)).card

/-- c-differential uniformity: max of c-DDT(a, b) over a, b, with a ≠ 0 if c = 1. -/
def cDiffUniformity {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) : ℕ :=
  (Finset.univ.filter (fun p : F × F => c ≠ 1 ∨ p.1 ≠ 0)).sup
    (fun p => cDDT f c p.1 p.2)

/-- a_{p^n}^{(c)} = #E(F) - (|F| + 1), where E : y^2 = x(x-1)(x-c^2) and
#E counts the affine points plus the point at infinity. -/
def ecTrace {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) : ℤ :=
  ((Finset.univ.filter (fun xy : F × F =>
    xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))).card + 1 : ℤ) - ((Fintype.card F : ℤ) + 1)

/-- Theorem 2.1 (c = 0). -/
def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
    (quadraticChar F (-1) = 1 →
      cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) 0 = 1) ∧
    (quadraticChar F (-1) = -1 →
      cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) 0 = 2 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) 0 0 : ℚ) = ((p : ℚ) ^ n - 1) / 2 ∧
      cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) 0 1 = 1 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) 0 2 : ℚ) = ((p : ℚ) ^ n - 1) / 2 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) 0 i = 0)

/-- Theorem 2.2 (c = -1). -/
def claim_2 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
    (quadraticChar F (-1) = 1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 0 : ℚ) = ((p : ℚ) ^ n - 1) / 2 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 1 : ℚ) = ((p : ℚ) ^ n - 3) / 2 ∧
      cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) ((p ^ n + 3) / 4) = 2 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (p ^ n + 3) / 4 →
        cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) i = 0) ∧
    (quadraticChar F (-1) = -1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 0 : ℚ) = (3 * (p : ℚ) ^ n - 5) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 2 : ℚ) = ((p : ℚ) ^ n - 3) / 4 ∧
      cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) ((p ^ n + 1) / 4) = 1 ∧
      cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) ((p ^ n + 5) / 4) = 1 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ (p ^ n + 1) / 4 → i ≠ (p ^ n + 5) / 4 →
        cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) i = 0)

/-- Corollary 2.1. -/
def claim_3 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
    (quadraticChar F (-1) = 1 →
      ((Finset.univ.filter (fun x : F × F × F × F =>
          x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
          x.1 ^ ((p ^ n + 1) / 2) + x.2.1 ^ ((p ^ n + 1) / 2) - x.2.2.1 ^ ((p ^ n + 1) / 2)
            - x.2.2.2 ^ ((p ^ n + 1) / 2) = 0)).card : ℚ) =
        ((p : ℚ) ^ (3 * n) + 9 * (p : ℚ) ^ (2 * n) - 5 * (p : ℚ) ^ n + 3) / 8) ∧
    (quadraticChar F (-1) = -1 →
      ((Finset.univ.filter (fun x : F × F × F × F =>
          x.1 - x.2.1 + x.2.2.1 - x.2.2.2 = 0 ∧
          x.1 ^ ((p ^ n + 1) / 2) + x.2.1 ^ ((p ^ n + 1) / 2) - x.2.2.1 ^ ((p ^ n + 1) / 2)
            - x.2.2.2 ^ ((p ^ n + 1) / 2) = 0)).card : ℚ) =
        ((p : ℚ) ^ (3 * n) + 13 * (p : ℚ) ^ (2 * n) - 9 * (p : ℚ) ^ n + 3) / 8)

/-- Theorem 2.3 (i). -/
def claim_4 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadraticChar F (-1) = 1 →
    quadraticChar F (1 - c ^ 2) = 1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + (ecTrace c : ℚ) + 5) / 8 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - (ecTrace c : ℚ) - 5) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + (ecTrace c : ℚ) + 5) / 8 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) ∧
      cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2

/-- Theorem 2.3 (ii). -/
def claim_5 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadraticChar F (-1) = 1 →
    quadraticChar F (1 - c) = 1 → quadraticChar F (1 + c) = -1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n + (ecTrace c : ℚ) + 1) / 4 +
          (if quadraticChar F 2 = 1 ∧ quadraticChar F c = 1 then 2
           else if quadraticChar F c = -1 then 1 else 0) ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n - (ecTrace c : ℚ) - 7) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) =
        (if quadraticChar F c = -1 then 1 else 0) ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ) =
        ((p : ℚ) ^ n + (ecTrace c : ℚ) - 3 -
          4 * (quadraticChar F 2 : ℚ) * (1 + (quadraticChar F c : ℚ))) / 16 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (p : ℚ) ^ n -
          ((cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) +
           (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) +
           (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) +
           (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ)) ∧
      ∀ i : ℕ, 4 < i → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0

/-- Theorem 2.3 (iii). -/
def claim_6 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadraticChar F (-1) = 1 →
    quadraticChar F (1 - c) = -1 → quadraticChar F (1 + c) = 1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n + (ecTrace c : ℚ) + 1) / 4 +
          (if quadraticChar F 2 = 1 ∧ quadraticChar F c = 1 then 0
           else if quadraticChar F c = -1 then 1 else 2) ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n - (ecTrace c : ℚ) - 7) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) =
        (if quadraticChar F 2 = 1 ∧ quadraticChar F c = 1 then 2
         else if quadraticChar F c = -1 then 1 else 0) ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ) =
        ((p : ℚ) ^ n + (ecTrace c : ℚ) - 3 +
          4 * (quadraticChar F 2 : ℚ) * (1 + (quadraticChar F c : ℚ))) / 16 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (p : ℚ) ^ n -
          ((cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) +
           (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) +
           (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) +
           (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ)) ∧
      ∀ i : ℕ, 4 < i → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0

/-- Theorem 2.4 (i). -/
def claim_7 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n → (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ^ 2 = -1 →
    Even n → (p % 8 = 3 ∨ p % 8 = 7) →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) ∧
      cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2

/-- Theorem 2.4 (ii)(1). The Gaussian integer a + b i stands for a + b c. -/
def claim_8 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n → (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ^ 2 = -1 →
  p % 4 = 1 → ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → Even b → a + b ≡ 1 [ZMOD 4] →
    (p % 8 = 1 ∨ (p % 8 = 5 ∧ Even n)) →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          + 5) / 8 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          - 5) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          + 5) / 8 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) ∧
      cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2

/-- Theorem 2.4 (ii)(2). The Gaussian integer a + b i stands for a + b c. -/
def claim_9 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n → (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ^ 2 = -1 →
  p % 4 = 1 → ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → Even b → a + b ≡ 1 [ZMOD 4] →
    p % 8 = 5 → Odd n →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (7 * (p : ℚ) ^ n - ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          - 5) / 16 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n + ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          + 5) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n - ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          - 7) / 4 ∧
      cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 = 1 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ) =
        ((p : ℚ) ^ n + ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ)
          - 3) / 16 ∧
      ∀ i : ℕ, 4 < i → cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0

/-- Theorem 2.5 (i). -/
def claim_10 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadraticChar F (-1) = -1 →
    quadraticChar F (-1) = -1 → quadraticChar F (1 - c ^ 2) = 1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (3 * (p : ℚ) ^ n + (ecTrace c : ℚ) - 3) / 8 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n - (ecTrace c : ℚ) + 1) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        (3 * (p : ℚ) ^ n + (ecTrace c : ℚ) + 1) / 8

/-- Theorem 2.5 (ii). -/
def claim_11 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadraticChar F (-1) = -1 →
    quadraticChar F (-1) = -1 → quadraticChar F (1 - c) = 1 → quadraticChar F (1 + c) = -1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (3 * (p : ℚ) ^ n + (ecTrace c : ℚ) - 21) / 8 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n - (ecTrace c : ℚ) + 1) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        (3 * (p : ℚ) ^ n + (ecTrace c : ℚ) + 19) / 8

/-- Theorem 2.5 (iii). -/
def claim_12 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p ^ n →
  ∀ c : F, c ≠ 0 → c ≠ 1 → c ≠ -1 → quadraticChar F (-1) = -1 →
    quadraticChar F (-1) = -1 → quadraticChar F (1 - c) = -1 → quadraticChar F (1 + c) = 1 →
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (3 * (p : ℚ) ^ n + (ecTrace c : ℚ) + 3 + 4 * (quadraticChar F 2 : ℚ)) / 8 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n - (ecTrace c : ℚ) + 1) / 4 ∧
      (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        (3 * (p : ℚ) ^ n + (ecTrace c : ℚ) - 5 - 4 * (quadraticChar F 2 : ℚ)) / 8

instance fact_prime_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

theorem qc_one {F : Type} [Field F] [Fintype F] [DecidableEq F] (a r : F) (ha : a ≠ 0)
    (h : a = r * r) : quadraticChar F a = 1 :=
  (quadraticChar_one_iff_isSquare ha).mpr ⟨r, h⟩

theorem qc_neg {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F)
    (h : ∀ r : F, a ≠ r * r) : quadraticChar F a = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (fun ⟨r, hr⟩ => h r hr)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h1 := (h 7 1 (by norm_num) (by norm_num) le_rfl (ZMod 7) (by simp [ZMod.card])).2
    (qc_neg _ (by decide))
  have hw : cOmega (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) (-1) 2 = 2 := by decide
  have h2 := h1.2.1
  rw [hw] at h2
  norm_num at h2

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have h1 := h 13 1 (by norm_num) (by norm_num) le_rfl (ZMod 13) (by simp [ZMod.card]) 2
    (by decide) (by decide) (by decide) (qc_one _ 5 (by decide) (by decide))
    (qc_one _ 6 (by decide) (by decide))
  have hw : cOmega (fun x : ZMod 13 => x ^ ((13 ^ 1 + 1) / 2)) 2 0 = 2 := by decide
  have ha : ecTrace (2 : ZMod 13) = 2 := by decide
  have h2 := h1.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have h1 := h 5 1 (by norm_num) (by norm_num) le_rfl (ZMod 5) (by simp [ZMod.card]) 2
    (by decide) (by decide) (by decide) (qc_one _ 2 (by decide) (by decide))
    (qc_one _ 2 (by decide) (by decide)) (qc_neg _ (by decide))
  have hw : cOmega (fun x : ZMod 5 => x ^ ((5 ^ 1 + 1) / 2)) 2 2 = 0 := by decide
  have ha : ecTrace (2 : ZMod 5) = 2 := by decide
  have h2 := h1.2.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have h1 := h 5 1 (by norm_num) (by norm_num) le_rfl (ZMod 5) (by simp [ZMod.card]) 3
    (by decide) (by decide) (by decide) (qc_one _ 2 (by decide) (by decide))
    (qc_neg _ (by decide)) (qc_one _ 2 (by decide) (by decide))
  have hw : cOmega (fun x : ZMod 5 => x ^ ((5 ^ 1 + 1) / 2)) 3 2 = 0 := by decide
  have ha : ecTrace (3 : ZMod 5) = 2 := by decide
  have h2 := h1.2.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have h1 := h 17 1 (by norm_num) le_rfl (Or.inl (by norm_num)) (ZMod 17)
    (by simp [ZMod.card]) 4 (by decide) (by norm_num) 1 4 (by norm_num) ⟨2, by norm_num⟩
    (by decide) (Or.inl (by norm_num))
  have hw : cOmega (fun x : ZMod 17 => x ^ ((17 ^ 1 + 1) / 2)) 4 0 = 2 := by decide
  have hre : ((⟨1, 4⟩ : GaussianInt) ^ 1 + (⟨1, -4⟩ : GaussianInt) ^ 1).re = 2 := by decide
  have h2 := h1.1
  rw [hw, hre] at h2
  norm_num at h2

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have h1 := h 13 1 (by norm_num) le_rfl (Or.inl (by norm_num)) (ZMod 13)
    (by simp [ZMod.card]) 5 (by decide) (by norm_num) 3 2 (by norm_num) ⟨1, by norm_num⟩
    (by decide) (by norm_num) ⟨0, by norm_num⟩
  have hw : cOmega (fun x : ZMod 13 => x ^ ((13 ^ 1 + 1) / 2)) 5 2 = 4 := by decide
  have hre : ((⟨3, 2⟩ : GaussianInt) ^ 1 + (⟨3, -2⟩ : GaussianInt) ^ 1).re = 6 := by decide
  have h2 := h1.2.2.1
  rw [hw, hre] at h2
  norm_num at h2

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have h1 := h 7 1 (by norm_num) (by norm_num) le_rfl (ZMod 7) (by simp [ZMod.card]) 2
    (by decide) (by decide) (by decide) (qc_neg _ (by decide)) (qc_neg _ (by decide))
    (qc_one _ 2 (by decide) (by decide))
  have hw : cOmega (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) 2 0 = 2 := by decide
  have ha : ecTrace (2 : ZMod 7) = 0 := by decide
  have h2 := h1.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have h1 := h 7 1 (by norm_num) (by norm_num) le_rfl (ZMod 7) (by simp [ZMod.card]) 4
    (by decide) (by decide) (by decide) (qc_neg _ (by decide)) (qc_neg _ (by decide))
    (qc_one _ 2 (by decide) (by decide)) (qc_neg _ (by decide))
  have hw : cOmega (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) 4 0 = 2 := by decide
  have ha : ecTrace (4 : ZMod 7) = 0 := by decide
  have h2 := h1.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have h1 := h 7 1 (by norm_num) (by norm_num) le_rfl (ZMod 7) (by simp [ZMod.card]) 3
    (by decide) (by decide) (by decide) (qc_neg _ (by decide)) (qc_neg _ (by decide))
    (qc_neg _ (by decide)) (qc_one _ 2 (by decide) (by decide))
  have hw : cOmega (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) 3 1 = 3 := by decide
  have ha : ecTrace (3 : ZMod 7) = 0 := by decide
  have h2 := h1.2.1
  rw [hw, ha] at h2
  norm_num at h2

instance fact_prime_3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance fact_irred_F9 : Fact (∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩

instance fintype_F9 : Fintype (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hcard : Fintype.card (QuadraticAlgebra (ZMod 3) (-1) 0) = 3 ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0)]
    simp [Fintype.card_prod, ZMod.card]
  have h1 := h 3 2 (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, ⟨1, rfl⟩⟩)
    (QuadraticAlgebra (ZMod 3) (-1) 0) hcard ⟨0, 1⟩ (by decide) ⟨1, rfl⟩ (Or.inl (by norm_num))
  have hw : cOmega (fun x : QuadraticAlgebra (ZMod 3) (-1) 0 => x ^ ((3 ^ 2 + 1) / 2))
      ⟨0, 1⟩ 0 = 2 := by decide
  have h2 := h1.1
  rw [hw] at h2
  norm_num at h2

end Audit.A3774
