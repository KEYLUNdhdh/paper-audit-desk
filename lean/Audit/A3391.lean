import Mathlib

set_option autoImplicit false

namespace Audit.A3391

def inF3 {F : Type} [Field F] (u : F) : Prop :=
  u = 0 ∨ u = 1 ∨ u = -1

def inU0 {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) : Prop :=
  quadraticChar F (u + 1) ≠ quadraticChar F (u - 1)

def inU0MinusF3 {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) : Prop :=
  inU0 u ∧ ¬ inF3 u

noncomputable def sqrtChi (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : F) : F :=
  if h : ∃ y : F, y ^ 2 = x ∧ quadraticChar F y = 1 then Classical.choose h else 0

noncomputable def phiU {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) : F :=
  1 + sqrtChi F (1 - u ^ 2)

def g1 {F : Type} [Field F] (u x : F) : F := -(u + 1) * x

def g2 {F : Type} [Field F] (u x : F) : F := x * (x - 1 - u)

def g3 {F : Type} [Field F] (u x : F) : F := x * (x - 1 + u)

def g4 {F : Type} [Field F] (u x : F) : F := x ^ 2 - x + u ^ 2

noncomputable def g5 {F : Type} [Field F] [Fintype F] [DecidableEq F] (u x : F) : F :=
  -(phiU u) * (x + u ^ 2 / phiU u)

def nhF {F : Type} [Field F] (n : ℕ) (u x : F) : F :=
  u * x ^ ((3 ^ n - 1) / 2 - 1) + x ^ (3 ^ n - 2)

def deltaNH {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (u a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => nhF n u (x + a) - nhF n u x = b)).card

def N1_count {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (u a b : F) : ℕ :=
  (({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b)).card

def N2_count {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (u a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ≠ -a ∧ nhF n u (x + a) - nhF n u x = b)).card

def NI {F : Type} [Field F] [Fintype F] [DecidableEq F] (u a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F =>
    quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 ∧
    b * x ^ 2 + a * b * x + a * (u + 1) = 0)).card

def NII {F : Type} [Field F] [Fintype F] [DecidableEq F] (u a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F =>
    quadraticChar F (x + a) = 1 ∧ quadraticChar F x = -1 ∧
    b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0)).card

def NIII {F : Type} [Field F] [Fintype F] [DecidableEq F] (u a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F =>
    quadraticChar F (x + a) = -1 ∧ quadraticChar F x = 1 ∧
    b * x ^ 2 - (u - a * b) * x + a * (u + 1) = 0)).card

def NIV {F : Type} [Field F] [Fintype F] [DecidableEq F] (u a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F =>
    quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 ∧
    b * x ^ 2 + a * b * x - a * (u - 1) = 0)).card

def omegaNH {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (u : F) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : F × F => p.1 ≠ 0 ∧ deltaNH n u p.1 p.2 = i)).card

def Gamma3 {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) : ℤ :=
  ∑ z : F, quadraticChar F (g1 u z * g4 u z)

def Gamma4 {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) : ℤ :=
  ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z)

noncomputable def epsNH {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) : ℤ :=
  if (quadraticChar F u = quadraticChar F (u + 1) ∧
        quadraticChar F ((u + 1) * sqrtChi F (1 - u ^ 2) + (u - 1) ^ 2) = -1) ∨
     (quadraticChar F u = quadraticChar F (u - 1) ∧
        quadraticChar F ((1 - u) * sqrtChi F (1 - u ^ 2) + (u + 1) ^ 2) = -1)
  then 1 else 0

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F],
    Odd (Fintype.card F) →
    ∀ a₂ a₁ a₀ : F, a₂ ≠ 0 →
    let d : F := a₁ ^ 2 - 4 * a₀ * a₂
    ∑ a : F, quadraticChar F (a₂ * a ^ 2 + a₁ * a + a₀) =
      if d ≠ 0 then -quadraticChar F a₂
      else ((Fintype.card F : ℤ) - 1) * quadraticChar F a₂

def claim_2 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    (∑ z : F, quadraticChar F (g1 u z * g2 u z) = -1) ∧
    (∑ z : F, quadraticChar F (g1 u z * g3 u z) = -1) ∧
    (∑ z : F, quadraticChar F (g1 u z * g5 u z) = 1) ∧
    (∑ z : F, quadraticChar F (g2 u z * g3 u z) = -2) ∧
    (∑ z : F, quadraticChar F (g1 u z * g2 u z * g5 u z) = 2) ∧
    (∑ z : F, quadraticChar F (g1 u z * g3 u z * g5 u z) = 2)

def claim_3 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    ∑ z : F, quadraticChar F (g4 u z * g5 u z) = -quadraticChar F (phiU u)

def claim_4 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    ∑ z : F, quadraticChar F (g1 u z * g4 u z * g5 u z) = 1 + quadraticChar F (phiU u)

def claim_5 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    (∑ z : F, quadraticChar F (g1 u z * g3 u z * g4 u z * g5 u z) =
      2 - quadraticChar F (sqrtChi F (1 - u ^ 2) + 1 + u)) ∧
    (∑ z : F, quadraticChar F (g1 u z * g2 u z * g4 u z * g5 u z) =
      2 - quadraticChar F (sqrtChi F (1 - u ^ 2) + 1 - u))

def claim_6 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    ∑ z : F, quadraticChar F (g2 u z * g3 u z * g4 u z) = -2

def claim_7 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    ∑ z : F, quadraticChar F (g1 u z * g4 u z) +
      ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z) = 0

def claim_8 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    (∑ z : F, quadraticChar F (g2 u z * g4 u z) +
      ∑ z : F, quadraticChar F (g1 u z * g2 u z * g4 u z) = -2) ∧
    (∑ z : F, quadraticChar F (g3 u z * g4 u z) +
      ∑ z : F, quadraticChar F (g1 u z * g3 u z * g4 u z) = -2)

def claim_9 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    ∑ z : F, quadraticChar F (g2 u z * g3 u z * g5 u z) +
      ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g5 u z) = 2

def claim_10 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    ∑ z : F, quadraticChar F (g2 u z * g3 u z * g4 u z * g5 u z) +
      ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z) = 2

def claim_11 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    (∑ z : F, quadraticChar F (g2 u z * g5 u z) +
      ∑ z : F, quadraticChar F (g3 u z * g4 u z * g5 u z) =
        quadraticChar F (sqrtChi F (1 - u ^ 2) + 1 + u)) ∧
    (∑ z : F, quadraticChar F (g3 u z * g5 u z) +
      ∑ z : F, quadraticChar F (g2 u z * g4 u z * g5 u z) =
        quadraticChar F (sqrtChi F (1 - u ^ 2) + 1 - u))

def claim_12 : Prop :=
  ∀ (n : ℕ), Odd n → 0 < n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a : F), a ≠ 0 →
    (∀ b : F, N1_count n u a b =
      if b = a⁻¹ ∧ u = 0 then 2
      else if u ≠ 0 ∧ (b = a⁻¹ * (1 + u * (quadraticChar F a : F)) ∨
                       b = a⁻¹ * (1 - u * (quadraticChar F a : F))) then 1
      else 0) ∧
    (((u = 1 ∨ u = -1) → N2_count n u a 0 = (3 ^ n - 3) / 4) ∧
     ((inU0 u ∧ u ≠ 1 ∧ u ≠ -1) → N2_count n u a 0 = 0))

def claim_13 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 → b ≠ 0 →
    (NI u a b = 1 ↔
      quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
      quadraticChar F ((u + 1) / (a * b)) = -1) ∧
    (NIV u a b = 1 ↔
      quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
      quadraticChar F ((u + 1) / (a * b)) = -1)

def claim_14 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 → b ≠ 0 →
    ((quadraticChar F (1 - (u + 1) / (a * b)) = 0 ∨
      quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∨
      (quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F ((u + 1) / (a * b)) = 1)) → NI u a b = 0) ∧
    ((quadraticChar F (1 + (u - 1) / (a * b)) = 0 ∨
      quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∨
      (quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F ((u + 1) / (a * b)) = 1)) → NIV u a b = 0)

def claim_15 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 → b ≠ 0 →
    (NII u a b + NIII u a b = 2 ↔
      quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
      quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1)

def claim_16 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 → b ≠ 0 →
    (NII u a b + NIII u a b = 1 ↔
      quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 0 ∧
      quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = 1)

def claim_17 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 → b ≠ 0 →
    (quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1 ∨
     (quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 0 ∧
      quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = -1) ∨
     (quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
      quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1)) →
    NII u a b + NIII u a b = 0

def claim_18 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 →
    (deltaNH n u a b = 4 ↔
      b ≠ 0 ∧
      quadraticChar F ((u + 1) / (a * b)) = -1 ∧
      quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
      quadraticChar F (1 - (u - 1) / (a * b)) = 1 ∧
      quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
      quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1)

def claim_19 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 →
    (deltaNH n u a b = 3 ↔
      ((a * b = 1 + u ∨ a * b = 1 - u) ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1))

def claim_20 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 →
    (deltaNH n u a b = 2 ↔
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1))

def claim_21 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 →
    (deltaNH n u a b = 1 ↔
      ((a * b = 1 + u ∨ a * b = 1 - u) ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      ((a * b = 1 + u ∨ a * b = 1 - u) ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1) ∨
      (quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 0 ∧
       quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = 1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (a * (u + 1) / b) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1))

def claim_22 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 →
    (deltaNH n u a b = 0 ↔
      b = 0 ∨
      (quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 0 ∧
       quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = -1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = -1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1) ∨
      (b ≠ 0 ∧
       quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
       quadraticChar F (a * (u + 1) / b) = 1 ∧
       quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
       quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
       quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = -1))

def claim_23 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ u : F, inU0MinusF3 u →
    let q : ℚ := (3 : ℚ) ^ n
    let e : ℚ := (epsNH u : ℚ)
    let g3v : ℚ := (Gamma3 u : ℚ)
    let g4v : ℚ := (Gamma4 u : ℚ)
    ((omegaNH n u 0 : ℚ) = (q - 1) * (-1 + e + (5 * 3 ^ (n + 1) - 17 - g4v) / 32)) ∧
    ((omegaNH n u 1 : ℚ) = (q - 1) * (3 - e + (3 ^ (n + 1) + 3 + 2 * g3v + g4v) / 16)) ∧
    ((omegaNH n u 2 : ℚ) = (q - 1) * (-e + (q - 7 - g3v) / 4)) ∧
    ((omegaNH n u 3 : ℚ) = (q - 1) * (e + (q + 1 + 2 * g3v - g4v) / 16)) ∧
    ((omegaNH n u 4 : ℚ) = (q - 1) / 32 * (q + 1 + g4v))

def claim_24 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a : F), a ≠ 0 →
    (∀ b : F, N1_count n u a b =
      if b = a⁻¹ ∧ u = 0 then 2
      else if u ≠ 0 ∧ (b = a⁻¹ * (1 + u * (quadraticChar F a : F)) ∨
                       b = a⁻¹ * (1 - u * (quadraticChar F a : F))) then 1
      else 0) ∧
    (((u = 1 ∨ u = -1) → N2_count n u a 0 = (3 ^ n - 3) / 4) ∧
     ((inU0 u ∧ u ≠ 1 ∧ u ≠ -1) → N2_count n u a 0 = 0))

def claim_25 : Prop :=
  ∀ (n : ℕ), Odd n →
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 3 ^ n →
  ∀ (u a b : F), inU0MinusF3 u → a ≠ 0 →
    (deltaNH n u a b = 4 ↔
      b ≠ 0 ∧
      quadraticChar F ((u + 1) / (a * b)) = -1 ∧
      quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
      quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
      quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
      quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1)

lemma ringChar_ne_two_of_odd_card {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have hev := FiniteField.even_card_of_char_two h2
  obtain ⟨k, hk⟩ := hodd
  omega

lemma two_ne_zero_of_odd_card {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  have h2 := ringChar_ne_two_of_odd_card hodd
  intro hz
  exact h2 (CharP.ringChar_of_prime_eq_zero Nat.prime_two hz)

lemma chi_inv {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hmul := map_mul (quadraticChar F) x x⁻¹
    rw [mul_inv_cancel₀ hx, MulChar.map_one] at hmul
    rcases quadraticChar_dichotomy hx with h1 | h1 <;> rw [h1] at hmul <;> omega

lemma chi_div {F : Type} [Field F] [Fintype F] [DecidableEq F] (x y : F) :
    quadraticChar F (x / y) = quadraticChar F x * quadraticChar F y := by
  rw [div_eq_mul_inv, map_mul, chi_inv]

lemma chi_sq_mul {F : Type} [Field F] [Fintype F] [DecidableEq F] {a : F} (ha : a ≠ 0) (b : F) :
    quadraticChar F (a ^ 2 * b) = quadraticChar F b := by
  rw [map_mul, quadraticChar_sq_one' ha, one_mul]

lemma sum_sq_sub_const {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (d : F) (hd : d ≠ 0) :
    ∑ y : F, quadraticChar F (y ^ 2 - d) = -1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
  have hfib : ∑ y : F, quadraticChar F (y ^ 2 - d) =
      ∑ t : F, (↑(Finset.univ.filter (fun y : F => y ^ 2 = t + d)).card : ℤ) * quadraticChar F t := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun y : F => y ^ 2 - d) (fun t => quadraticChar F t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hflt : Finset.univ.filter (fun y : F => y ^ 2 - d = t) =
        Finset.univ.filter (fun y : F => y ^ 2 = t + d) := by
      ext y; simp [sub_eq_iff_eq_add]
    rw [hflt]
  rw [hfib]
  have hcnt : ∀ t : F, (↑(Finset.univ.filter (fun y : F => y ^ 2 = t + d)).card : ℤ) =
      quadraticChar F (t + d) + 1 := by
    intro t
    have hcs := quadraticChar_card_sqrts hF (t + d)
    have heq : {x : F | x ^ 2 = t + d}.toFinset = Finset.univ.filter (fun y : F => y ^ 2 = t + d) := by
      ext y; simp
    rw [← heq]
    exact hcs
  simp_rw [hcnt, add_mul, one_mul, Finset.sum_add_distrib, quadraticChar_sum_zero hF, add_zero]
  have hsplit : ∑ t : F, quadraticChar F (t + d) * quadraticChar F t =
      quadraticChar F (0 + d) * quadraticChar F 0 +
      ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F (t + d) * quadraticChar F t := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  rw [hsplit, quadraticChar_zero, mul_zero, zero_add]
  have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
      quadraticChar F (t + d) * quadraticChar F t = quadraticChar F (1 + d * t⁻¹) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    rw [← chi_inv t, ← map_mul]
    congr 1
    field_simp [ht0]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * t⁻¹) =
      ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + u) := by
    refine Finset.sum_bij (fun t _ => d * t⁻¹) ?_ ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      exact Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero ht0), Finset.mem_univ _⟩
    · intro t₁ _ t₂ _ h
      have := mul_left_cancel₀ hd h
      exact inv_injective this
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      refine ⟨d * u⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hu0), Finset.mem_univ _⟩, ?_⟩
      field_simp [hd, hu0]
    · intro t _; rfl
  rw [hbij]
  have hall : ∑ u : F, quadraticChar F (1 + u) = 0 := by
    have h1 := quadraticChar_sum_zero hF
    rw [← h1]
    refine Finset.sum_bij (fun u _ => 1 + u) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_left_cancel h) (fun v _ => ⟨v - 1, Finset.mem_univ _, by ring⟩) (fun _ _ => rfl)
  have hsub := Finset.add_sum_erase Finset.univ (fun u : F => quadraticChar F (1 + u)) (Finset.mem_univ (0 : F))
  rw [hall, add_zero, MulChar.map_one] at hsub
  omega

theorem prove_claim_1 : claim_1 := by
  intro F _ _ _ hodd a₂ a₁ a₀ ha₂ d
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have h4ne : (4 : F) ≠ 0 := by
    have h4 : (4 : F) = 2 * 2 := by ring
    rw [h4]
    exact mul_ne_zero h2ne h2ne
  have hchi4 : quadraticChar F (4 * a₂) = quadraticChar F a₂ := by
    have h4 : (4 : F) = 2 ^ 2 := by ring
    rw [h4]
    exact chi_sq_mul h2ne a₂
  have hlin : ∑ a : F, quadraticChar F (4 * a₂ * (a₂ * a ^ 2 + a₁ * a + a₀)) =
      ∑ y : F, quadraticChar F (y ^ 2 - d) := by
    have heq : ∀ a : F, 4 * a₂ * (a₂ * a ^ 2 + a₁ * a + a₀) = (2 * a₂ * a + a₁) ^ 2 - d := by
      intro a
      dsimp [d]
      ring
    simp_rw [heq]
    refine Finset.sum_bij (fun a _ => 2 * a₂ * a + a₁) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x _ y _ h
      have h2a : 2 * a₂ ≠ 0 := mul_ne_zero h2ne ha₂
      exact mul_left_cancel₀ h2a (add_right_cancel h)
    · intro y _
      refine ⟨(y - a₁) / (2 * a₂), Finset.mem_univ _, ?_⟩
      have h2a : 2 * a₂ ≠ 0 := mul_ne_zero h2ne ha₂
      field_simp [h2a]
      ring
  have hmul : quadraticChar F a₂ * ∑ a : F, quadraticChar F (a₂ * a ^ 2 + a₁ * a + a₀) =
      ∑ y : F, quadraticChar F (y ^ 2 - d) := by
    rw [← hchi4, Finset.mul_sum, ← hlin]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_mul]
  have hsq : quadraticChar F a₂ ^ 2 = 1 := quadraticChar_sq_one ha₂
  by_cases hd : d ≠ 0
  · rw [if_pos hd]
    rw [sum_sq_sub_const hodd d hd] at hmul
    have hmul2 := congrArg (fun z => quadraticChar F a₂ * z) hmul
    rw [← mul_assoc, ← sq, hsq, one_mul] at hmul2
    linarith
  · push_neg at hd
    rw [if_neg (not_not.mpr hd)]
    have hzero : ∑ y : F, quadraticChar F (y ^ 2 - d) = (Fintype.card F : ℤ) - 1 := by
      rw [hd]
      simp only [sub_zero]
      have hsplit : ∑ y : F, quadraticChar F (y ^ 2) =
          quadraticChar F (0 ^ 2) + ∑ y ∈ Finset.univ.erase (0 : F), quadraticChar F (y ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
      rw [hsplit]
      have h0 : quadraticChar F ((0 : F) ^ 2) = 0 := by simp [quadraticChar_zero]
      have h1 : ∀ y ∈ Finset.univ.erase (0 : F), quadraticChar F (y ^ 2) = (1 : ℤ) := fun y hy =>
        quadraticChar_sq_one' (Finset.mem_erase.mp hy).1
      rw [h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      have hpos : 0 < Fintype.card F := Fintype.card_pos
      omega
    rw [hzero] at hmul
    have hmul2 := congrArg (fun z => quadraticChar F a₂ * z) hmul
    rw [← mul_assoc, ← sq, hsq, one_mul, mul_comm] at hmul2
    exact hmul2

lemma odd_card_of_card_three_pow {F : Type} [Fintype F] {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) : Odd (Fintype.card F) := by
  rw [hcard]
  exact Odd.pow (by decide : Odd 3)

lemma ringChar_eq_three {F : Type} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card F = 3 ^ n) : ringChar F = 3 := by
  have hdvd3 : 3 ∣ Fintype.card F := by rw [hcard]; exact dvd_pow_self 3 (Nat.ne_of_gt hn)
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : 3 ∣ ringChar F := (prime_dvd_char_iff_dvd_card 3).mpr hdvd3
  have hodd := odd_card_of_card_three_pow hcard
  have h2nd : ¬ 2 ∣ Fintype.card F := by
    obtain ⟨k, hk⟩ := hodd
    omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2ndc : ¬ 2 ∣ ringChar F := fun h => h2nd ((prime_dvd_char_iff_dvd_card 2).mp h)
  have hne0 : ringChar F ≠ 0 := fun h => h2ndc (h ▸ dvd_zero 2)
  have hp : Nat.Prime (ringChar F) := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hne0
  exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3).symm

lemma three_eq_zero_of_card {F : Type} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card F = 3 ^ n) : (3 : F) = 0 := by
  have hrc := ringChar_eq_three hn hcard
  have h3d : ringChar F ∣ 3 := by rw [hrc]
  simpa using (ringChar.spec F 3).mpr h3d

lemma chi_neg_one_of_odd_pow {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) : quadraticChar F (-1) = -1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card (odd_card_of_card_three_pow hcard)
  rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four, hcard]
  obtain ⟨k, rfl⟩ := hodd
  have hmod : ∀ m : ℕ, 3 ^ (2 * m + 1) % 4 = 3 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have : 3 ^ (2 * (m + 1) + 1) = 9 * 3 ^ (2 * m + 1) := by ring
      omega
  have hm := hmod k
  have hm2 : 3 ^ (2 * k + 1) % 2 ≠ 0 := by omega
  simp [hm, hm2]

lemma chi_cube {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F (x ^ 3) = quadraticChar F x := by
  have h3 : x ^ 3 = x ^ 2 * x := by ring
  rw [h3]
  by_cases hx : x = 0
  · simp [hx]
  · exact chi_sq_mul hx x

lemma add_cube_char3 {F : Type} [Field F] (h3 : (3 : F) = 0) (x y : F) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + (3 : F) * x * y * (x + y) := by ring
    _ = x ^ 3 + y ^ 3 := by rw [h3]; ring

lemma card_quad_roots {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {A : F} (hA : A ≠ 0) (B C : F) :
    (↑(Finset.univ.filter (fun x : F => A * x ^ 2 + B * x + C = 0)).card : ℤ) =
      1 + quadraticChar F (B ^ 2 - 4 * A * C) := by
  have hF := ringChar_ne_two_of_odd_card hodd
  have h2ne := two_ne_zero_of_odd_card hodd
  have h4ne : (4 : F) ≠ 0 := by
    have h4 : (4 : F) = 2 * 2 := by ring
    rw [h4]
    exact mul_ne_zero h2ne h2ne
  have h2A : 2 * A ≠ 0 := mul_ne_zero h2ne hA
  have h4A : 4 * A ≠ 0 := mul_ne_zero h4ne hA
  have hiff : ∀ x : F, A * x ^ 2 + B * x + C = 0 ↔ (2 * A * x + B) ^ 2 = B ^ 2 - 4 * A * C := by
    intro x
    constructor
    · intro h
      calc (2 * A * x + B) ^ 2 = 4 * A * (A * x ^ 2 + B * x + C) + (B ^ 2 - 4 * A * C) := by ring
        _ = B ^ 2 - 4 * A * C := by rw [h, mul_zero, zero_add]
    · intro h
      have h1 : 4 * A * (A * x ^ 2 + B * x + C) = 0 := by
        calc 4 * A * (A * x ^ 2 + B * x + C) = (2 * A * x + B) ^ 2 - (B ^ 2 - 4 * A * C) := by ring
          _ = 0 := by rw [h, sub_self]
      exact (mul_eq_zero.mp h1).resolve_left h4A
  have hbij : (Finset.univ.filter (fun x : F => A * x ^ 2 + B * x + C = 0)).card =
      (Finset.univ.filter (fun y : F => y ^ 2 = B ^ 2 - 4 * A * C)).card := by
    refine Finset.card_bij (fun x _ => 2 * A * x + B) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hiff x).mp hx
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel₀ h2A (add_right_cancel h)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(y - B) / (2 * A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hiff]
        have heq : 2 * A * ((y - B) / (2 * A)) + B = y := by field_simp [h2A]; ring
        rw [heq]
        exact hy
      · field_simp [h2A]; ring
  rw [hbij]
  have hcs := quadraticChar_card_sqrts hF (B ^ 2 - 4 * A * C)
  have heq : {x : F | x ^ 2 = B ^ 2 - 4 * A * C}.toFinset =
      Finset.univ.filter (fun y : F => y ^ 2 = B ^ 2 - 4 * A * C) := by
    ext y; simp
  rw [← heq, hcs, add_comm]

lemma u_props {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F} (hu : inU0MinusF3 u) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 ∧ u + 1 ≠ 0 ∧ u - 1 ≠ 0 ∧ 1 - u ^ 2 ≠ 0 ∧
    quadraticChar F (u + 1) * quadraticChar F (u - 1) = -1 ∧
    quadraticChar F (1 - u ^ 2) = 1 ∧
    (sqrtChi F (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 ∧
    quadraticChar F (sqrtChi F (1 - u ^ 2)) = 1 ∧
    sqrtChi F (1 - u ^ 2) ≠ 0 ∧
    phiU u ≠ 0 ∧
    u ^ 2 / phiU u = 1 - sqrtChi F (1 - u ^ 2) ∧
    quadraticChar F (phiU u) = -quadraticChar F (u + 1) ∧
    quadraticChar F ((u + 1) * phiU u) = -1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases hu with ⟨hu0, hnf3⟩
  have hu_ne0 : u ≠ 0 := fun h => hnf3 (Or.inl h)
  have hu_ne1 : u ≠ 1 := fun h => hnf3 (Or.inr (Or.inl h))
  have hu_nem1 : u ≠ -1 := fun h => hnf3 (Or.inr (Or.inr h))
  have hup1 : u + 1 ≠ 0 := fun h => hu_nem1 (eq_neg_of_add_eq_zero_left h)
  have hum1 : u - 1 ≠ 0 := fun h => hu_ne1 (sub_eq_zero.mp h)
  have h1mu2 : 1 - u ^ 2 ≠ 0 := by
    have heq : 1 - u ^ 2 = -(u + 1) * (u - 1) := by ring
    rw [heq]
    exact mul_ne_zero (neg_ne_zero.mpr hup1) hum1
  have hprod : quadraticChar F (u + 1) * quadraticChar F (u - 1) = -1 := by
    rcases quadraticChar_dichotomy hup1 with h1 | h1 <;>
    rcases quadraticChar_dichotomy hum1 with h2 | h2 <;>
    simp_all [inU0]
  have hchi1mu2 : quadraticChar F (1 - u ^ 2) = 1 := by
    have heq : 1 - u ^ 2 = (-1) * ((u + 1) * (u - 1)) := by ring
    rw [heq, map_mul, map_mul, hneg1, hprod]
    ring
  have hex : ∃ y : F, y ^ 2 = 1 - u ^ 2 ∧ quadraticChar F y = 1 := by
    have hsq : IsSquare (1 - u ^ 2) := by
      by_contra hns
      have h := quadraticChar_neg_one_iff_not_isSquare.mpr hns
      rw [hchi1mu2] at h
      omega
    rcases hsq with ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h; rw [h, mul_zero] at hy; exact h1mu2 hy
    rcases quadraticChar_dichotomy hy0 with hc | hc
    · exact ⟨y, by rw [sq, hy], hc⟩
    · refine ⟨-y, by rw [neg_sq, sq, hy], ?_⟩
      have hmy : -y = (-1) * y := by ring
      rw [hmy, map_mul, hneg1, hc]
      ring
  have hsq_eq : (sqrtChi F (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 := by
    unfold sqrtChi
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).1
  have hsq_chi : quadraticChar F (sqrtChi F (1 - u ^ 2)) = 1 := by
    unfold sqrtChi
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2
  have hs0 : sqrtChi F (1 - u ^ 2) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq_eq
    exact h1mu2 hsq_eq.symm
  have hphi0 : phiU u ≠ 0 := by
    intro h
    unfold phiU at h
    have hs1 : sqrtChi F (1 - u ^ 2) = -1 := eq_neg_of_add_eq_zero_right h
    rw [hs1, neg_one_sq] at hsq_eq
    have hu2 : u ^ 2 = 0 := by linear_combination hsq_eq
    exact hu_ne0 (sq_eq_zero_iff.mp hu2)
  have hdiv : u ^ 2 / phiU u = 1 - sqrtChi F (1 - u ^ 2) := by
    unfold phiU
    rw [div_eq_iff (by simpa [phiU] using hphi0)]
    linear_combination hsq_eq
  have hquad_id : (u + 1) * phiU u = -((u + 1 + sqrtChi F (1 - u ^ 2)) ^ 2) := by
    have hring : (u + 1) * phiU u + (u + 1 + sqrtChi F (1 - u ^ 2)) ^ 2 =
        (u ^ 2 + (sqrtChi F (1 - u ^ 2)) ^ 2 - 1) +
        (3 : F) * (u + sqrtChi F (1 - u ^ 2) + u * sqrtChi F (1 - u ^ 2) + 1) := by
      unfold phiU; ring
    rw [hsq_eq, h3] at hring
    linear_combination hring
  have hne0_sq : u + 1 + sqrtChi F (1 - u ^ 2) ≠ 0 := by
    intro h
    have hz : (u + 1) * phiU u = 0 := by rw [hquad_id, h, zero_pow (by decide : 2 ≠ 0), neg_zero]
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact hup1 h1
    · exact hphi0 h1
  have hchiprod : quadraticChar F ((u + 1) * phiU u) = -1 := by
    rw [hquad_id]
    have hneg : -((u + 1 + sqrtChi F (1 - u ^ 2)) ^ 2) = (u + 1 + sqrtChi F (1 - u ^ 2)) ^ 2 * (-1) := by ring
    rw [hneg, chi_sq_mul hne0_sq, hneg1]
  have hchiphi : quadraticChar F (phiU u) = -quadraticChar F (u + 1) := by
    have hm := hchiprod
    rw [map_mul] at hm
    rcases quadraticChar_dichotomy hup1 with h1 | h1 <;> rw [h1] at hm ⊢ <;> omega
  exact ⟨hu_ne0, hu_ne1, hu_nem1, hup1, hum1, h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩

lemma sum_chi_linear {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ z : F, quadraticChar F (a * z + b) = 0 := by
  have hF := ringChar_ne_two_of_odd_card hodd
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_bij (fun z _ => a * z + b) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h; exact mul_left_cancel₀ ha (add_right_cancel h)
  · intro y _; refine ⟨(y - b) / a, Finset.mem_univ _, by field_simp [ha]; ring⟩

lemma sum_pull_sq {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) (f : F → F) :
    ∑ z : F, quadraticChar F ((z - c) ^ 2 * f z) =
      (∑ z : F, quadraticChar F (f z)) - quadraticChar F (f c) := by
  have h1 : ∑ z : F, quadraticChar F ((z - c) ^ 2 * f z) =
      quadraticChar F ((c - c) ^ 2 * f c) +
      ∑ z ∈ Finset.univ.erase c, quadraticChar F ((z - c) ^ 2 * f z) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  have h2 : ∑ z : F, quadraticChar F (f z) =
      quadraticChar F (f c) + ∑ z ∈ Finset.univ.erase c, quadraticChar F (f z) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  have hterm : ∑ z ∈ Finset.univ.erase c, quadraticChar F ((z - c) ^ 2 * f z) =
      ∑ z ∈ Finset.univ.erase c, quadraticChar F (f z) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzc : z - c ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hz).1
    exact chi_sq_mul hzc (f z)
  have hc0 : quadraticChar F ((c - c) ^ 2 * f c) = 0 := by simp [quadraticChar_zero]
  linarith [h1, h2, hterm, hc0]

lemma sum_pull_sq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : F → F) :
    ∑ z : F, quadraticChar F (z ^ 2 * f z) =
      (∑ z : F, quadraticChar F (f z)) - quadraticChar F (f 0) := by
  have h := sum_pull_sq (0 : F) f
  simpa using h

theorem prove_claim_2 : claim_2 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- g1 * g2
    have hfun : ∀ z : F, g1 u z * g2 u z = z ^ 2 * (-(u + 1) * (z - 1 - u)) := fun z => by
      dsimp [g1, g2]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have hlin : ∑ z : F, quadraticChar F (-(u + 1) * (z - 1 - u)) = 0 := by
      have heq : ∀ z : F, -(u + 1) * (z - 1 - u) = -(u + 1) * z + (u + 1) ^ 2 := fun z => by ring
      simp_rw [heq]
      exact sum_chi_linear hodd_card (neg_ne_zero.mpr hup1) ((u + 1) ^ 2)
    have h0 : quadraticChar F (-(u + 1) * (0 - 1 - u)) = 1 := by
      have heq : -(u + 1) * ((0 : F) - 1 - u) = (u + 1) ^ 2 := by ring
      rw [heq, quadraticChar_sq_one' hup1]
    rw [hlin, h0]; norm_num
  · -- g1 * g3
    have hfun : ∀ z : F, g1 u z * g3 u z = z ^ 2 * (-(u + 1) * (z - 1 + u)) := fun z => by
      dsimp [g1, g3]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have hlin : ∑ z : F, quadraticChar F (-(u + 1) * (z - 1 + u)) = 0 := by
      have heq : ∀ z : F, -(u + 1) * (z - 1 + u) = -(u + 1) * z + (1 - u ^ 2) := fun z => by ring
      simp_rw [heq]
      exact sum_chi_linear hodd_card (neg_ne_zero.mpr hup1) (1 - u ^ 2)
    have h0 : quadraticChar F (-(u + 1) * (0 - 1 + u)) = 1 := by
      have heq : -(u + 1) * ((0 : F) - 1 + u) = 1 - u ^ 2 := by ring
      rw [heq, hchi1mu2]
    rw [hlin, h0]; norm_num
  · -- g1 * g5
    have hfun : ∀ z : F, g1 u z * g5 u z =
        ((u + 1) * phiU u) * z ^ 2 + ((u + 1) * phiU u * (u ^ 2 / phiU u)) * z + 0 := fun z => by
      dsimp [g1, g5]; ring
    simp_rw [hfun]
    have ha2 : (u + 1) * phiU u ≠ 0 := mul_ne_zero hup1 hphi0
    have hd : ((u + 1) * phiU u * (u ^ 2 / phiU u)) ^ 2 - 4 * 0 * ((u + 1) * phiU u) ≠ 0 := by
      rw [mul_zero, zero_mul, sub_zero]
      exact pow_ne_zero 2 (mul_ne_zero ha2 (by rw [div_ne_zero_iff]; exact ⟨pow_ne_zero 2 hu0, hphi0⟩))
    have hc1 := prove_claim_1 hodd_card ((u + 1) * phiU u) ((u + 1) * phiU u * (u ^ 2 / phiU u)) 0 ha2
    dsimp at hc1
    rw [hc1, if_pos hd, hchiprod]
    norm_num
  · -- g2 * g3
    have hfun : ∀ z : F, g2 u z * g3 u z = z ^ 2 * (1 * z ^ 2 + (-2 : F) * z + (1 - u ^ 2)) := fun z => by
      dsimp [g2, g3]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have hd : (-2 : F) ^ 2 - 4 * (1 - u ^ 2) * 1 ≠ 0 := by
      have heq : (-2 : F) ^ 2 - 4 * (1 - u ^ 2) * 1 = 4 * u ^ 2 := by ring
      rw [heq]
      have h4 : (4 : F) = 1 := by
        calc (4 : F) = 1 + 3 := by ring
          _ = 1 := by rw [h3, add_zero]
      rw [h4, one_mul]
      exact pow_ne_zero 2 hu0
    have hc1 := prove_claim_1 hodd_card 1 (-2) (1 - u ^ 2) one_ne_zero
    dsimp at hc1
    rw [hc1, if_pos hd, MulChar.map_one]
    have h0 : quadraticChar F (1 * (0 : F) ^ 2 + (-2 : F) * 0 + (1 - u ^ 2)) = 1 := by
      simpa using hchi1mu2
    rw [h0]; norm_num
  · -- g1 * g2 * g5
    have hfun : ∀ z : F, g1 u z * g2 u z * g5 u z =
        z ^ 2 * (((u + 1) * phiU u) * z ^ 2 +
          ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 - u)) * z +
          (-(u + 1) * phiU u * (1 + u) * (u ^ 2 / phiU u))) := fun z => by
      dsimp [g1, g2, g5]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have ha2 : (u + 1) * phiU u ≠ 0 := mul_ne_zero hup1 hphi0
    have hdisc : ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 - u)) ^ 2 -
        4 * (-(u + 1) * phiU u * (1 + u) * (u ^ 2 / phiU u)) * ((u + 1) * phiU u) =
        ((u + 1) * phiU u) ^ 2 * (u ^ 2 / phiU u + 1 + u) ^ 2 := by ring
    have hne : u ^ 2 / phiU u + 1 + u ≠ 0 := by
      rw [hdiv]
      intro h
      have hs : sqrtChi F (1 - u ^ 2) = 2 + u := by linear_combination -h
      have hsq2 : (2 + u) ^ 2 = 1 - u ^ 2 := by rw [← hs, hsq_eq]
      have hz : u * (u - 1) = 0 := by
        have hring : 2 * (u * (u - 1)) = ((2 + u) ^ 2 - (1 - u ^ 2)) - (3 : F) * (1 + 2 * u) := by ring
        rw [hsq2, h3] at hring
        have h2ne := two_ne_zero_of_odd_card hodd_card
        exact (mul_eq_zero.mp (by linear_combination hring)).resolve_left h2ne
      rcases mul_eq_zero.mp hz with h0 | h1
      · exact hu0 h0
      · exact hum1' h1
    have hd : ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 - u)) ^ 2 -
        4 * (-(u + 1) * phiU u * (1 + u) * (u ^ 2 / phiU u)) * ((u + 1) * phiU u) ≠ 0 := by
      rw [hdisc]
      exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hne)
    have hc1 := prove_claim_1 hodd_card ((u + 1) * phiU u)
      ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 - u))
      (-(u + 1) * phiU u * (1 + u) * (u ^ 2 / phiU u)) ha2
    dsimp at hc1
    rw [hc1, if_pos hd, hchiprod]
    have h0 : quadraticChar F (((u + 1) * phiU u) * (0 : F) ^ 2 +
        ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 - u)) * 0 +
        (-(u + 1) * phiU u * (1 + u) * (u ^ 2 / phiU u))) = -1 := by
      have heq : ((u + 1) * phiU u) * (0 : F) ^ 2 +
          ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 - u)) * 0 +
          (-(u + 1) * phiU u * (1 + u) * (u ^ 2 / phiU u)) =
          (u + 1) ^ 2 * (-(u ^ 2)) + 0 := by
        have hp : phiU u * (u ^ 2 / phiU u) = u ^ 2 := mul_div_cancel₀ _ hphi0
        linear_combination -(u + 1) ^ 2 * hp
      rw [heq, add_zero, chi_sq_mul hup1]
      have hnu : -(u ^ 2) = u ^ 2 * (-1) := by ring
      rw [hnu, chi_sq_mul hu0, hneg1]
    rw [h0]; norm_num
  · -- g1 * g3 * g5
    have hfun : ∀ z : F, g1 u z * g3 u z * g5 u z =
        z ^ 2 * (((u + 1) * phiU u) * z ^ 2 +
          ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 + u)) * z +
          (-(u + 1) * phiU u * (1 - u) * (u ^ 2 / phiU u))) := fun z => by
      dsimp [g1, g3, g5]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have ha2 : (u + 1) * phiU u ≠ 0 := mul_ne_zero hup1 hphi0
    have hdisc : ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 + u)) ^ 2 -
        4 * (-(u + 1) * phiU u * (1 - u) * (u ^ 2 / phiU u)) * ((u + 1) * phiU u) =
        ((u + 1) * phiU u) ^ 2 * (u ^ 2 / phiU u + 1 - u) ^ 2 := by ring
    have hne : u ^ 2 / phiU u + 1 - u ≠ 0 := by
      rw [hdiv]
      intro h
      have hs : sqrtChi F (1 - u ^ 2) = 2 - u := by linear_combination -h
      have hsq2 : (2 - u) ^ 2 = 1 - u ^ 2 := by rw [← hs, hsq_eq]
      have hz : u * (u + 1) = 0 := by
        have hring : 2 * (u * (u + 1)) = ((2 - u) ^ 2 - (1 - u ^ 2)) - (3 : F) * (1 - 2 * u) := by ring
        rw [hsq2, h3] at hring
        have h2ne := two_ne_zero_of_odd_card hodd_card
        exact (mul_eq_zero.mp (by linear_combination hring)).resolve_left h2ne
      rcases mul_eq_zero.mp hz with h0 | h1
      · exact hu0 h0
      · exact hup1 h1
    have hd : ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 + u)) ^ 2 -
        4 * (-(u + 1) * phiU u * (1 - u) * (u ^ 2 / phiU u)) * ((u + 1) * phiU u) ≠ 0 := by
      rw [hdisc]
      exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hne)
    have hc1 := prove_claim_1 hodd_card ((u + 1) * phiU u)
      ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 + u))
      (-(u + 1) * phiU u * (1 - u) * (u ^ 2 / phiU u)) ha2
    dsimp at hc1
    rw [hc1, if_pos hd, hchiprod]
    have h0 : quadraticChar F (((u + 1) * phiU u) * (0 : F) ^ 2 +
        ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 + u)) * 0 +
        (-(u + 1) * phiU u * (1 - u) * (u ^ 2 / phiU u))) = -1 := by
      have heq : ((u + 1) * phiU u) * (0 : F) ^ 2 +
          ((u + 1) * phiU u * (u ^ 2 / phiU u - 1 + u)) * 0 +
          (-(u + 1) * phiU u * (1 - u) * (u ^ 2 / phiU u)) =
          -(1 - u ^ 2) * u ^ 2 := by
        have hp : phiU u * (u ^ 2 / phiU u) = u ^ 2 := mul_div_cancel₀ _ hphi0
        linear_combination -(1 - u ^ 2) * hp
      rw [heq]
      have hneg : -(1 - u ^ 2) * u ^ 2 = u ^ 2 * (-1 * (1 - u ^ 2)) := by ring
      rw [hneg, chi_sq_mul hu0, map_mul, hneg1, hchi1mu2]
      ring
    rw [h0]; norm_num

lemma sum_pull_two_sq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) (f : F → F) :
    ∑ z : F, quadraticChar F (z ^ 2 * ((z - c) ^ 2 * f z)) =
      (∑ z : F, quadraticChar F (f z)) - quadraticChar F (f 0) - quadraticChar F (f c) := by
  have h1 := sum_pull_sq_zero (fun z => (z - c) ^ 2 * f z)
  have h2 := sum_pull_sq c f
  rw [h2] at h1
  have hchi : quadraticChar F ((0 - c) ^ 2 * f 0) = quadraticChar F (f 0) := by
    simp only [zero_sub]
    exact chi_sq_mul (neg_ne_zero.mpr hc) (f 0)
  rw [hchi] at h1
  linarith

lemma sum_chi_odd_poly {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hneg1 : quadraticChar F (-1) = -1) (c d : F) :
    ∑ t : F, quadraticChar F (t * (c * t ^ 2 + d)) = 0 := by
  have hneg : ∑ t : F, quadraticChar F (t * (c * t ^ 2 + d)) =
      - ∑ t : F, quadraticChar F (t * (c * t ^ 2 + d)) := by
    have hbij : ∑ t : F, quadraticChar F (t * (c * t ^ 2 + d)) =
        ∑ t : F, quadraticChar F ((-t) * (c * (-t) ^ 2 + d)) := by
      refine Finset.sum_bij (fun t _ => -t) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => neg_inj.mp h) (fun y _ => ⟨-y, Finset.mem_univ _, neg_neg y⟩)
        (fun _ _ => by simp only [neg_neg])
    conv_lhs => rw [hbij]
    have hterm : ∀ t : F, quadraticChar F ((-t) * (c * (-t) ^ 2 + d)) =
        - quadraticChar F (t * (c * t ^ 2 + d)) := by
      intro t
      have heq : (-t) * (c * (-t) ^ 2 + d) = (-1) * (t * (c * t ^ 2 + d)) := by ring
      rw [heq, map_mul, hneg1]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib]
  linarith

lemma g4_factor {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h3 : (3 : F) = 0) {s u : F} (hs : s ^ 2 = 1 - u ^ 2) (z : F) :
    g4 u z = (z + 1 + s) * (z + 1 - s) := by
  dsimp [g4]
  linear_combination -z * h3 + hs

lemma two_eq_neg_one_char3 {F : Type} [Field F] (h3 : (3 : F) = 0) : (2 : F) = -1 := by
  linear_combination h3

lemma neg_u_props {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F} (hu : inU0MinusF3 u) :
    inU0MinusF3 (-u) ∧
    (∀ z : F, g3 u z = g2 (-u) z) ∧
    (∀ z : F, g2 u z = g3 (-u) z) ∧
    (∀ z : F, g4 u z = g4 (-u) z) ∧
    (∀ z : F, g5 u z = g5 (-u) z) ∧
    (∀ z : F, quadraticChar F (g1 u z) = quadraticChar F (g1 (-u) z)) := by
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  have hchi_eq : quadraticChar F (-(u + 1)) = quadraticChar F (-(-u + 1)) := by
    have h1 : quadraticChar F (-(u + 1)) = -quadraticChar F (u + 1) := by
      rw [show -(u + 1) = (-1) * (u + 1) by ring, map_mul, hneg1]; ring
    have h2 : quadraticChar F (-(-u + 1)) = quadraticChar F (u - 1) := by
      congr 1; ring
    rw [h1, h2]
    rcases quadraticChar_dichotomy hup1 with ha | ha <;>
    rcases quadraticChar_dichotomy hum1' with hb | hb <;>
    rw [ha, hb] at hprod <;> omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have ha : quadraticChar F (-u + 1) = -quadraticChar F (u - 1) := by
      rw [show -u + 1 = (-1) * (u - 1) by ring, map_mul, hneg1]; ring
    have hb : quadraticChar F (-u - 1) = -quadraticChar F (u + 1) := by
      rw [show -u - 1 = (-1) * (u + 1) by ring, map_mul, hneg1]; ring
    change quadraticChar F (-u + 1) ≠ quadraticChar F (-u - 1)
    rw [ha, hb]
    intro h
    exact hu.1 (by linarith)
  · intro h
    rcases h with h0 | h1 | h2
    · exact hu0 (neg_eq_zero.mp h0)
    · exact hum1 (by linear_combination -h1)
    · exact hu1 (by linear_combination -h2)
  · intro z; dsimp [g3, g2]; ring
  · intro z; dsimp [g2, g3]; ring
  · intro z; dsimp [g4]; ring
  · intro z; dsimp [g5, phiU]; rw [neg_sq]
  · intro z
    dsimp [g1]
    rw [map_mul, map_mul, hchi_eq]

theorem prove_claim_3 : claim_3 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  have hg4 := g4_factor h3 hsq_eq
  have hfun : ∀ z : F, g4 u z * g5 u z = (z - (s - 1)) ^ 2 * (-(phiU u) * (z + 1 + s)) := by
    intro z
    rw [hg4 z]
    dsimp [g5]
    rw [hdiv]
    ring
  simp_rw [hfun, sum_pull_sq]
  have hlin : ∑ z : F, quadraticChar F (-(phiU u) * (z + 1 + s)) = 0 := by
    have heq : ∀ z : F, -(phiU u) * (z + 1 + s) = -(phiU u) * z + (-(phiU u) * (1 + s)) := fun z => by ring
    simp_rw [heq]
    exact sum_chi_linear hodd_card (neg_ne_zero.mpr hphi0) _
  have hc : quadraticChar F (-(phiU u) * ((s - 1) + 1 + s)) = quadraticChar F (phiU u) := by
    have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
    have heq : -(phiU u) * ((s - 1) + 1 + s) = phiU u * s := by
      calc -(phiU u) * ((s - 1) + 1 + s) = -(phiU u) * (2 * s) := by ring
        _ = phiU u * s := by rw [h2]; ring
    rw [heq, map_mul, hsq_chi, mul_one]
  rw [hlin, hc, zero_sub]

theorem prove_claim_4 : claim_4 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  have hg4 := g4_factor h3 hsq_eq
  have hfun : ∀ z : F, g1 u z * g4 u z * g5 u z =
      (z - (s - 1)) ^ 2 * (((u + 1) * phiU u) * z ^ 2 + ((u + 1) * phiU u * (1 + s)) * z + 0) := by
    intro z
    rw [hg4 z]
    dsimp [g1, g5]
    rw [hdiv]
    ring
  simp_rw [hfun, sum_pull_sq]
  have ha2 : (u + 1) * phiU u ≠ 0 := mul_ne_zero hup1 hphi0
  have h1ps : (1 + s) ≠ 0 := hphi0
  have hd : ((u + 1) * phiU u * (1 + s)) ^ 2 - 4 * 0 * ((u + 1) * phiU u) ≠ 0 := by
    rw [mul_zero, zero_mul, sub_zero]
    exact pow_ne_zero 2 (mul_ne_zero ha2 h1ps)
  have hc1 := prove_claim_1 hodd_card ((u + 1) * phiU u) ((u + 1) * phiU u * (1 + s)) 0 ha2
  dsimp at hc1
  rw [hc1, if_pos hd, hchiprod]
  have hc : quadraticChar F (((u + 1) * phiU u) * (s - 1) ^ 2 + ((u + 1) * phiU u * (1 + s)) * (s - 1) + 0) =
      -quadraticChar F (phiU u) := by
    have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
    have heq : ((u + 1) * phiU u) * (s - 1) ^ 2 + ((u + 1) * phiU u * (1 + s)) * (s - 1) + 0 =
        ((u + 1) * phiU u) * s * (1 - s) := by
      calc ((u + 1) * phiU u) * (s - 1) ^ 2 + ((u + 1) * phiU u * (1 + s)) * (s - 1) + 0
          = ((u + 1) * phiU u) * (s - 1) * (2 * s) := by ring
        _ = ((u + 1) * phiU u) * s * (1 - s) := by rw [h2]; ring
    rw [heq, ← hdiv, map_mul, map_mul, hchiprod, hsq_chi, chi_div, quadraticChar_sq_one' hu0]
    ring
  rw [hc]; ring

lemma claim_5_part1 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F} (hu : inU0MinusF3 u) :
    ∑ z : F, quadraticChar F (g1 u z * g3 u z * g4 u z * g5 u z) =
      2 - quadraticChar F (sqrtChi F (1 - u ^ 2) + 1 + u) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  have hg4 := g4_factor h3 hsq_eq
  have hcne : s - 1 ≠ 0 := by
    intro h
    have hs1 : s = 1 := sub_eq_zero.mp h
    have h1 := hsq_eq
    rw [hs1, one_pow] at h1
    exact hu0 (sq_eq_zero_iff.mp (by linear_combination h1))
  have ha2 : (u + 1) * phiU u ≠ 0 := mul_ne_zero hup1 hphi0
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hfun : ∀ z : F, g1 u z * g3 u z * g4 u z * g5 u z =
      z ^ 2 * ((z - (s - 1)) ^ 2 *
        (((u + 1) * phiU u) * z ^ 2 +
         ((u + 1) * phiU u * (s + u)) * z +
         ((u + 1) * phiU u * (u - 1) * (1 + s)))) := by
    intro z
    rw [hg4 z]
    dsimp [g1, g3, g5]
    rw [hdiv]
    ring
  simp_rw [hfun, sum_pull_two_sq hcne]
  have hdisc : ((u + 1) * phiU u * (s + u)) ^ 2 -
      4 * ((u + 1) * phiU u * (u - 1) * (1 + s)) * ((u + 1) * phiU u) =
      ((u + 1) * phiU u) ^ 2 * (s - u + 2) ^ 2 := by ring
  have hne : s - u + 2 ≠ 0 := by
    intro h
    have hsval : s = u + 1 := by linear_combination h - h2
    have hsq2 : (u + 1) ^ 2 = 1 - u ^ 2 := by rw [← hsval, hsq_eq]
    have hz : u * (u + 1) = 0 := by
      have hring : 2 * (u * (u + 1)) = ((u + 1) ^ 2 - (1 - u ^ 2)) := by ring
      rw [hsq2, sub_self] at hring
      exact (mul_eq_zero.mp hring).resolve_left (two_ne_zero_of_odd_card hodd_card)
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact hu0 h0
    · exact hup1 h1
  have hd : ((u + 1) * phiU u * (s + u)) ^ 2 -
      4 * ((u + 1) * phiU u * (u - 1) * (1 + s)) * ((u + 1) * phiU u) ≠ 0 := by
    rw [hdisc]
    exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hne)
  have hc1 := prove_claim_1 hodd_card ((u + 1) * phiU u)
    ((u + 1) * phiU u * (s + u)) ((u + 1) * phiU u * (u - 1) * (1 + s)) ha2
  dsimp at hc1
  rw [hc1, if_pos hd, hchiprod]
  have h0 : quadraticChar F (((u + 1) * phiU u) * (0 : F) ^ 2 +
      ((u + 1) * phiU u * (s + u)) * 0 +
      ((u + 1) * phiU u * (u - 1) * (1 + s))) = -1 := by
    have heq : ((u + 1) * phiU u) * (0 : F) ^ 2 +
        ((u + 1) * phiU u * (s + u)) * 0 +
        ((u + 1) * phiU u * (u - 1) * (1 + s)) =
        phiU u ^ 2 * (-(1 - u ^ 2)) := by
      have hphi_def : (1 + s) = phiU u := rfl
      rw [hphi_def]
      ring
    rw [heq, chi_sq_mul hphi0, show -(1 - u ^ 2) = (-1) * (1 - u ^ 2) by ring, map_mul, hneg1, hchi1mu2]
    ring
  have hc : quadraticChar F (((u + 1) * phiU u) * (s - 1) ^ 2 +
      ((u + 1) * phiU u * (s + u)) * (s - 1) +
      ((u + 1) * phiU u * (u - 1) * (1 + s))) = quadraticChar F (s + 1 + u) := by
    have heq : ((u + 1) * phiU u) * (s - 1) ^ 2 +
        ((u + 1) * phiU u * (s + u)) * (s - 1) +
        ((u + 1) * phiU u * (u - 1) * (1 + s)) =
        ((u + 1) * phiU u) * (-s) * (s + 1 + u) := by
      calc ((u + 1) * phiU u) * (s - 1) ^ 2 +
          ((u + 1) * phiU u * (s + u)) * (s - 1) +
          ((u + 1) * phiU u * (u - 1) * (1 + s))
          = ((u + 1) * phiU u) * (2 * s) * (s - 2 + u) := by ring
        _ = ((u + 1) * phiU u) * (-s) * (s + 1 + u) := by rw [h2]; ring
    rw [heq, map_mul, map_mul, hchiprod, show -s = (-1) * s by ring, map_mul, hneg1, hsq_chi]
    ring
  rw [h0, hc]
  ring

theorem prove_claim_5 : claim_5 := by
  intro n hodd F _ _ _ hcard u hu
  refine ⟨claim_5_part1 hodd hcard hu, ?_⟩
  rcases neg_u_props hodd hcard hu with ⟨hnu, hg3, hg2, hg4, hg5, hg1⟩
  have h1 := claim_5_part1 hodd hcard hnu
  have hsum : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g4 u z * g5 u z) =
      ∑ z : F, quadraticChar F (g1 (-u) z * g3 (-u) z * g4 (-u) z * g5 (-u) z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [map_mul, hg1 z, hg2 z, hg4 z, hg5 z]
  rw [hsum, h1]
  congr 2
  rw [neg_sq]
  ring

lemma sum_chi_mul_via_ratio {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F))
    (P Q : F → F) (hdisj : ∀ z : F, Q z = 0 → P z ≠ 0)
    (A B C : F → F) (t₀ : F) (ht₀ : ∀ t : F, t ≠ t₀ → A t ≠ 0)
    (hquad : ∀ t z : F, P z = t * Q z ↔ A t * z ^ 2 + B t * z + C t = 0)
    (c₀ : ℤ) (hc₀ : (↑(Finset.univ.filter (fun z : F => P z = t₀ * Q z)).card : ℤ) = c₀) :
    ∑ z : F, quadraticChar F (P z * Q z) =
      c₀ * quadraticChar F t₀ +
      ∑ t ∈ Finset.univ.erase t₀, (1 + quadraticChar F (B t ^ 2 - 4 * A t * C t)) * quadraticChar F t := by
  have hQ : ∑ z : F, quadraticChar F (P z * Q z) =
      ∑ z ∈ Finset.univ.filter (fun z : F => Q z ≠ 0), quadraticChar F (P z / Q z) := by
    have hsplit : ∑ z : F, quadraticChar F (P z * Q z) =
        ∑ z ∈ Finset.univ.filter (fun z : F => Q z ≠ 0), quadraticChar F (P z * Q z) +
        ∑ z ∈ Finset.univ.filter (fun z : F => ¬ Q z ≠ 0), quadraticChar F (P z * Q z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : F => Q z ≠ 0)]
    have hz0 : ∑ z ∈ Finset.univ.filter (fun z : F => ¬ Q z ≠ 0), quadraticChar F (P z * Q z) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hqz : Q z = 0 := not_not.mp (Finset.mem_filter.mp hz).2
      rw [hqz, mul_zero, quadraticChar_zero]
    rw [hsplit, hz0, add_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [chi_div, map_mul]
  rw [hQ]
  have hfib : ∑ z ∈ Finset.univ.filter (fun z : F => Q z ≠ 0), quadraticChar F (P z / Q z) =
      ∑ t : F, (↑(Finset.univ.filter (fun z : F => P z = t * Q z)).card : ℤ) * quadraticChar F t := by
    rw [← Finset.sum_fiberwise' (Finset.univ.filter (fun z : F => Q z ≠ 0))
          (fun z : F => P z / Q z) (fun t => quadraticChar F t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ.filter (fun z : F => Q z ≠ 0)).filter (fun z : F => P z / Q z = t) =
        Finset.univ.filter (fun z : F => P z = t * Q z) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hqz, hdiv⟩
        exact (div_eq_iff hqz).mp hdiv
      · intro hpq
        have hqz : Q z ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hpq
          exact hdisj z hq0 hpq
        exact ⟨hqz, (div_eq_iff hqz).mpr hpq⟩
    rw [hflt]
  rw [hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀), hc₀]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
  have hflt : Finset.univ.filter (fun z : F => P z = t * Q z) =
      Finset.univ.filter (fun z : F => A t * z ^ 2 + B t * z + C t = 0) := by
    ext z; simp [hquad t z]
  rw [hflt, card_quad_roots hodd (ht₀ t hne) (B t) (C t)]

lemma sum_chi_mul_via_ratio_all {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F))
    (P Q : F → F) (hdisj : ∀ z : F, Q z = 0 → P z ≠ 0)
    (A B C : F → F) (ht : ∀ t : F, A t ≠ 0)
    (hquad : ∀ t z : F, P z = t * Q z ↔ A t * z ^ 2 + B t * z + C t = 0) :
    ∑ z : F, quadraticChar F (P z * Q z) =
      ∑ t : F, (1 + quadraticChar F (B t ^ 2 - 4 * A t * C t)) * quadraticChar F t := by
  have hQ : ∑ z : F, quadraticChar F (P z * Q z) =
      ∑ z ∈ Finset.univ.filter (fun z : F => Q z ≠ 0), quadraticChar F (P z / Q z) := by
    have hsplit : ∑ z : F, quadraticChar F (P z * Q z) =
        ∑ z ∈ Finset.univ.filter (fun z : F => Q z ≠ 0), quadraticChar F (P z * Q z) +
        ∑ z ∈ Finset.univ.filter (fun z : F => ¬ Q z ≠ 0), quadraticChar F (P z * Q z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : F => Q z ≠ 0)]
    have hz0 : ∑ z ∈ Finset.univ.filter (fun z : F => ¬ Q z ≠ 0), quadraticChar F (P z * Q z) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hqz : Q z = 0 := not_not.mp (Finset.mem_filter.mp hz).2
      rw [hqz, mul_zero, quadraticChar_zero]
    rw [hsplit, hz0, add_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [chi_div, map_mul]
  rw [hQ, ← Finset.sum_fiberwise' (Finset.univ.filter (fun z : F => Q z ≠ 0))
        (fun z : F => P z / Q z) (fun t => quadraticChar F t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hflt : (Finset.univ.filter (fun z : F => Q z ≠ 0)).filter (fun z : F => P z / Q z = t) =
      Finset.univ.filter (fun z : F => A t * z ^ 2 + B t * z + C t = 0) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hquad t z]
    constructor
    · rintro ⟨hqz, hdiv⟩; exact (div_eq_iff hqz).mp hdiv
    · intro hpq
      have hqz : Q z ≠ 0 := fun hq0 => hdisj z hq0 (by simpa [hq0] using hpq)
      exact ⟨hqz, (div_eq_iff hqz).mpr hpq⟩
  rw [hflt, card_quad_roots hodd (ht t) (B t) (C t)]

theorem prove_claim_6 : claim_6 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h4 : (4 : F) = 1 := by linear_combination h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  have hF := ringChar_ne_two_of_odd_card hodd_card
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set P : F → F := fun z => z ^ 2 - z + u ^ 2
  set Q : F → F := fun z => z ^ 2 + z + 1 - u ^ 2
  have hfun : ∀ z : F, g2 u z * g3 u z * g4 u z = z ^ 2 * (P z * Q z) := by
    intro z
    dsimp [g2, g3, g4, P, Q]
    linear_combination -z ^ 3 * (z ^ 2 - z + u ^ 2) * h3
  simp_rw [hfun, sum_pull_sq_zero]
  have h0 : quadraticChar F (P 0 * Q 0) = 1 := by
    have heq : P 0 * Q 0 = u ^ 2 * (1 - u ^ 2) := by dsimp [P, Q]; ring
    rw [heq, chi_sq_mul hu0, hchi1mu2]
  have hdisj : ∀ z : F, Q z = 0 → P z ≠ 0 := by
    intro z hqz hpz
    have hqfac : Q z = (z - 1 - u) * (z - 1 + u) := by
      dsimp [Q]
      linear_combination z * h3
    rw [hqfac] at hqz
    rcases mul_eq_zero.mp hqz with h1 | h1
    · have hz : z = 1 + u := by linear_combination h1
      rw [hz] at hpz
      dsimp [P] at hpz
      have hhz : u * (u - 1) = 0 := by
        have hring : 2 * (u * (u - 1)) = 0 := by
          calc 2 * (u * (u - 1)) = ((1 + u) ^ 2 - (1 + u) + u ^ 2) - u * 3 := by ring
            _ = 0 := by rw [hpz, h3]; ring
        exact (mul_eq_zero.mp hring).resolve_left (two_ne_zero_of_odd_card hodd_card)
      rcases mul_eq_zero.mp hhz with h0' | h1'
      · exact hu0 h0'
      · exact hum1' h1'
    · have hz : z = 1 - u := by linear_combination h1
      rw [hz] at hpz
      dsimp [P] at hpz
      have hhz : u * (u + 1) = 0 := by
        have hring : 2 * (u * (u + 1)) = 0 := by
          calc 2 * (u * (u + 1)) = ((1 - u) ^ 2 - (1 - u) + u ^ 2) + u * 3 := by ring
            _ = 0 := by rw [hpz, h3]; ring
        exact (mul_eq_zero.mp hring).resolve_left (two_ne_zero_of_odd_card hodd_card)
      rcases mul_eq_zero.mp hhz with h0' | h1'
      · exact hu0 h0'
      · exact hup1 h1'
  have hc0 : (↑(Finset.univ.filter (fun z : F => P z = (1 : F) * Q z)).card : ℤ) = 1 := by
    have hflt : Finset.univ.filter (fun z : F => P z = (1 : F) * Q z) = {1 + u ^ 2} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, one_mul]
      dsimp [P, Q]
      constructor
      · intro h
        have hring : 2 * (z - (1 + u ^ 2)) = 0 := by
          calc 2 * (z - (1 + u ^ 2)) = (z ^ 2 + z + 1 - u ^ 2 - (z ^ 2 - z + u ^ 2)) - 3 := by ring
            _ = 0 := by rw [h, sub_self, h3, sub_zero]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hring).resolve_left (two_ne_zero_of_odd_card hodd_card))
      · intro h
        rw [h]
        linear_combination -h3
    rw [hflt, Finset.card_singleton]; rfl
  have hquad : ∀ t z : F, P z = t * Q z ↔ (t - 1) * z ^ 2 + (t + 1) * z + (t * (1 - u ^ 2) - u ^ 2) = 0 := by
    intro t z
    dsimp [P, Q]
    have hring : (t - 1) * z ^ 2 + (t + 1) * z + (t * (1 - u ^ 2) - u ^ 2) =
        t * (z ^ 2 + z + 1 - u ^ 2) - (z ^ 2 - z + u ^ 2) := by ring
    rw [hring, sub_eq_zero, eq_comm]
  have hsum := sum_chi_mul_via_ratio hodd_card P Q hdisj
    (fun t => t - 1) (fun t => t + 1) (fun t => t * (1 - u ^ 2) - u ^ 2) 1
    (fun t ht => sub_ne_zero.mpr ht) hquad 1 hc0
  rw [hsum, MulChar.map_one, one_mul]
  have hdisc_simp : ∀ t : F, (t + 1) ^ 2 - 4 * (t - 1) * (t * (1 - u ^ 2) - u ^ 2) =
      u ^ 2 * t ^ 2 + (1 - u ^ 2) := by
    intro t
    rw [h4]
    linear_combination t * h3
  have hterm : ∀ t ∈ Finset.univ.erase (1 : F),
      (1 + quadraticChar F ((t + 1) ^ 2 - 4 * (t - 1) * (t * (1 - u ^ 2) - u ^ 2))) * quadraticChar F t =
      quadraticChar F t + quadraticChar F (t * (u ^ 2 * t ^ 2 + (1 - u ^ 2))) := by
    intro t _
    rw [hdisc_simp t, add_mul, one_mul, map_mul, mul_comm (quadraticChar F t)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum_t : ∑ t ∈ Finset.univ.erase (1 : F), quadraticChar F t = -1 := by
    have h := Finset.add_sum_erase Finset.univ (fun t : F => quadraticChar F t) (Finset.mem_univ (1 : F))
    rw [quadraticChar_sum_zero hF, MulChar.map_one] at h
    linarith
  have hsum_odd : ∑ t ∈ Finset.univ.erase (1 : F), quadraticChar F (t * (u ^ 2 * t ^ 2 + (1 - u ^ 2))) = -1 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun t : F => quadraticChar F (t * (u ^ 2 * t ^ 2 + (1 - u ^ 2)))) (Finset.mem_univ (1 : F))
    rw [sum_chi_odd_poly hneg1 (u ^ 2) (1 - u ^ 2)] at h
    have h1v : (1 : F) * (u ^ 2 * (1 : F) ^ 2 + (1 - u ^ 2)) = 1 := by ring
    rw [h1v, MulChar.map_one] at h
    linarith
  rw [hsum_t, hsum_odd, h0]
  ring

theorem prove_claim_7 : claim_7 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h4 : (4 : F) = 1 := by linear_combination h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  have hF := ringChar_ne_two_of_odd_card hodd_card
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  have h1 : ∑ z : F, quadraticChar F (g1 u z * g4 u z) =
      -quadraticChar F (u + 1) * ∑ z : F, quadraticChar F (z * (z ^ 2 - z + u ^ 2)) := by
    have hfun : ∀ z : F, quadraticChar F (g1 u z * g4 u z) =
        -quadraticChar F (u + 1) * quadraticChar F (z * (z ^ 2 - z + u ^ 2)) := by
      intro z
      dsimp [g1, g4]
      have heq : -(u + 1) * z * (z ^ 2 - z + u ^ 2) = (-1) * (u + 1) * (z * (z ^ 2 - z + u ^ 2)) := by ring
      rw [heq, map_mul, map_mul, hneg1]
      ring
    simp_rw [hfun, Finset.mul_sum]
  have h2 : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z) =
      quadraticChar F (u + 1) * ∑ z : F, quadraticChar F (z * (z ^ 2 - z + (1 - u ^ 2))) := by
    have hfun : ∀ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z) =
        quadraticChar F (u + 1) * quadraticChar F (-z * ((-z) ^ 2 - (-z) + (1 - u ^ 2))) := by
      intro z
      dsimp [g1, g2, g3]
      have heq : -(u + 1) * z * (z * (z - 1 - u)) * (z * (z - 1 + u)) =
          z ^ 2 * ((u + 1) * (-z * ((-z) ^ 2 - (-z) + (1 - u ^ 2)))) := by
        linear_combination z ^ 4 * (u + 1) * h3
      by_cases hz : z = 0
      · simp [hz, quadraticChar_zero]
      · rw [heq, chi_sq_mul hz, map_mul]
    simp_rw [hfun, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun z _ => -z) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => neg_inj.mp h) (fun y _ => ⟨-y, Finset.mem_univ _, neg_neg y⟩)
      (fun _ _ => by simp only [neg_neg])
  set P : F → F := fun z => z ^ 2 - z + (1 - u ^ 2)
  set Q : F → F := fun z => z
  have hdisj : ∀ z : F, Q z = 0 → P z ≠ 0 := by
    intro z hqz hpz
    dsimp [Q, P] at hqz hpz
    rw [hqz] at hpz
    exact h1mu2 (by linear_combination hpz)
  have hquad : ∀ t z : F, P z = t * Q z ↔ 1 * z ^ 2 + (-(t + 1)) * z + (1 - u ^ 2) = 0 := by
    intro t z; dsimp [P, Q]; constructor <;> intro h <;> linear_combination h
  have hsum := sum_chi_mul_via_ratio_all hodd_card P Q hdisj
    (fun _ => 1) (fun t => -(t + 1)) (fun _ => 1 - u ^ 2) (fun _ => one_ne_zero) hquad
  have hdisc : ∀ t : F, (-(t + 1)) ^ 2 - 4 * 1 * (1 - u ^ 2) = t ^ 2 - t + u ^ 2 := by
    intro t
    rw [h4]
    linear_combination t * h3
  have hPsum : ∑ z : F, quadraticChar F (z * (z ^ 2 - z + (1 - u ^ 2))) =
      ∑ t : F, quadraticChar F (t * (t ^ 2 - t + u ^ 2)) := by
    have heq1 : ∑ z : F, quadraticChar F (z * (z ^ 2 - z + (1 - u ^ 2))) =
        ∑ z : F, quadraticChar F (P z * Q z) := by
      refine Finset.sum_congr rfl fun z _ => by dsimp [P, Q]; rw [mul_comm]
    rw [heq1, hsum]
    have hterm : ∀ t : F,
        (1 + quadraticChar F ((-(t + 1)) ^ 2 - 4 * 1 * (1 - u ^ 2))) * quadraticChar F t =
        quadraticChar F t + quadraticChar F (t * (t ^ 2 - t + u ^ 2)) := by
      intro t
      rw [hdisc t, add_mul, one_mul, map_mul, mul_comm (quadraticChar F t)]
    simp_rw [hterm, Finset.sum_add_distrib, quadraticChar_sum_zero hF, zero_add]
  rw [h1, h2, hPsum]
  ring

lemma sum_bijective_eq {F : Type} [Fintype F]
    (e : F → F) (he : Function.Bijective e) (f : F → ℤ) :
    ∑ x : F, f x = ∑ y : F, f (e y) :=
  (Fintype.sum_bijective e he (fun y => f (e y)) f (fun _ => rfl)).symm

lemma sum_cube_char3 {F : Type} [Field F] [Fintype F]
    (h3 : (3 : F) = 0) (f : F → ℤ) :
    ∑ x : F, f (x ^ 3) = ∑ x : F, f x := by
  refine Fintype.sum_bijective (fun x : F => x ^ 3) ?_ (fun y => f (y ^ 3)) f (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro x y hxy
  have hsub : (x - y) ^ 3 = 0 := by
    dsimp only at hxy
    calc (x - y) ^ 3 = x ^ 3 - y ^ 3 - (3 : F) * x * y * (x - y) := by ring
      _ = 0 := by rw [hxy, sub_self, h3]; ring
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

lemma sum_inv_erase_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → ℤ) :
    ∑ z ∈ Finset.univ.erase (0 : F), f z = ∑ t ∈ Finset.univ.erase (0 : F), f t⁻¹ := by
  refine Finset.sum_bij (fun t _ => t⁻¹) ?_ ?_ ?_ (fun _ _ => by simp only [inv_inv])
  · intro t ht
    exact Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩
  · intro t₁ _ t₂ _ h
    exact inv_injective h
  · intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    exact ⟨z⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero hz0, Finset.mem_univ _⟩, inv_inv z⟩

lemma claim_8_part1 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F} (hu : inU0MinusF3 u) :
    ∑ z : F, quadraticChar F (g2 u z * g4 u z) +
      ∑ z : F, quadraticChar F (g1 u z * g2 u z * g4 u z) = -2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h4 : (4 : F) = 1 := by linear_combination h3
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  have hF := ringChar_ne_two_of_odd_card hodd_card
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  -- Part A: g1 * g2 * g4
  have hA : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g4 u z) =
      -1 - quadraticChar F (u + 1) * ∑ z : F, quadraticChar F (z * (z ^ 2 - (u - 1) * z - (u ^ 2 - u))) := by
    have hfun : ∀ z : F, g1 u z * g2 u z * g4 u z =
        z ^ 2 * (-(u + 1) * ((z - 1 - u) * (z ^ 2 - z + u ^ 2))) := fun z => by
      dsimp [g1, g2, g4]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have h0 : quadraticChar F (-(u + 1) * ((0 - 1 - u) * ((0 : F) ^ 2 - 0 + u ^ 2))) = 1 := by
      have heq : -(u + 1) * ((0 : F) - 1 - u) * ((0 : F) ^ 2 - 0 + u ^ 2) = ((u + 1) * u) ^ 2 := by ring
      have heq' : -(u + 1) * ((0 - 1 - u) * ((0 : F) ^ 2 - 0 + u ^ 2)) = ((u + 1) * u) ^ 2 := by
        linear_combination heq
      rw [heq', quadraticChar_sq_one' (mul_ne_zero hup1 hu0)]
    have hshift : ∑ z : F, quadraticChar F (-(u + 1) * ((z - 1 - u) * (z ^ 2 - z + u ^ 2))) =
        -quadraticChar F (u + 1) * ∑ w : F, quadraticChar F (w * (w ^ 2 - (u - 1) * w - (u ^ 2 - u))) := by
      have hbij := sum_bijective_eq (fun w : F => w + 1 + u)
        ⟨fun x y h => by linear_combination h, fun y => ⟨y - 1 - u, by ring⟩⟩
        (fun z => quadraticChar F (-(u + 1) * ((z - 1 - u) * (z ^ 2 - z + u ^ 2))))
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have heq : -(u + 1) * (((w + 1 + u) - 1 - u) * ((w + 1 + u) ^ 2 - (w + 1 + u) + u ^ 2)) =
          (-1) * (u + 1) * (w * (w ^ 2 - (u - 1) * w - (u ^ 2 - u))) := by
        linear_combination -(u + 1) * w * (w * u + u ^ 2) * h3
      rw [heq, map_mul, map_mul, hneg1]
      ring
    rw [h0, hshift]
    ring
  -- Part B: g2 * g4
  set P : F → F := fun z => z ^ 2 - z + u ^ 2
  set Q : F → F := fun z => z * (z - 1 - u)
  have hdisj : ∀ z : F, Q z = 0 → P z ≠ 0 := by
    intro z hqz hpz
    dsimp [Q, P] at hqz hpz
    rcases mul_eq_zero.mp hqz with hz0 | hzu
    · rw [hz0] at hpz
      exact hu0 (sq_eq_zero_iff.mp (by linear_combination hpz))
    · have hz : z = 1 + u := by linear_combination hzu
      rw [hz] at hpz
      have hhz : u * (u - 1) = 0 := by
        have hring : 2 * (u * (u - 1)) = 0 := by
          calc 2 * (u * (u - 1)) = ((1 + u) ^ 2 - (1 + u) + u ^ 2) - u * 3 := by ring
            _ = 0 := by rw [hpz, h3]; ring
        exact (mul_eq_zero.mp hring).resolve_left (two_ne_zero_of_odd_card hodd_card)
      rcases mul_eq_zero.mp hhz with h0' | h1'
      · exact hu0 h0'
      · exact hum1' h1'
  have hc0 : (↑(Finset.univ.filter (fun z : F => P z = (1 : F) * Q z)).card : ℤ) = 1 := by
    have hflt : Finset.univ.filter (fun z : F => P z = (1 : F) * Q z) = {-u} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, one_mul]
      dsimp [P, Q]
      constructor
      · intro h
        have hz : u * (z + u) = 0 := by linear_combination h
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hu0)
      · intro h; rw [h]; ring
    rw [hflt, Finset.card_singleton]; rfl
  have hquad : ∀ t z : F, P z = t * Q z ↔ (t - 1) * z ^ 2 + (1 - (u + 1) * t) * z + (-u ^ 2) = 0 := by
    intro t z; dsimp [P, Q]
    constructor <;> intro h <;> linear_combination -h
  have hsum1 := sum_chi_mul_via_ratio hodd_card P Q hdisj
    (fun t => t - 1) (fun t => 1 - (u + 1) * t) (fun _ => -u ^ 2) 1
    (fun t ht => sub_ne_zero.mpr ht) hquad 1 hc0
  have hPeq : ∑ z : F, quadraticChar F (g2 u z * g4 u z) = ∑ z : F, quadraticChar F (P z * Q z) := by
    refine Finset.sum_congr rfl fun z _ => by dsimp [g2, g4, P, Q]; ring_nf
  rw [hPeq, hsum1, MulChar.map_one, one_mul]
  have hdisc1 : ∀ t : F, (1 - (u + 1) * t) ^ 2 - 4 * (t - 1) * (-u ^ 2) =
      (u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2) := by
    intro t; rw [h4]; linear_combination -t * h3
  have hterm1 : ∀ t ∈ Finset.univ.erase (1 : F),
      (1 + quadraticChar F ((1 - (u + 1) * t) ^ 2 - 4 * (t - 1) * (-u ^ 2))) * quadraticChar F t =
      quadraticChar F t + quadraticChar F (t * ((u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2))) := by
    intro t _
    rw [hdisc1 t, add_mul, one_mul, map_mul, mul_comm (quadraticChar F t)]
  rw [Finset.sum_congr rfl hterm1, Finset.sum_add_distrib]
  have hsum_t : ∑ t ∈ Finset.univ.erase (1 : F), quadraticChar F t = -1 := by
    have h := Finset.add_sum_erase Finset.univ (fun t : F => quadraticChar F t) (Finset.mem_univ (1 : F))
    rw [quadraticChar_sum_zero hF, MulChar.map_one] at h
    linarith
  have hsum_t_full : ∑ t ∈ Finset.univ.erase (1 : F),
      quadraticChar F (t * ((u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2))) =
      (∑ t : F, quadraticChar F (t * ((u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2)))) - 1 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun t : F => quadraticChar F (t * ((u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2))))
      (Finset.mem_univ (1 : F))
    have h1v : (1 : F) * ((u + 1) ^ 2 * (1 : F) ^ 2 + (u - 1) ^ 2 * 1 + (1 - u ^ 2)) = u ^ 2 := by
      linear_combination h3
    have h1c : quadraticChar F ((1 : F) * ((u + 1) ^ 2 * (1 : F) ^ 2 + (u - 1) ^ 2 * 1 + (1 - u ^ 2))) = 1 := by
      rw [h1v, quadraticChar_sq_one' hu0]
    rw [h1c] at h
    linarith
  rw [hsum_t, hsum_t_full]
  -- Second quadratic ratio substitution on t
  set P1 : F → F := fun t => (u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2)
  set Q1 : F → F := fun t => t
  have hdisj1 : ∀ t : F, Q1 t = 0 → P1 t ≠ 0 := by
    intro t hqt hpt
    dsimp [Q1, P1] at hqt hpt
    rw [hqt] at hpt
    exact h1mu2 (by linear_combination hpt)
  have hquad1 : ∀ v t : F, P1 t = v * Q1 t ↔
      (u + 1) ^ 2 * t ^ 2 + ((u - 1) ^ 2 - v) * t + (1 - u ^ 2) = 0 := by
    intro v t; dsimp [P1, Q1]; constructor <;> intro h <;> linear_combination h
  have hsum2 := sum_chi_mul_via_ratio_all hodd_card P1 Q1 hdisj1
    (fun _ => (u + 1) ^ 2) (fun v => (u - 1) ^ 2 - v) (fun _ => 1 - u ^ 2)
    (fun _ => pow_ne_zero 2 hup1) hquad1
  have hP1eq : ∑ t : F, quadraticChar F (t * ((u + 1) ^ 2 * t ^ 2 + (u - 1) ^ 2 * t + (1 - u ^ 2))) =
      ∑ t : F, quadraticChar F (P1 t * Q1 t) := by
    refine Finset.sum_congr rfl fun t _ => by dsimp [P1, Q1]; rw [mul_comm]
  rw [hP1eq, hsum2]
  have hdisc2 : ∀ v : F, ((u - 1) ^ 2 - v) ^ 2 - 4 * (u + 1) ^ 2 * (1 - u ^ 2) =
      v ^ 2 + (u - 1) ^ 2 * v - (u - 1) * u ^ 3 := by
    intro v; rw [h4]
    linear_combination -((u - 1) ^ 2 * v - (u - 1) * (u ^ 3 + 2 * u)) * h3
  have hterm2 : ∀ v : F,
      (1 + quadraticChar F (((u - 1) ^ 2 - v) ^ 2 - 4 * (u + 1) ^ 2 * (1 - u ^ 2))) * quadraticChar F v =
      quadraticChar F v + quadraticChar F (v * (v ^ 2 + (u - 1) ^ 2 * v - (u - 1) * u ^ 3)) := by
    intro v
    rw [hdisc2 v, add_mul, one_mul, map_mul, mul_comm (quadraticChar F v)]
  simp_rw [hterm2, Finset.sum_add_distrib, quadraticChar_sum_zero hF, zero_add]
  -- Scale v = (u - 1)^2 * w, Frobenius w = y^3, scale y = -z / (u - 1)
  have hv_scale : ∑ v : F, quadraticChar F (v * (v ^ 2 + (u - 1) ^ 2 * v - (u - 1) * u ^ 3)) =
      ∑ w : F, quadraticChar F (w * (w ^ 2 + w - u ^ 3 / (u - 1) ^ 3)) := by
    have hbij := sum_bijective_eq (fun w : F => (u - 1) ^ 2 * w)
      ⟨fun x y h => mul_left_cancel₀ (pow_ne_zero 2 hum1') h,
        fun y => ⟨y / (u - 1) ^ 2, by field_simp [pow_ne_zero 2 hum1']⟩⟩
      (fun v => quadraticChar F (v * (v ^ 2 + (u - 1) ^ 2 * v - (u - 1) * u ^ 3)))
    rw [hbij]
    refine Finset.sum_congr rfl fun w _ => ?_
    have heq : ((u - 1) ^ 2 * w) * (((u - 1) ^ 2 * w) ^ 2 + (u - 1) ^ 2 * ((u - 1) ^ 2 * w) - (u - 1) * u ^ 3) =
        ((u - 1) ^ 3) ^ 2 * (w * (w ^ 2 + w - u ^ 3 / (u - 1) ^ 3)) := by
      field_simp [hum1']
    rw [heq, chi_sq_mul (pow_ne_zero 3 hum1')]
  rw [hv_scale]
  have hfrob : ∑ w : F, quadraticChar F (w * (w ^ 2 + w - u ^ 3 / (u - 1) ^ 3)) =
      ∑ y : F, quadraticChar F (y * (y ^ 2 + y - u / (u - 1))) := by
    rw [← sum_cube_char3 h3 (fun w : F => quadraticChar F (w * (w ^ 2 + w - u ^ 3 / (u - 1) ^ 3)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have heq : y ^ 3 * ((y ^ 3) ^ 2 + y ^ 3 - u ^ 3 / (u - 1) ^ 3) =
        (y * (y ^ 2 + y - u / (u - 1))) ^ 3 := by
      have hcube : (y ^ 2 + y - u / (u - 1)) ^ 3 = (y ^ 3) ^ 2 + y ^ 3 - u ^ 3 / (u - 1) ^ 3 := by
        have hsum1' := add_cube_char3 h3 (y ^ 2 + y) (-(u / (u - 1)))
        have hsum2' := add_cube_char3 h3 (y ^ 2) y
        rw [hsum2'] at hsum1'
        have hnegc : (-(u / (u - 1))) ^ 3 = -(u ^ 3 / (u - 1) ^ 3) := by
          rw [neg_pow, (by decide : Odd 3).neg_one_pow, neg_one_mul, div_pow]
        rw [hnegc] at hsum1'
        calc (y ^ 2 + y - u / (u - 1)) ^ 3 = (y ^ 2 + y + (-(u / (u - 1)))) ^ 3 := by ring
          _ = (y ^ 2) ^ 3 + y ^ 3 + -(u ^ 3 / (u - 1) ^ 3) := hsum1'
          _ = (y ^ 3) ^ 2 + y ^ 3 - u ^ 3 / (u - 1) ^ 3 := by ring
      rw [mul_pow, hcube]
    rw [heq, chi_cube]
  rw [hfrob]
  have hy_scale : ∑ y : F, quadraticChar F (y * (y ^ 2 + y - u / (u - 1))) =
      -quadraticChar F (u - 1) * ∑ z : F, quadraticChar F (z * (z ^ 2 - (u - 1) * z - (u ^ 2 - u))) := by
    have hbij := sum_bijective_eq (fun z : F => -z / (u - 1))
      ⟨fun x y h => by
        have h1 : -x = -y := div_eq_div_iff hum1' hum1' |>.mp h |> fun h2 => mul_right_cancel₀ hum1' h2
        exact neg_inj.mp h1,
       fun y => ⟨-y * (u - 1), by field_simp [hum1']⟩⟩
      (fun y => quadraticChar F (y * (y ^ 2 + y - u / (u - 1))))
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have heq : (-z / (u - 1)) * ((-z / (u - 1)) ^ 2 + (-z / (u - 1)) - u / (u - 1)) =
        ((u - 1)⁻¹ ^ 2) ^ 2 * ((-1) * (u - 1) * (z * (z ^ 2 - (u - 1) * z - (u ^ 2 - u)))) := by
      field_simp [hum1']
      ring
    rw [heq, chi_sq_mul (pow_ne_zero 2 (inv_ne_zero hum1')), map_mul, map_mul, hneg1]
    ring
  rw [hy_scale, hA]
  have hsum_chi : quadraticChar F (u + 1) + quadraticChar F (u - 1) = 0 := by
    rcases quadraticChar_dichotomy hup1 with ha | ha <;>
    rcases quadraticChar_dichotomy hum1' with hb | hb <;>
    rw [ha, hb] at hprod <;> omega
  linear_combination -(∑ z : F, quadraticChar F (z * (z ^ 2 - (u - 1) * z - (u ^ 2 - u)))) * hsum_chi

theorem prove_claim_8 : claim_8 := by
  intro n hodd F _ _ _ hcard u hu
  refine ⟨claim_8_part1 hodd hcard hu, ?_⟩
  rcases neg_u_props hodd hcard hu with ⟨hnu, hg3, hg2, hg4, hg5, hg1⟩
  have h1 := claim_8_part1 hodd hcard hnu
  have hs1 : ∑ z : F, quadraticChar F (g3 u z * g4 u z) =
      ∑ z : F, quadraticChar F (g2 (-u) z * g4 (-u) z) := by
    refine Finset.sum_congr rfl fun z _ => by rw [hg3 z, hg4 z]
  have hs2 : ∑ z : F, quadraticChar F (g1 u z * g3 u z * g4 u z) =
      ∑ z : F, quadraticChar F (g1 (-u) z * g2 (-u) z * g4 (-u) z) := by
    refine Finset.sum_congr rfl fun z _ => by simp only [map_mul, hg1 z, hg3 z, hg4 z]
  rw [hs1, hs2, h1]

theorem prove_claim_9 : claim_9 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h4 : (4 : F) = 1 := by linear_combination h3
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  have hF := ringChar_ne_two_of_odd_card hodd_card
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  set r : F := (-u ^ 2 + 1 - s) / u ^ 2
  have hA : ∑ z : F, quadraticChar F (g2 u z * g3 u z * g5 u z) =
      1 - ∑ y : F, quadraticChar F (y * (y ^ 2 - y + r)) := by
    have hfun : ∀ z : F, g2 u z * g3 u z * g5 u z =
        z ^ 2 * (-(phiU u) * ((z - 1 - u) * (z - 1 + u) * (z + 1 - s))) := by
      intro z; dsimp [g2, g3, g5]; rw [hdiv]; ring
    simp_rw [hfun, sum_pull_sq_zero]
    have h0 : quadraticChar F (-(phiU u) * ((0 - 1 - u) * (0 - 1 + u) * (0 + 1 - s))) = -1 := by
      have heq : -(phiU u) * ((0 - 1 - u) * (0 - 1 + u) * (0 + 1 - s)) =
          (-1) * ((1 - u ^ 2) * u ^ 2) := by
        have hp : phiU u * (1 - s) = u ^ 2 := by rw [← hdiv, mul_div_cancel₀ _ hphi0]
        linear_combination -(1 - u ^ 2) * hp
      rw [heq, map_mul, map_mul, hneg1, hchi1mu2, quadraticChar_sq_one' hu0]
      ring
    have hshift : ∑ z : F, quadraticChar F (-(phiU u) * ((z - 1 - u) * (z - 1 + u) * (z + 1 - s))) =
        -∑ y : F, quadraticChar F (y * (y ^ 2 - y + r)) := by
      have hbij := sum_bijective_eq (fun y : F => phiU u * y + s - 1)
        ⟨fun x y h => mul_left_cancel₀ hphi0 (by linear_combination h),
          fun z => ⟨(z + 1 - s) / phiU u, by field_simp [hphi0]; ring⟩⟩
        (fun z => quadraticChar F (-(phiU u) * ((z - 1 - u) * (z - 1 + u) * (z + 1 - s))))
      rw [hbij, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hs1p : phiU u ^ 2 * r = u ^ 2 - 1 - s := by
        have hsq_p : phiU u ^ 2 = -(u ^ 2 + 1 + s) := by
          unfold phiU
          calc (1 + s) ^ 2 = 1 + 2 * s + s ^ 2 := by ring
            _ = 1 - s + (1 - u ^ 2) := by rw [h2, hsq_eq]; ring
            _ = -(u ^ 2 + 1 + s) := by linear_combination h3
        rw [hsq_p]
        dsimp [r]
        field_simp [hu0]
        calc -((u ^ 2 + 1 + s) * (-u ^ 2 + 1 - s))
            = u ^ 4 - 1 + 2 * u ^ 2 * s + s ^ 2 := by ring
          _ = u ^ 4 - 1 - u ^ 2 * s + (1 - u ^ 2) := by rw [h2, hsq_eq]; ring
          _ = u ^ 2 * (u ^ 2 - 1 - s) := by ring
      have heq : -(phiU u) * (((phiU u * y + s - 1) - 1 - u) * ((phiU u * y + s - 1) - 1 + u) * ((phiU u * y + s - 1) + 1 - s)) =
          (-1) * (phiU u ^ 2) ^ 2 * (y * (y ^ 2 - y + r)) := by
        have hf1 : ((phiU u * y + s - 1) + 1 - s) = phiU u * y := by ring
        have hf2 : ((phiU u * y + s - 1) - 1 - u) * ((phiU u * y + s - 1) - 1 + u) =
            phiU u ^ 2 * (y ^ 2 - y + r) := by
          have hstep : (phiU u * y + s - 1 - 1) ^ 2 - (phiU u * y + s + 1) ^ 2 =
              (3 : F) * (1 - 2 * (phiU u * y + s)) := by ring
          rw [h3, zero_mul] at hstep
          calc ((phiU u * y + s - 1) - 1 - u) * ((phiU u * y + s - 1) - 1 + u)
              = (phiU u * y + s + 1) ^ 2 - u ^ 2 := by linear_combination hstep
            _ = phiU u ^ 2 * y ^ 2 + 2 * phiU u ^ 2 * y + 2 * s + (1 + s ^ 2 - u ^ 2) := by
                unfold phiU; ring
            _ = phiU u ^ 2 * y ^ 2 - phiU u ^ 2 * y - s + (1 + (1 - u ^ 2) - u ^ 2) := by
                rw [h2, hsq_eq]; ring
            _ = phiU u ^ 2 * y ^ 2 - phiU u ^ 2 * y + (u ^ 2 - 1 - s) + 3 * (1 - u ^ 2) := by ring
            _ = phiU u ^ 2 * y ^ 2 - phiU u ^ 2 * y + (u ^ 2 - 1 - s) := by rw [h3]; ring
            _ = phiU u ^ 2 * (y ^ 2 - y + r) := by rw [← hs1p]; ring
        rw [hf1, hf2]
        ring
      rw [heq, map_mul, map_mul, hneg1, quadraticChar_sq_one' (pow_ne_zero 2 hphi0)]
      ring
    rw [h0, hshift]
    ring
  -- Part B: g1 * g2 * g3 * g5
  have h1ms : 1 - s ≠ 0 := by
    intro h; rw [sub_eq_zero.mp h |> Eq.symm, one_pow] at hsq_eq
    exact hu0 (sq_eq_zero_iff.mp (by linear_combination hsq_eq))
  have hc1ne : 1 + (1 - u ^ 2) * s ≠ 0 := by
    intro h
    have h1 : (1 - u ^ 2) * s = -1 := eq_neg_of_add_eq_zero_right h
    have h2' : ((1 - u ^ 2) * s) ^ 2 = 1 := by rw [h1]; ring
    rw [mul_pow, hsq_eq, ← pow_succ] at h2'
    have hcube : (1 - u ^ 2) ^ 3 = 1 - u ^ 6 := by
      have hc := add_cube_char3 h3 1 (-u ^ 2)
      have hneg' : (-u ^ 2) ^ 3 = -u ^ 6 := by ring
      rw [one_pow, hneg'] at hc
      linear_combination hc
    rw [hcube] at h2'
    have hu6 : u ^ 6 = 0 := by linear_combination -h2'
    exact hu0 (eq_zero_of_pow_eq_zero hu6)
  set c₁ : F := (1 + (1 - u ^ 2) * s) / (u ^ 2 * (1 - u ^ 2))
  have hc1_ne : c₁ ≠ 0 := div_ne_zero hc1ne (mul_ne_zero (pow_ne_zero 2 hu0) h1mu2)
  have h1ms_prod : (1 - s) * (1 + (1 - u ^ 2) * s) = u ^ 2 * (1 + s) ^ 2 := by
    calc (1 - s) * (1 + (1 - u ^ 2) * s) = (1 - s) * (1 + s ^ 2 * s) := by rw [hsq_eq]
      _ = (1 - s) * (1 ^ 3 + s ^ 3) := by ring
      _ = (1 - s) * (1 + s) ^ 3 := by rw [add_cube_char3 h3 1 s]
      _ = (1 - s ^ 2) * (1 + s) ^ 2 := by ring
      _ = u ^ 2 * (1 + s) ^ 2 := by rw [hsq_eq]; ring
  have h1ms_c1 : quadraticChar F ((1 - s) * c₁) = 1 := by
    have h1ps : 1 + s ≠ 0 := hphi0
    have heq : (1 - s) * c₁ = ((1 + s) ^ 2) / (1 - u ^ 2) := by
      dsimp [c₁]
      rw [← mul_div_assoc, h1ms_prod]
      field_simp [hu0, h1mu2]
    rw [heq, chi_div, quadraticChar_sq_one' h1ps, hchi1mu2, mul_one]
  have hB : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g5 u z) =
      1 + ∑ y : F, quadraticChar F (y * (y ^ 2 - y + r)) := by
    have hfun : ∀ z : F, g1 u z * g2 u z * g3 u z * g5 u z =
        z ^ 2 * (((u + 1) * phiU u) * (z * (z - 1 - u) * (z - 1 + u) * (z + 1 - s))) := by
      intro z; dsimp [g1, g2, g3, g5]; rw [hdiv]; ring
    have hpull : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g5 u z) =
        - ∑ z : F, quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 - s)) := by
      have hsub : ∀ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g5 u z) =
          - quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 - s)) := by
        intro z
        rw [hfun z]
        by_cases hz : z = 0
        · simp [hz, quadraticChar_zero]
        · rw [chi_sq_mul hz, map_mul, hchiprod]; ring
      simp_rw [hsub, Finset.sum_neg_distrib]
    rw [hpull]
    have hzero : ∑ z : F, quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 - s)) =
        ∑ z ∈ Finset.univ.erase (0 : F), quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 - s)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
      simp [quadraticChar_zero]
    rw [hzero, sum_inv_erase_zero]
    have hinv_t : ∑ t ∈ Finset.univ.erase (0 : F),
        quadraticChar F (t⁻¹ * (t⁻¹ - 1 - u) * (t⁻¹ - 1 + u) * (t⁻¹ + 1 - s)) =
        (∑ t : F, quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 - s) * t))) - 1 := by
      have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
          quadraticChar F (t⁻¹ * (t⁻¹ - 1 - u) * (t⁻¹ - 1 + u) * (t⁻¹ + 1 - s)) =
          quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 - s) * t)) := by
        intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have heq : t⁻¹ * (t⁻¹ - 1 - u) * (t⁻¹ - 1 + u) * (t⁻¹ + 1 - s) =
            (t⁻¹ ^ 2) ^ 2 * ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 - s) * t)) := by
          field_simp [ht0]
          ring
        rw [heq, chi_sq_mul (pow_ne_zero 2 (inv_ne_zero ht0))]
      rw [Finset.sum_congr rfl hterm]
      have h := Finset.add_sum_erase Finset.univ
        (fun t : F => quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 - s) * t)))
        (Finset.mem_univ (0 : F))
      have h0v : quadraticChar F ((1 - (1 + u) * (0 : F)) * (1 - (1 - u) * 0) * (1 + (1 - s) * 0)) = 1 := by
        simp [MulChar.map_one]
      rw [h0v] at h
      linarith
    rw [hinv_t]
    set a : F := 1 / (1 - s) + 1 / (1 + u)
    set b : F := 1 / (1 - s) + 1 / (1 - u)
    have h1pu : 1 + u ≠ 0 := fun h => hup1 (by linear_combination h)
    have h1mu : 1 - u ≠ 0 := fun h => hum1' (by linear_combination -h)
    have hsum_ab : -(a + b) = c₁ := by
      dsimp [a, b, c₁]
      have hnum : (1 / (1 - s) + 1 / (1 + u)) + (1 / (1 - s) + 1 / (1 - u)) =
          (2 * (1 - u ^ 2) + 2 * (1 - s)) / ((1 - s) * (1 - u ^ 2)) := by
        field_simp [h1ms, h1pu, h1mu]
        ring
      rw [hnum, ← neg_div, div_eq_div_iff (mul_ne_zero h1ms h1mu2) (mul_ne_zero (pow_ne_zero 2 hu0) h1mu2)]
      have h1ps2' : (1 + s) ^ 2 = (1 - u ^ 2) + (1 - s) := by
        calc (1 + s) ^ 2 = (s ^ 2 - (1 - u ^ 2)) + 3 * s + ((1 - u ^ 2) + (1 - s)) := by ring
          _ = (1 - u ^ 2) + (1 - s) := by rw [hsq_eq, h3]; ring
      calc -(2 * (1 - u ^ 2) + 2 * (1 - s)) * (u ^ 2 * (1 - u ^ 2))
          = ((1 - u ^ 2) + (1 - s)) * u ^ 2 * (1 - u ^ 2) := by rw [h2]; ring
        _ = (u ^ 2 * (1 + s) ^ 2) * (1 - u ^ 2) := by rw [← h1ps2']; ring
        _ = (1 + (1 - u ^ 2) * s) * ((1 - s) * (1 - u ^ 2)) := by rw [← h1ms_prod]; ring
    have hprod_ab : a * b = c₁ ^ 2 * r ^ 3 := by
      dsimp [a, b, c₁, r]
      have hnum_r : (-u ^ 2 + 1 - s) ^ 3 = (1 - u ^ 2) ^ 3 - s ^ 3 := by
        have hc := add_cube_char3 h3 (1 - u ^ 2) (-s)
        have hns : (-s) ^ 3 = -s ^ 3 := by ring
        rw [hns] at hc
        calc (-u ^ 2 + 1 - s) ^ 3 = (1 - u ^ 2 + (-s)) ^ 3 := by ring
          _ = (1 - u ^ 2) ^ 3 - s ^ 3 := by linear_combination hc
      rw [div_pow, div_pow, div_mul_div_comm]
      have hden : (u ^ 2 * (1 - u ^ 2)) ^ 2 * (u ^ 2) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hu0) h1mu2)) (pow_ne_zero 3 (pow_ne_zero 2 hu0))
      have hden_ab : (1 - s) ^ 2 * (1 - u ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1ms) h1mu2
      have hrewrite : (1 / (1 - s) + 1 / (1 + u)) * (1 / (1 - s) + 1 / (1 - u)) =
          ((2 - s) ^ 2 - u ^ 2) / ((1 - s) ^ 2 * (1 - u ^ 2)) := by
        field_simp [h1ms, h1pu, h1mu]
        ring
      rw [hrewrite, div_eq_div_iff hden_ab hden, hnum_r]
      have hs3 : s ^ 3 = (1 - u ^ 2) * s := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ = (1 - u ^ 2) * s := by rw [hsq_eq]
      have h1ms_sq : ((1 - s) * (1 + (1 - u ^ 2) * s)) ^ 2 = u ^ 4 * (1 + s) ^ 4 := by
        rw [h1ms_prod]; ring
      have hs4 : (1 + s) ^ 4 = (1 + s) * (1 + s) ^ 3 := by ring
      have h1ps3 : (1 + s) ^ 3 = 1 + (1 - u ^ 2) * s := by
        rw [add_cube_char3 h3 1 s, one_pow, hs3]
      have h2ms : (2 - s) ^ 2 - u ^ 2 = -(1 - u ^ 2 + s) := by
        calc (2 - s) ^ 2 - u ^ 2
            = (s ^ 2 - (1 - u ^ 2)) + 3 * (2 - s - u ^ 2) - (1 - u ^ 2 + s) := by ring
          _ = -(1 - u ^ 2 + s) := by rw [hsq_eq, h3]; ring
      have hfactor1 : (1 - u ^ 2) ^ 3 - s ^ 3 = (1 - u ^ 2) * ((1 - u ^ 2) ^ 2 - s) := by
        rw [hs3]; ring
      have h1ps2 : (1 + s) ^ 2 = 1 + (1 - u ^ 2) - s := by
        calc (1 + s) ^ 2 = (s ^ 2 - (1 - u ^ 2)) + 3 * s + (1 + (1 - u ^ 2) - s) := by ring
          _ = 1 + (1 - u ^ 2) - s := by rw [hsq_eq, h3]; ring
      have h1ps4 : (1 + s) ^ 4 = 1 + (1 - u ^ 2) ^ 2 + (1 + (1 - u ^ 2)) * s := by
        calc (1 + s) ^ 4 = ((1 + s) ^ 2) ^ 2 := by ring
          _ = (1 + (1 - u ^ 2) - s) ^ 2 := by rw [h1ps2]
          _ = (s ^ 2 - (1 - u ^ 2)) + 3 * ((1 - u ^ 2) - (1 + (1 - u ^ 2)) * s) +
              (1 + (1 - u ^ 2) ^ 2 + (1 + (1 - u ^ 2)) * s) := by ring
          _ = 1 + (1 - u ^ 2) ^ 2 + (1 + (1 - u ^ 2)) * s := by rw [hsq_eq, h3]; ring
      have hu6_eq : ((1 - u ^ 2) ^ 3 - 1) * (1 - u ^ 2 + s) = u ^ 6 * (-(1 - u ^ 2 + s)) := by
        have ht3 : (1 - u ^ 2) ^ 3 - 1 = -u ^ 6 := by
          have hc : (1 - (1 - u ^ 2)) ^ 3 + ((1 - u ^ 2) ^ 3 - 1) =
              3 * ((1 - u ^ 2) * ((1 - u ^ 2) - 1)) := by ring
          rw [h3, zero_mul] at hc
          have hu : 1 - (1 - u ^ 2) = u ^ 2 := by ring
          rw [hu] at hc
          linear_combination hc
        rw [ht3]; ring
      have hmid : (1 + s) ^ 4 * ((1 - u ^ 2) ^ 2 - s) = u ^ 6 * (-(1 - u ^ 2 + s)) := by
        calc (1 + s) ^ 4 * ((1 - u ^ 2) ^ 2 - s)
            = (1 + (1 - u ^ 2) ^ 2 + (1 + (1 - u ^ 2)) * s) * ((1 - u ^ 2) ^ 2 - s) := by rw [h1ps4]
          _ = -(1 + (1 - u ^ 2)) * (s ^ 2 - (1 - u ^ 2)) +
              ((1 - u ^ 2) ^ 3 - 1) * (1 - u ^ 2 + s) := by ring
          _ = ((1 - u ^ 2) ^ 3 - 1) * (1 - u ^ 2 + s) := by rw [hsq_eq, sub_self, mul_zero, zero_add]
          _ = u ^ 6 * (-(1 - u ^ 2 + s)) := hu6_eq
      calc ((2 - s) ^ 2 - u ^ 2) * ((u ^ 2 * (1 - u ^ 2)) ^ 2 * (u ^ 2) ^ 3)
          = u ^ 4 * (1 - u ^ 2) ^ 2 * (u ^ 6 * (-(1 - u ^ 2 + s))) := by rw [h2ms]; ring
        _ = u ^ 4 * (1 - u ^ 2) ^ 2 * ((1 + s) ^ 4 * ((1 - u ^ 2) ^ 2 - s)) := by rw [← hmid]
        _ = (u ^ 4 * (1 + s) ^ 4) * (1 - u ^ 2) * ((1 - u ^ 2) * ((1 - u ^ 2) ^ 2 - s)) := by ring
        _ = ((1 - s) * (1 + (1 - u ^ 2) * s)) ^ 2 * (1 - u ^ 2) * ((1 - u ^ 2) ^ 3 - s ^ 3) := by
            rw [← h1ms_sq, ← hfactor1]
        _ = ((1 + (1 - u ^ 2) * s) ^ 2 * ((1 - u ^ 2) ^ 3 - s ^ 3)) * ((1 - s) ^ 2 * (1 - u ^ 2)) := by ring
    have hshift_t : ∑ t : F, quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 - s) * t)) =
        quadraticChar F (1 - s) * ∑ v : F, quadraticChar F (v * (v ^ 2 + c₁ * v + c₁ ^ 2 * r ^ 3)) := by
      have hbij := sum_bijective_eq (fun v : F => v - 1 / (1 - s))
        ⟨fun x y h => by linear_combination h, fun t => ⟨t + 1 / (1 - s), by ring⟩⟩
        (fun t => quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 - s) * t)))
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have heq : (1 - (1 + u) * (v - 1 / (1 - s))) * (1 - (1 - u) * (v - 1 / (1 - s))) * (1 + (1 - s) * (v - 1 / (1 - s))) =
          (1 - u ^ 2) * (1 - s) * (v * (v ^ 2 + c₁ * v + c₁ ^ 2 * r ^ 3)) := by
        rw [← hprod_ab, ← hsum_ab]
        dsimp [a, b]
        field_simp [h1ms, h1pu, h1mu]
        ring
      rw [heq, map_mul, map_mul, hchi1mu2, one_mul]
    rw [hshift_t]
    have hv_scale : ∑ v : F, quadraticChar F (v * (v ^ 2 + c₁ * v + c₁ ^ 2 * r ^ 3)) =
        quadraticChar F c₁ * ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r ^ 3)) := by
      have hbij := sum_bijective_eq (fun y : F => c₁ * y)
        ⟨fun x y h => mul_left_cancel₀ hc1_ne h, fun v => ⟨v / c₁, by field_simp [hc1_ne]⟩⟩
        (fun v => quadraticChar F (v * (v ^ 2 + c₁ * v + c₁ ^ 2 * r ^ 3)))
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have heq : (c₁ * y) * ((c₁ * y) ^ 2 + c₁ * (c₁ * y) + c₁ ^ 2 * r ^ 3) =
          c₁ ^ 2 * (c₁ * (y * (y ^ 2 + y + r ^ 3))) := by ring
      rw [heq, chi_sq_mul hc1_ne, map_mul]
    rw [hv_scale, ← mul_assoc, ← map_mul, h1ms_c1, one_mul]
    have hfrob : ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r ^ 3)) =
        -∑ w : F, quadraticChar F (w * (w ^ 2 - w + r)) := by
      have hnegbij := sum_bijective_eq (fun y : F => -y)
        ⟨fun x y h => neg_inj.mp h, fun y => ⟨-y, neg_neg y⟩⟩
        (fun y => quadraticChar F (y * (y ^ 2 + y + r ^ 3)))
      rw [hnegbij, ← sum_cube_char3 h3 (fun w : F => quadraticChar F ((-w) * ((-w) ^ 2 + (-w) + r ^ 3))),
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcube : (w ^ 2 - w + r) ^ 3 = (w ^ 3) ^ 2 - w ^ 3 + r ^ 3 := by
        have h1' := add_cube_char3 h3 (w ^ 2 - w) r
        have h2' := add_cube_char3 h3 (w ^ 2) (-w)
        linear_combination h1' + h2'
      have heq : (-w ^ 3) * ((-w ^ 3) ^ 2 + (-w ^ 3) + r ^ 3) = (-1) * (w * (w ^ 2 - w + r)) ^ 3 := by
        rw [mul_pow, hcube]; ring
      rw [heq, map_mul, hneg1, chi_cube]
      ring
    rw [hfrob]
    ring
  rw [hA, hB]
  ring

theorem prove_claim_10 : claim_10 := by
  intro n hodd F _ _ _ hcard u hu
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  have hg4 := g4_factor h3 hsq_eq
  have hcne : s - 1 ≠ 0 := by
    intro h; have hs1 : s = 1 := sub_eq_zero.mp h
    rw [hs1, one_pow] at hsq_eq
    exact hu0 (sq_eq_zero_iff.mp (by linear_combination hsq_eq))
  have h1ps : 1 + s ≠ 0 := hphi0
  have h1ms : 1 - s ≠ 0 := fun h => hcne (by linear_combination -h)
  have h1pu : 1 + u ≠ 0 := fun h => hup1 (by linear_combination h)
  have h1mu : 1 - u ≠ 0 := fun h => hum1' (by linear_combination -h)
  have hsq_p : phiU u ^ 2 = -(u ^ 2 + 1 + s) := by
    unfold phiU
    calc (1 + s) ^ 2 = 1 + 2 * s + s ^ 2 := by ring
      _ = 1 - s + (1 - u ^ 2) := by rw [h2, hsq_eq]; ring
      _ = -(u ^ 2 + 1 + s) := by linear_combination h3
  have hmid : (1 + s) * (((s - 1) - 1 - u) * ((s - 1) - 1 + u)) = s * (u ^ 2 + 1 + s) := by
    calc (1 + s) * (((s - 1) - 1 - u) * ((s - 1) - 1 + u))
        = (1 + s) * (s ^ 2 - s + 1 - u ^ 2) - 3 * ((1 + s) * (s - 1)) := by ring
      _ = (1 + s) * (2 * (1 - u ^ 2) - s) := by rw [hsq_eq, h3]; ring
      _ = (1 + s) * (-(1 - u ^ 2) - s) := by rw [h2]; ring
      _ = -(1 - u ^ 2) - s - (1 - u ^ 2) * s - s ^ 2 := by ring
      _ = -2 * (1 - u ^ 2) + (u ^ 2 - 2) * s := by rw [hsq_eq]; ring
      _ = (1 - u ^ 2) + (u ^ 2 + 1) * s := by rw [h2]; ring
      _ = s ^ 2 + (u ^ 2 + 1) * s := by rw [hsq_eq]
      _ = s * (u ^ 2 + 1 + s) := by ring
  set r2 : F := (1 - u ^ 2 + s) / u ^ 2
  have hA : ∑ z : F, quadraticChar F (g2 u z * g3 u z * g4 u z * g5 u z) =
      2 + ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r2)) := by
    have hfun : ∀ z : F, g2 u z * g3 u z * g4 u z * g5 u z =
        z ^ 2 * ((z - (s - 1)) ^ 2 * (-(phiU u) * (z - 1 - u) * (z - 1 + u) * (z + 1 + s))) := by
      intro z; rw [hg4 z]; dsimp [g2, g3, g5]; rw [hdiv]; ring
    simp_rw [hfun, sum_pull_two_sq hcne]
    have h0 : quadraticChar F (-(phiU u) * (0 - 1 - u) * (0 - 1 + u) * (0 + 1 + s)) = -1 := by
      have h0s : (0 : F) + 1 + s = phiU u := by simp [phiU, s]
      have heq : -(phiU u) * ((0 : F) - 1 - u) * (0 - 1 + u) * (0 + 1 + s) =
          (-1) * (phiU u ^ 2 * (1 - u ^ 2)) := by
        rw [h0s]; ring
      rw [heq, map_mul, map_mul, hneg1, quadraticChar_sq_one' hphi0, hchi1mu2]
      ring
    have hc : quadraticChar F (-(phiU u) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s)) = -1 := by
      have heq : -(phiU u) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s) =
          (-1) * (s * phiU u) ^ 2 := by
        have hphi_def : phiU u = 1 + s := rfl
        have h2s : (s - 1) + 1 + s = 2 * s := by ring
        calc -(phiU u) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s)
            = -((1 + s) * (((s - 1) - 1 - u) * ((s - 1) - 1 + u))) * (2 * s) := by
                rw [h2s, hphi_def]; ring
          _ = -(s * (u ^ 2 + 1 + s)) * (2 * s) := by rw [hmid]
          _ = (-(phiU u ^ 2)) * s ^ 2 := by rw [hsq_p, h2]; ring
          _ = (-1) * (s * phiU u) ^ 2 := by ring
      rw [heq, map_mul, hneg1, quadraticChar_sq_one' (mul_ne_zero hs0 hphi0)]
      ring
    have hshift : ∑ z : F, quadraticChar F (-(phiU u) * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)) =
        ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r2)) := by
      have hbij := sum_bijective_eq (fun y : F => (s - 1) * y - 1 - s)
        ⟨fun x y h => mul_left_cancel₀ hcne (by linear_combination h),
          fun z => ⟨(z + 1 + s) / (s - 1), by field_simp [hcne]; ring⟩⟩
        (fun z => quadraticChar F (-(phiU u) * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)))
      rw [hbij]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsr2 : (s - 1) ^ 2 * r2 = u ^ 2 - 1 + s := by
        dsimp [r2]
        field_simp [hu0]
        have h1 : (s - 1) ^ 2 = s + (1 - u ^ 2) + 1 := by linear_combination hsq_eq - s * h3
        rw [h1]
        linear_combination hsq_eq + (1 - u ^ 2) * (1 + s) * h3
      have hf2 : (((s - 1) * y - 1 - s) - 1 - u) * (((s - 1) * y - 1 - s) - 1 + u) =
          (s - 1) ^ 2 * (y ^ 2 + y + r2) := by
        have h2s : ((s - 1) * y - 1 - s) - 1 = (s - 1) * y - (s - 1) - 3 := by ring
        rw [h2s, h3, sub_zero]
        have hterm : (-1 : F) * (1 - u ^ 2) + s = u ^ 2 - 1 + s := by ring
        calc ((s - 1) * y - (s - 1) - u) * ((s - 1) * y - (s - 1) + u)
            = (s - 1) ^ 2 * y ^ 2 - 2 * (s - 1) ^ 2 * y + (s ^ 2 - 2 * s + 1 - u ^ 2) := by ring
          _ = (s - 1) ^ 2 * y ^ 2 + (s - 1) ^ 2 * y + ((1 - u ^ 2) + s + 1 - u ^ 2) := by
              rw [h2, hsq_eq]; ring
          _ = (s - 1) ^ 2 * y ^ 2 + (s - 1) ^ 2 * y + (2 * (1 - u ^ 2) + s) := by ring
          _ = (s - 1) ^ 2 * y ^ 2 + (s - 1) ^ 2 * y + (u ^ 2 - 1 + s) := by rw [h2, hterm]
          _ = (s - 1) ^ 2 * (y ^ 2 + y + r2) := by rw [← hsr2]; ring
      have heq : -(phiU u) * (((s - 1) * y - 1 - s) - 1 - u) * (((s - 1) * y - 1 - s) - 1 + u) *
            (((s - 1) * y - 1 - s) + 1 + s) =
          ((s - 1) * u) ^ 2 * (y * (y ^ 2 + y + r2)) := by
        have hf1 : ((s - 1) * y - 1 - s) + 1 + s = (s - 1) * y := by ring
        have hpu : -(phiU u) * (s - 1) = u ^ 2 := by unfold phiU; linear_combination -hsq_eq
        calc -(phiU u) * (((s - 1) * y - 1 - s) - 1 - u) * (((s - 1) * y - 1 - s) - 1 + u) *
              (((s - 1) * y - 1 - s) + 1 + s)
            = -(phiU u) * ((((s - 1) * y - 1 - s) - 1 - u) * (((s - 1) * y - 1 - s) - 1 + u)) *
                ((s - 1) * y) := by rw [hf1]; ring
          _ = -(phiU u) * ((s - 1) ^ 2 * (y ^ 2 + y + r2)) * ((s - 1) * y) := by rw [hf2]
          _ = (-(phiU u) * (s - 1)) * (s - 1) ^ 2 * (y * (y ^ 2 + y + r2)) := by ring
          _ = ((s - 1) * u) ^ 2 * (y * (y ^ 2 + y + r2)) := by rw [hpu]; ring
      rw [heq, chi_sq_mul (mul_ne_zero hcne hu0)]
    rw [h0, hc, hshift]
    ring
  have hc2ne : 1 - (1 - u ^ 2) * s ≠ 0 := by
    intro h
    have h1 : (1 - u ^ 2) * s = 1 := by linear_combination -h
    have h2' : ((1 - u ^ 2) * s) ^ 2 = 1 := by rw [h1]; ring
    rw [mul_pow, hsq_eq, ← pow_succ] at h2'
    have hcube : (1 - u ^ 2) ^ 3 = 1 - u ^ 6 := by
      have hc := add_cube_char3 h3 1 (-u ^ 2)
      have hneg' : (-u ^ 2) ^ 3 = -u ^ 6 := by ring
      rw [one_pow, hneg'] at hc
      linear_combination hc
    rw [hcube] at h2'
    have hu6 : u ^ 6 = 0 := by linear_combination -h2'
    exact hu0 (eq_zero_of_pow_eq_zero hu6)
  set c2 : F := (1 - (1 - u ^ 2) * s) / (u ^ 2 * (1 - u ^ 2))
  have hc2_ne : c2 ≠ 0 := div_ne_zero hc2ne (mul_ne_zero (pow_ne_zero 2 hu0) h1mu2)
  have h1ps_prod : (1 + s) * (1 - (1 - u ^ 2) * s) = u ^ 2 * (1 - s) ^ 2 := by
    calc (1 + s) * (1 - (1 - u ^ 2) * s) = (1 + s) * (1 - s ^ 2 * s) := by rw [hsq_eq]
      _ = (1 + s) * (1 ^ 3 + (-s) ^ 3) := by ring
      _ = (1 + s) * (1 - s) ^ 3 := by
          have hc := add_cube_char3 h3 1 (-s)
          have h1 : (1 + (-s)) ^ 3 = (1 - s) ^ 3 := by ring
          rw [h1] at hc; rw [← hc]
      _ = (1 - s ^ 2) * (1 - s) ^ 2 := by ring
      _ = u ^ 2 * (1 - s) ^ 2 := by rw [hsq_eq]; ring
  have h1ps_c2 : quadraticChar F ((1 + s) * c2) = 1 := by
    have heq : (1 + s) * c2 = ((1 - s) ^ 2) / (1 - u ^ 2) := by
      dsimp [c2]
      rw [← mul_div_assoc, h1ps_prod]
      field_simp [hu0, h1mu2]
    rw [heq, chi_div, quadraticChar_sq_one' h1ms, hchi1mu2, mul_one]
  have hB : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z) =
      - ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r2)) := by
    have hfun : ∀ z : F, g1 u z * g2 u z * g3 u z * g4 u z * g5 u z =
        z ^ 2 * ((z - (s - 1)) ^ 2 * (((u + 1) * phiU u) * (z * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)))) := by
      intro z; rw [hg4 z]; dsimp [g1, g2, g3, g5]; rw [hdiv]; ring
    have hpull : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z) =
        -1 - ∑ z : F, quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)) := by
      have hpull0 : ∀ z ∈ Finset.univ.erase (s - 1),
          quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z) =
          - quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)) := by
        intro z hz
        have hzs : z - (s - 1) ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hz).1
        rw [hfun z]
        by_cases hz0 : z = 0
        · simp [hz0, quadraticChar_zero]
        · rw [chi_sq_mul hz0, chi_sq_mul hzs, map_mul, hchiprod]; ring
      have hs1_val : quadraticChar F (g1 u (s - 1) * g2 u (s - 1) * g3 u (s - 1) * g4 u (s - 1) * g5 u (s - 1)) = 0 := by
        have hg40 : g4 u (s - 1) = 0 := by rw [hg4]; ring
        simp [hg40, quadraticChar_zero]
      have hs1_rhs : quadraticChar F ((s - 1) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s)) = -1 := by
        have h1ms_p : (1 - s) * (1 + s) = u ^ 2 := by linear_combination -hsq_eq
        have heq : (s - 1) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s) = -(u * s) ^ 2 := by
          have hl : (1 + s) * ((s - 1) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s)) =
              (1 + s) * (-(u * s) ^ 2) := by
            have h2s : (s - 1) + 1 + s = 2 * s := by ring
            calc (1 + s) * ((s - 1) * ((s - 1) - 1 - u) * ((s - 1) - 1 + u) * ((s - 1) + 1 + s))
                = (s - 1) * ((1 + s) * (((s - 1) - 1 - u) * ((s - 1) - 1 + u))) * (2 * s) := by rw [h2s]; ring
              _ = (s - 1) * (s * (u ^ 2 + 1 + s)) * (2 * s) := by rw [hmid]
              _ = (1 - s) * (-(phiU u ^ 2)) * s ^ 2 := by rw [hsq_p, h2]; ring
              _ = -((1 - s) * (1 + s)) * (1 + s) * s ^ 2 := by
                  have hphi_def : phiU u = 1 + s := rfl; rw [hphi_def]; ring
              _ = (1 + s) * (-(u * s) ^ 2) := by rw [h1ms_p]; ring
          exact mul_left_cancel₀ h1ps hl
        rw [heq, show -(u * s) ^ 2 = (-1) * (u * s) ^ 2 by ring, map_mul, hneg1,
            quadraticChar_sq_one' (mul_ne_zero hu0 hs0)]
        ring
      have hL := Finset.add_sum_erase Finset.univ
        (fun z : F => quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z))
        (Finset.mem_univ (s - 1))
      have hR := Finset.add_sum_erase Finset.univ
        (fun z : F => quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)))
        (Finset.mem_univ (s - 1))
      rw [hs1_val, zero_add, Finset.sum_congr rfl hpull0, Finset.sum_neg_distrib] at hL
      rw [hs1_rhs] at hR
      linarith
    rw [hpull]
    have hzero : ∑ z : F, quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)) =
        ∑ z ∈ Finset.univ.erase (0 : F), quadraticChar F (z * (z - 1 - u) * (z - 1 + u) * (z + 1 + s)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
      simp [quadraticChar_zero]
    rw [hzero, sum_inv_erase_zero]
    have hinv_t : ∑ t ∈ Finset.univ.erase (0 : F),
        quadraticChar F (t⁻¹ * (t⁻¹ - 1 - u) * (t⁻¹ - 1 + u) * (t⁻¹ + 1 + s)) =
        (∑ t : F, quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 + s) * t))) - 1 := by
      have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
          quadraticChar F (t⁻¹ * (t⁻¹ - 1 - u) * (t⁻¹ - 1 + u) * (t⁻¹ + 1 + s)) =
          quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 + s) * t)) := by
        intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have heq : t⁻¹ * (t⁻¹ - 1 - u) * (t⁻¹ - 1 + u) * (t⁻¹ + 1 + s) =
            (t⁻¹ ^ 2) ^ 2 * ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 + s) * t)) := by
          field_simp [ht0]; ring
        rw [heq, chi_sq_mul (pow_ne_zero 2 (inv_ne_zero ht0))]
      rw [Finset.sum_congr rfl hterm]
      have h := Finset.add_sum_erase Finset.univ
        (fun t : F => quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 + s) * t)))
        (Finset.mem_univ (0 : F))
      have h0v : quadraticChar F ((1 - (1 + u) * (0 : F)) * (1 - (1 - u) * 0) * (1 + (1 + s) * 0)) = 1 := by
        simp [MulChar.map_one]
      rw [h0v] at h
      linarith
    rw [hinv_t]
    set a : F := 1 / (1 + s) + 1 / (1 + u)
    set b : F := 1 / (1 + s) + 1 / (1 - u)
    have hsum_ab : -(a + b) = c2 := by
      dsimp [a, b, c2]
      have hnum : (1 / (1 + s) + 1 / (1 + u)) + (1 / (1 + s) + 1 / (1 - u)) =
          (2 * (1 - u ^ 2) + 2 * (1 + s)) / ((1 + s) * (1 - u ^ 2)) := by
        field_simp [h1ps, h1pu, h1mu]; ring
      rw [hnum, ← neg_div, div_eq_div_iff (mul_ne_zero h1ps h1mu2) (mul_ne_zero (pow_ne_zero 2 hu0) h1mu2)]
      have h1ms2' : (1 - s) ^ 2 = (1 - u ^ 2) + (1 + s) := by
        linear_combination hsq_eq - s * h3
      calc -(2 * (1 - u ^ 2) + 2 * (1 + s)) * (u ^ 2 * (1 - u ^ 2))
          = ((1 - u ^ 2) + (1 + s)) * u ^ 2 * (1 - u ^ 2) := by rw [h2]; ring
        _ = (u ^ 2 * (1 - s) ^ 2) * (1 - u ^ 2) := by rw [← h1ms2']; ring
        _ = (1 - (1 - u ^ 2) * s) * ((1 + s) * (1 - u ^ 2)) := by rw [← h1ps_prod]; ring
    have hprod_ab : a * b = c2 ^ 2 * r2 ^ 3 := by
      dsimp [a, b, c2, r2]
      have hnum_r : (1 - u ^ 2 + s) ^ 3 = (1 - u ^ 2) ^ 3 + s ^ 3 :=
        add_cube_char3 h3 (1 - u ^ 2) s
      rw [div_pow, div_pow, div_mul_div_comm]
      have hden : (u ^ 2 * (1 - u ^ 2)) ^ 2 * (u ^ 2) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hu0) h1mu2)) (pow_ne_zero 3 (pow_ne_zero 2 hu0))
      have hden_ab : (1 + s) ^ 2 * (1 - u ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1ps) h1mu2
      have hrewrite : (1 / (1 + s) + 1 / (1 + u)) * (1 / (1 + s) + 1 / (1 - u)) =
          ((2 + s) ^ 2 - u ^ 2) / ((1 + s) ^ 2 * (1 - u ^ 2)) := by
        field_simp [h1ps, h1pu, h1mu]; ring
      rw [hrewrite, div_eq_div_iff hden_ab hden, hnum_r]
      have hs3 : s ^ 3 = (1 - u ^ 2) * s := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ = (1 - u ^ 2) * s := by rw [hsq_eq]
      have h1ps_sq : ((1 + s) * (1 - (1 - u ^ 2) * s)) ^ 2 = u ^ 4 * (1 - s) ^ 4 := by
        rw [h1ps_prod]; ring
      have h2ps : (2 + s) ^ 2 - u ^ 2 = -(1 - u ^ 2 - s) := by
        linear_combination hsq_eq + (2 + s - u ^ 2) * h3
      have hfactor1 : (1 - u ^ 2) ^ 3 + s ^ 3 = (1 - u ^ 2) * ((1 - u ^ 2) ^ 2 + s) := by
        rw [hs3]; ring
      have h1ms2 : (1 - s) ^ 2 = 1 + (1 - u ^ 2) + s := by
        linear_combination hsq_eq - s * h3
      have h1ms4 : (1 - s) ^ 4 = 1 + (1 - u ^ 2) ^ 2 - (1 + (1 - u ^ 2)) * s := by
        calc (1 - s) ^ 4 = ((1 - s) ^ 2) ^ 2 := by ring
          _ = (1 + (1 - u ^ 2) + s) ^ 2 := by rw [h1ms2]
          _ = (s ^ 2 - (1 - u ^ 2)) + 3 * ((1 - u ^ 2) + (1 + (1 - u ^ 2)) * s) +
              (1 + (1 - u ^ 2) ^ 2 - (1 + (1 - u ^ 2)) * s) := by ring
          _ = 1 + (1 - u ^ 2) ^ 2 - (1 + (1 - u ^ 2)) * s := by rw [hsq_eq, h3]; ring
      have hu6_eq : ((1 - u ^ 2) ^ 3 - 1) * (1 - u ^ 2 - s) = u ^ 6 * (-(1 - u ^ 2 - s)) := by
        have ht3 : (1 - u ^ 2) ^ 3 - 1 = -u ^ 6 := by
          have hc : (1 - (1 - u ^ 2)) ^ 3 + ((1 - u ^ 2) ^ 3 - 1) =
              3 * ((1 - u ^ 2) * ((1 - u ^ 2) - 1)) := by ring
          rw [h3, zero_mul] at hc
          have hu' : 1 - (1 - u ^ 2) = u ^ 2 := by ring
          rw [hu'] at hc
          linear_combination hc
        rw [ht3]; ring
      have hmid' : (1 - s) ^ 4 * ((1 - u ^ 2) ^ 2 + s) = u ^ 6 * (-(1 - u ^ 2 - s)) := by
        calc (1 - s) ^ 4 * ((1 - u ^ 2) ^ 2 + s)
            = (1 + (1 - u ^ 2) ^ 2 - (1 + (1 - u ^ 2)) * s) * ((1 - u ^ 2) ^ 2 + s) := by rw [h1ms4]
          _ = -(1 + (1 - u ^ 2)) * (s ^ 2 - (1 - u ^ 2)) +
              ((1 - u ^ 2) ^ 3 - 1) * (1 - u ^ 2 - s) := by ring
          _ = ((1 - u ^ 2) ^ 3 - 1) * (1 - u ^ 2 - s) := by rw [hsq_eq, sub_self, mul_zero, zero_add]
          _ = u ^ 6 * (-(1 - u ^ 2 - s)) := hu6_eq
      calc ((2 + s) ^ 2 - u ^ 2) * ((u ^ 2 * (1 - u ^ 2)) ^ 2 * (u ^ 2) ^ 3)
          = u ^ 4 * (1 - u ^ 2) ^ 2 * (u ^ 6 * (-(1 - u ^ 2 - s))) := by rw [h2ps]; ring
        _ = u ^ 4 * (1 - u ^ 2) ^ 2 * ((1 - s) ^ 4 * ((1 - u ^ 2) ^ 2 + s)) := by rw [← hmid']
        _ = (u ^ 4 * (1 - s) ^ 4) * (1 - u ^ 2) * ((1 - u ^ 2) * ((1 - u ^ 2) ^ 2 + s)) := by ring
        _ = ((1 + s) * (1 - (1 - u ^ 2) * s)) ^ 2 * (1 - u ^ 2) * ((1 - u ^ 2) ^ 3 + s ^ 3) := by
            rw [← h1ps_sq, ← hfactor1]
        _ = ((1 - (1 - u ^ 2) * s) ^ 2 * ((1 - u ^ 2) ^ 3 + s ^ 3)) * ((1 + s) ^ 2 * (1 - u ^ 2)) := by ring
    have hshift_t : ∑ t : F, quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 + s) * t)) =
        quadraticChar F (1 + s) * ∑ v : F, quadraticChar F (v * (v ^ 2 + c2 * v + c2 ^ 2 * r2 ^ 3)) := by
      have hbij := sum_bijective_eq (fun v : F => v - 1 / (1 + s))
        ⟨fun x y h => by linear_combination h, fun t => ⟨t + 1 / (1 + s), by ring⟩⟩
        (fun t => quadraticChar F ((1 - (1 + u) * t) * (1 - (1 - u) * t) * (1 + (1 + s) * t)))
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have heq : (1 - (1 + u) * (v - 1 / (1 + s))) * (1 - (1 - u) * (v - 1 / (1 + s))) * (1 + (1 + s) * (v - 1 / (1 + s))) =
          (1 - u ^ 2) * (1 + s) * (v * (v ^ 2 + c2 * v + c2 ^ 2 * r2 ^ 3)) := by
        rw [← hprod_ab, ← hsum_ab]
        dsimp [a, b]
        field_simp [h1ps, h1pu, h1mu]
        ring
      rw [heq, map_mul, map_mul, hchi1mu2, one_mul]
    rw [hshift_t]
    have hv_scale : ∑ v : F, quadraticChar F (v * (v ^ 2 + c2 * v + c2 ^ 2 * r2 ^ 3)) =
        quadraticChar F c2 * ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r2 ^ 3)) := by
      have hbij := sum_bijective_eq (fun y : F => c2 * y)
        ⟨fun x y h => mul_left_cancel₀ hc2_ne h, fun v => ⟨v / c2, by field_simp [hc2_ne]⟩⟩
        (fun v => quadraticChar F (v * (v ^ 2 + c2 * v + c2 ^ 2 * r2 ^ 3)))
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have heq : (c2 * y) * ((c2 * y) ^ 2 + c2 * (c2 * y) + c2 ^ 2 * r2 ^ 3) =
          c2 ^ 2 * (c2 * (y * (y ^ 2 + y + r2 ^ 3))) := by ring
      rw [heq, chi_sq_mul hc2_ne, map_mul]
    rw [hv_scale, ← mul_assoc, ← map_mul, h1ps_c2, one_mul]
    have hfrob : ∑ y : F, quadraticChar F (y * (y ^ 2 + y + r2 ^ 3)) =
        ∑ w : F, quadraticChar F (w * (w ^ 2 + w + r2)) := by
      rw [← sum_cube_char3 h3 (fun y : F => quadraticChar F (y * (y ^ 2 + y + r2 ^ 3)))]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcube : (w ^ 2 + w + r2) ^ 3 = (w ^ 3) ^ 2 + w ^ 3 + r2 ^ 3 := by
        have h1' := add_cube_char3 h3 (w ^ 2 + w) r2
        have h2' := add_cube_char3 h3 (w ^ 2) w
        linear_combination h1' + h2'
      have heq : w ^ 3 * ((w ^ 3) ^ 2 + w ^ 3 + r2 ^ 3) = (w * (w ^ 2 + w + r2)) ^ 3 := by
        rw [mul_pow, hcube]
      rw [heq, chi_cube]
    rw [hfrob]
    ring
  rw [hA, hB]
  ring

lemma claim_11_part1 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F} (hu : inU0MinusF3 u) :
    ∑ z : F, quadraticChar F (g2 u z * g5 u z) +
      ∑ z : F, quadraticChar F (g3 u z * g4 u z * g5 u z) =
        quadraticChar F (sqrtChi F (1 - u ^ 2) + 1 + u) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h4 : (4 : F) = 1 := by linear_combination h3
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  have hg4 := g4_factor h3 hsq_eq
  have h1ms : 1 - s ≠ 0 := by
    intro h; have hs1 : s = 1 := by linear_combination -h
    rw [hs1, one_pow] at hsq_eq
    exact hu0 (sq_eq_zero_iff.mp (by linear_combination hsq_eq))
  have hA : ∑ z : F, quadraticChar F (g2 u z * g5 u z) =
      quadraticChar F (phiU u) * ∑ t : F, quadraticChar F (t * (t ^ 2 + (u + s) * t + (u - 1) * (1 + s))) := by
    have hfun : ∀ z : F, g2 u z * g5 u z =
        (-(phiU u)) * (z * (z ^ 2 - (u + s) * z - (u + 1) * (1 - s))) := by
      intro z; dsimp [g2, g5]; rw [hdiv]; ring
    have hpull : ∑ z : F, quadraticChar F (g2 u z * g5 u z) =
        -quadraticChar F (phiU u) * ∑ z : F, quadraticChar F (z * (z ^ 2 - (u + s) * z - (u + 1) * (1 - s))) := by
      simp_rw [hfun, map_mul, ← Finset.mul_sum]
      have hmp : quadraticChar F (-(phiU u)) = -quadraticChar F (phiU u) := by
        rw [show -(phiU u) = (-1) * phiU u by ring, map_mul, hneg1]; ring
      rw [hmp]
    rw [hpull]
    set P : F → F := fun z => z ^ 2 - (u + s) * z - (u + 1) * (1 - s)
    set Q : F → F := fun z => z
    have hdisj : ∀ z : F, Q z = 0 → P z ≠ 0 := by
      intro z hqz hpz
      dsimp [Q, P] at hqz hpz
      rw [hqz] at hpz
      have hz : (u + 1) * (1 - s) = 0 := by linear_combination -hpz
      rcases mul_eq_zero.mp hz with h1 | h1
      · exact hup1 h1
      · exact h1ms h1
    have hquad : ∀ t z : F, P z = t * Q z ↔ 1 * z ^ 2 + (-(t + u + s)) * z + (-(u + 1) * (1 - s)) = 0 := by
      intro t z; dsimp [P, Q]; constructor <;> intro h <;> linear_combination h
    have hsum := sum_chi_mul_via_ratio_all hodd_card P Q hdisj
      (fun _ => 1) (fun t => -(t + u + s)) (fun _ => -(u + 1) * (1 - s)) (fun _ => one_ne_zero) hquad
    have hdisc : ∀ t : F, (-(t + u + s)) ^ 2 - 4 * 1 * (-(u + 1) * (1 - s)) =
        t ^ 2 - (u + s) * t + (u - 1) * (1 + s) := by
      intro t
      rw [h4]
      calc (-(t + u + s)) ^ 2 - 1 * 1 * (-(u + 1) * (1 - s))
          = t ^ 2 + 2 * (u + s) * t + (u ^ 2 + 2 * u * s + s ^ 2) + (u + 1 - u * s - s) := by ring
        _ = t ^ 2 - (u + s) * t + (u ^ 2 - u * s + (1 - u ^ 2)) + (u + 1 - u * s - s) := by
            rw [h2, hsq_eq]; ring
        _ = t ^ 2 - (u + s) * t + (u + 1 - s + 1 - 2 * u * s) := by ring
        _ = t ^ 2 - (u + s) * t + (u - 1) * (1 + s) := by
            rw [h2]; linear_combination h3
    have hPeq : ∑ z : F, quadraticChar F (z * (z ^ 2 - (u + s) * z - (u + 1) * (1 - s))) =
        ∑ t : F, quadraticChar F (t * (t ^ 2 - (u + s) * t + (u - 1) * (1 + s))) := by
      have heq1 : ∑ z : F, quadraticChar F (z * (z ^ 2 - (u + s) * z - (u + 1) * (1 - s))) =
          ∑ z : F, quadraticChar F (P z * Q z) := by
        refine Finset.sum_congr rfl fun z _ => by dsimp [P, Q]; rw [mul_comm]
      rw [heq1, hsum]
      have hterm : ∀ t : F,
          (1 + quadraticChar F ((-(t + u + s)) ^ 2 - 4 * 1 * (-(u + 1) * (1 - s)))) * quadraticChar F t =
          quadraticChar F t + quadraticChar F (t * (t ^ 2 - (u + s) * t + (u - 1) * (1 + s))) := by
        intro t; rw [hdisc t, add_mul, one_mul, map_mul, mul_comm (quadraticChar F t)]
      simp_rw [hterm, Finset.sum_add_distrib, quadraticChar_sum_zero (ringChar_ne_two_of_odd_card hodd_card), zero_add]
    rw [hPeq]
    have hbij := sum_bijective_eq (fun t : F => -t)
      ⟨fun x y h => neg_inj.mp h, fun t => ⟨-t, neg_neg t⟩⟩
      (fun t => quadraticChar F (t * (t ^ 2 - (u + s) * t + (u - 1) * (1 + s))))
    rw [hbij, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq : (-t) * ((-t) ^ 2 - (u + s) * (-t) + (u - 1) * (1 + s)) =
        (-1) * (t * (t ^ 2 + (u + s) * t + (u - 1) * (1 + s))) := by ring
    rw [heq, map_mul, hneg1]
    ring
  have hB : ∑ z : F, quadraticChar F (g3 u z * g4 u z * g5 u z) =
      quadraticChar F (s + 1 + u) -
      quadraticChar F (phiU u) * ∑ t : F, quadraticChar F (t * (t ^ 2 + (u + s) * t + (u - 1) * (1 + s))) := by
    have hfun : ∀ z : F, g3 u z * g4 u z * g5 u z =
        (z - (s - 1)) ^ 2 * (-(phiU u) * (z * (z ^ 2 + (u + s) * z + (u - 1) * (1 + s)))) := by
      intro z
      rw [hg4 z]
      dsimp [g3, g5]
      rw [hdiv]
      ring
    simp_rw [hfun, sum_pull_sq]
    have hc : quadraticChar F (-(phiU u) * ((s - 1) * ((s - 1) ^ 2 + (u + s) * (s - 1) + (u - 1) * (1 + s)))) =
        -quadraticChar F (s + 1 + u) := by
      have h1 : -(phiU u) * (s - 1) = u ^ 2 := by unfold phiU; linear_combination -hsq_eq
      have h2' : (s - 1) ^ 2 + (u + s) * (s - 1) + (u - 1) * (1 + s) = -s * (s + 1 + u) := by
        calc (s - 1) ^ 2 + (u + s) * (s - 1) + (u - 1) * (1 + s)
            = 2 * s ^ 2 + 2 * u * s - 4 * s := by ring
          _ = -s ^ 2 - u * s - s := by rw [h2, h4]; ring
          _ = -s * (s + 1 + u) := by ring
      have heq : -(phiU u) * ((s - 1) * ((s - 1) ^ 2 + (u + s) * (s - 1) + (u - 1) * (1 + s))) =
          (-1) * u ^ 2 * s * (s + 1 + u) := by
        calc -(phiU u) * ((s - 1) * ((s - 1) ^ 2 + (u + s) * (s - 1) + (u - 1) * (1 + s)))
            = (-(phiU u) * (s - 1)) * ((s - 1) ^ 2 + (u + s) * (s - 1) + (u - 1) * (1 + s)) := by ring
          _ = u ^ 2 * (-s * (s + 1 + u)) := by rw [h1, h2']
          _ = (-1) * u ^ 2 * s * (s + 1 + u) := by ring
      rw [heq, mul_assoc (-1), mul_assoc (-1), map_mul, hneg1, map_mul, map_mul,
          quadraticChar_sq_one' hu0, hsq_chi]
      ring
    have hsum_pull : ∑ z : F, quadraticChar F (-(phiU u) * (z * (z ^ 2 + (u + s) * z + (u - 1) * (1 + s)))) =
        -quadraticChar F (phiU u) * ∑ t : F, quadraticChar F (t * (t ^ 2 + (u + s) * t + (u - 1) * (1 + s))) := by
      simp_rw [map_mul, ← Finset.mul_sum]
      have hmp : quadraticChar F (-(phiU u)) = -quadraticChar F (phiU u) := by
        rw [show -(phiU u) = (-1) * phiU u by ring, map_mul, hneg1]; ring
      rw [hmp]
    rw [hc, hsum_pull]
    ring
  rw [hA, hB]
  ring

theorem prove_claim_11 : claim_11 := by
  intro n hodd F _ _ _ hcard u hu
  refine ⟨claim_11_part1 hodd hcard hu, ?_⟩
  rcases neg_u_props hodd hcard hu with ⟨hnu, hg3, hg2, hg4, hg5, hg1⟩
  have h1 := claim_11_part1 hodd hcard hnu
  have hs1 : ∑ z : F, quadraticChar F (g3 u z * g5 u z) =
      ∑ z : F, quadraticChar F (g2 (-u) z * g5 (-u) z) := by
    refine Finset.sum_congr rfl fun z _ => by rw [hg3 z, hg5 z]
  have hs2 : ∑ z : F, quadraticChar F (g2 u z * g4 u z * g5 u z) =
      ∑ z : F, quadraticChar F (g3 (-u) z * g4 (-u) z * g5 (-u) z) := by
    refine Finset.sum_congr rfl fun z _ => by simp only [map_mul, hg2 z, hg4 z, hg5 z]
  rw [hs1, hs2, h1]
  congr 2
  rw [neg_sq]
  ring

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have ha : (1 : ZMod 3) ≠ 0 := by decide
  have h1 := (h 1 (by decide) (by decide) hcard 1 1 ha).1 0
  have hN1 : N1_count 1 (1 : ZMod 3) 1 0 = 0 := by
    unfold N1_count
    have hemp : ({0, -(1 : ZMod 3)} : Finset (ZMod 3)).filter
        (fun x => nhF 1 1 (x + 1) - nhF 1 1 x = 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h0
      have hsub : nhF 1 (1 : ZMod 3) (x + 1) - nhF 1 1 x = 1 := by
        unfold nhF
        norm_num
      rw [hsub] at h0
      exact (by decide : (1 : ZMod 3) ≠ 0) h0
    rw [hemp, Finset.card_empty]
  rw [hN1] at h1
  have hchi : quadraticChar (ZMod 3) 1 = 1 := MulChar.map_one _
  simp [hchi] at h1

lemma three_le_of_inU0MinusF3 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F} (hu : inU0MinusF3 u) : 3 ≤ n := by
  by_contra hlt
  have h1 : n = 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  subst h1
  have hcard3 : Fintype.card F = 3 := by simpa using hcard
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card (odd_card_of_card_three_pow hcard)
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0m1 : (0 : F) ≠ -1 := fun h => zero_ne_one (by linear_combination -h)
  have h1m1 : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  have hs : ({0, 1, -1} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h1m1
    · simp [h01, h0m1]
  have huniv : ({0, 1, -1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hs, hcard3])
  have hmem : u ∈ ({0, 1, -1} : Finset F) := by rw [huniv]; exact Finset.mem_univ u
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hu.2 hmem

lemma chi_eq_pow_half {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card F = 3 ^ n) {x : F} (hx : x ≠ 0) :
    x ^ ((3 ^ n - 1) / 2) = (quadraticChar F x : F) := by
  have hodd := odd_card_of_card_three_pow hcard
  have hF := ringChar_ne_two_of_odd_card hodd
  have hdiv : Fintype.card F / 2 = (3 ^ n - 1) / 2 := by
    rw [hcard]
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hodd3 : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
    obtain ⟨k, hk⟩ := hodd3
    omega
  have hpow1 : x ^ (3 ^ n - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one x hx
    simpa [hcard] using h
  have heven : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := by
    have hodd3 : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
    obtain ⟨k, hk⟩ := hodd3
    omega
  have hsq : (x ^ ((3 ^ n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, heven, hpow1]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · have hsqx : IsSquare x := (FiniteField.isSquare_iff hF hx).mpr (by rw [hdiv]; exact h1)
    have hchi : quadraticChar F x = 1 := (quadraticChar_one_iff_isSquare hx).mpr hsqx
    rw [h1, hchi]
    simp
  · have hns : ¬ IsSquare x := fun hsqx => by
      have h1 := (FiniteField.isSquare_iff hF hx).mp hsqx
      rw [hdiv, hm1] at h1
      exact two_ne_zero_of_odd_card hodd (by linear_combination -h1)
    have hchi : quadraticChar F x = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hns
    rw [hm1, hchi]
    simp

lemma nhF_zero {F : Type} [Field F] {n : ℕ} (hn3 : 3 ≤ n) (u : F) :
    nhF n u 0 = 0 := by
  unfold nhF
  have h3n : 27 ≤ 3 ^ n := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn3
  have hd1 : (3 ^ n - 1) / 2 - 1 ≠ 0 := by omega
  have hd2 : 3 ^ n - 2 ≠ 0 := by omega
  rw [zero_pow hd1, zero_pow hd2, mul_zero, add_zero]

lemma nhF_ne_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card F = 3 ^ n) (u : F) {x : F} (hx : x ≠ 0) :
    nhF n u x = (u * (quadraticChar F x : F) + 1) * x⁻¹ := by
  unfold nhF
  have h3n : 3 ≤ 3 ^ n := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hhalf : 1 ≤ (3 ^ n - 1) / 2 := by omega
  have hpow1 : x ^ ((3 ^ n - 1) / 2 - 1) = (quadraticChar F x : F) * x⁻¹ := by
    have h := congrArg (· * x⁻¹) (chi_eq_pow_half hn hcard hx)
    have hs : x ^ ((3 ^ n - 1) / 2) = x ^ ((3 ^ n - 1) / 2 - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hhalf]
    rw [hs, mul_assoc, mul_inv_cancel₀ hx, mul_one] at h
    exact h
  have hpow2 : x ^ (3 ^ n - 2) = x⁻¹ := by
    have h1 : x ^ (3 ^ n - 1) = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one x hx
      simpa [hcard] using h
    have hs : x ^ (3 ^ n - 1) = x ^ (3 ^ n - 2) * x := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hs] at h1
    have h2 := congrArg (· * x⁻¹) h1
    rwa [mul_assoc, mul_inv_cancel₀ hx, mul_one, one_mul] at h2
  rw [hpow1, hpow2]
  ring

lemma nhF_diff_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card F = 3 ^ n) (u a b x : F)
    (hx : x ≠ 0) (hxa : x + a ≠ 0) :
    nhF n u (x + a) - nhF n u x = b ↔
      b * x ^ 2 + (b * a - u * ((quadraticChar F (x + a) : F) - (quadraticChar F x : F))) * x +
        a * (u * (quadraticChar F x : F) + 1) = 0 := by
  rw [nhF_ne_zero hn hcard u hxa, nhF_ne_zero hn hcard u hx]
  have hmul : x * (x + a) ≠ 0 := mul_ne_zero hx hxa
  constructor
  · intro h
    have h'' : ((u * (quadraticChar F (x + a) : F) + 1) * (x + a)⁻¹ -
        (u * (quadraticChar F x : F) + 1) * x⁻¹ - b) * (x * (x + a)) = 0 := by
      rw [h, sub_self, zero_mul]
    have halg : ((u * (quadraticChar F (x + a) : F) + 1) * (x + a)⁻¹ -
        (u * (quadraticChar F x : F) + 1) * x⁻¹ - b) * (x * (x + a)) =
        -(b * x ^ 2 + (b * a - u * ((quadraticChar F (x + a) : F) - (quadraticChar F x : F))) * x +
          a * (u * (quadraticChar F x : F) + 1)) := by
      field_simp [hx, hxa]
      ring
    rw [halg, neg_eq_zero] at h''
    exact h''
  · intro h
    have halg : ((u * (quadraticChar F (x + a) : F) + 1) * (x + a)⁻¹ -
        (u * (quadraticChar F x : F) + 1) * x⁻¹ - b) * (x * (x + a)) =
        -(b * x ^ 2 + (b * a - u * ((quadraticChar F (x + a) : F) - (quadraticChar F x : F))) * x +
          a * (u * (quadraticChar F x : F) + 1)) := by
      field_simp [hx, hxa]
      ring
    have h'' : ((u * (quadraticChar F (x + a) : F) + 1) * (x + a)⁻¹ -
        (u * (quadraticChar F x : F) + 1) * x⁻¹ - b) * (x * (x + a)) = 0 := by
      rw [halg, h, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h'').resolve_right hmul)

lemma deltaNH_eq_N1_add_N2 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (u a b : F) :
    deltaNH n u a b = N1_count n u a b + N2_count n u a b := by
  unfold deltaNH N1_count N2_count
  have hdisj : Disjoint
      (({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b))
      (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ≠ -a ∧ nhF n u (x + a) - nhF n u x = b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1.1 with rfl | rfl
    · exact hx2.1 rfl
    · exact hx2.2.1 rfl
  have hun : Finset.univ.filter (fun x : F => nhF n u (x + a) - nhF n u x = b) =
      ({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b) ∪
      Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ≠ -a ∧ nhF n u (x + a) - nhF n u x = b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_cases hx0 : x = 0
      · exact Or.inl ⟨Or.inl hx0, h⟩
      · by_cases hxa : x = -a
        · exact Or.inl ⟨Or.inr hxa, h⟩
        · exact Or.inr ⟨hx0, hxa, h⟩
    · rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> exact h
  rw [hun, Finset.card_union_of_disjoint hdisj]

lemma N2_count_eq_sum_cases {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card F = 3 ^ n) (u a b : F) :
    N2_count n u a b = NI u a b + NII u a b + NIII u a b + NIV u a b := by
  have h3 := three_eq_zero_of_card hn hcard
  unfold N2_count NI NII NIII NIV
  set S0 := Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ≠ -a ∧ nhF n u (x + a) - nhF n u x = b)
  set S1 := Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 ∧
      b * x ^ 2 + a * b * x + a * (u + 1) = 0)
  set S2 := Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧ quadraticChar F x = -1 ∧
      b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0)
  set S3 := Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧ quadraticChar F x = 1 ∧
      b * x ^ 2 - (u - a * b) * x + a * (u + 1) = 0)
  set S4 := Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 ∧
      b * x ^ 2 + a * b * x - a * (u - 1) = 0)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [S1, S2, Finset.mem_filter] at hx1 hx2
    omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro x hx12 hx3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hx12 hx3
    rcases hx12 with h1 | h2' <;> omega
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro x hx123 hx4
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at hx123 hx4
    rcases hx123 with (h1 | h2') | h3' <;> omega
  have hun : S0 = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext x
    simp only [S0, S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, hxna, hdiff⟩
      have hxa : x + a ≠ 0 := fun h => hxna (eq_neg_of_add_eq_zero_left h)
      have heq := (nhF_diff_eq hn hcard u a b x hx0 hxa).mp hdiff
      rcases quadraticChar_dichotomy hxa with hca | hca <;>
      rcases quadraticChar_dichotomy hx0 with hc0 | hc0
      · refine Or.inl (Or.inl (Or.inl ⟨hca, hc0, ?_⟩))
        rw [hca, hc0] at heq
        simp only [Int.cast_one] at heq
        linear_combination heq
      · refine Or.inl (Or.inl (Or.inr ⟨hca, hc0, ?_⟩))
        rw [hca, hc0] at heq
        simp only [Int.cast_one, Int.cast_neg] at heq
        linear_combination heq + (u * x) * h3
      · refine Or.inl (Or.inr ⟨hca, hc0, ?_⟩)
        rw [hca, hc0] at heq
        simp only [Int.cast_one, Int.cast_neg] at heq
        linear_combination heq - (u * x) * h3
      · refine Or.inr ⟨hca, hc0, ?_⟩
        rw [hca, hc0] at heq
        simp only [Int.cast_neg, Int.cast_one] at heq
        linear_combination heq
    · intro h
      have hxa_c : x + a ≠ 0 ∧ x ≠ 0 := by
        rcases h with ((⟨hca, hc0, _⟩ | ⟨hca, hc0, _⟩) | ⟨hca, hc0, _⟩) | ⟨hca, hc0, _⟩ <;>
        exact ⟨fun h0 => by simp [h0, quadraticChar_zero] at hca,
               fun h0 => by simp [h0, quadraticChar_zero] at hc0⟩
      have hxna : x ≠ -a := fun h0 => hxa_c.1 (by rw [h0, neg_add_cancel])
      refine ⟨hxa_c.2, hxna, (nhF_diff_eq hn hcard u a b x hxa_c.2 hxa_c.1).mpr ?_⟩
      rcases h with ((⟨hca, hc0, heq⟩ | ⟨hca, hc0, heq⟩) | ⟨hca, hc0, heq⟩) | ⟨hca, hc0, heq⟩
      · rw [hca, hc0]; simp only [Int.cast_one]; linear_combination heq
      · rw [hca, hc0]; simp only [Int.cast_one, Int.cast_neg]; linear_combination heq - (u * x) * h3
      · rw [hca, hc0]; simp only [Int.cast_neg, Int.cast_one]; linear_combination heq + (u * x) * h3
      · rw [hca, hc0]; simp only [Int.cast_neg, Int.cast_one]; linear_combination heq
  rw [hun, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12]

theorem prove_claim_24 : claim_24 := by
  intro n hn3 hodd F _ _ _ hcard u a ha
  have hn : 0 < n := lt_of_lt_of_le (by decide) hn3
  have h3 := three_eq_zero_of_card hn hcard
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have h2ne := two_ne_zero_of_odd_card hodd_card
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold N1_count
    have h0_diff : nhF n u (0 + a) - nhF n u 0 = a⁻¹ * (1 + u * (quadraticChar F a : F)) := by
      rw [zero_add, nhF_zero hn3 u, sub_zero, nhF_ne_zero hn hcard u ha]
      ring
    have hna_diff : nhF n u (-a + a) - nhF n u (-a) = a⁻¹ * (1 - u * (quadraticChar F a : F)) := by
      rw [neg_add_cancel, nhF_zero hn3 u, zero_sub, nhF_ne_zero hn hcard u (neg_ne_zero.mpr ha)]
      have hcm : quadraticChar F (-a) = -quadraticChar F a := by
        rw [show -a = (-1) * a by ring, map_mul, hneg1]; ring
      rw [hcm, inv_neg]
      simp only [Int.cast_neg]
      ring
    have h0na : (0 : F) ≠ -a := fun h => ha (neg_eq_zero.mp h.symm)
    by_cases hu0 : u = 0
    · by_cases hb : b = a⁻¹
      · rw [if_pos ⟨hb, hu0⟩]
        have hflt : ({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b) = {0, -a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h; exact h.1
          · intro hx
            refine ⟨hx, ?_⟩
            rcases hx with rfl | rfl
            · rw [h0_diff, hu0, hb]; ring
            · rw [hna_diff, hu0, hb]; ring
        rw [hflt, Finset.card_pair h0na]
      · rw [if_neg (fun h => hb h.1), if_neg (fun h => h.1 hu0)]
        have hflt : ({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          intro hx hdiff
          rcases hx with rfl | rfl
          · rw [h0_diff, hu0] at hdiff; exact hb (by linear_combination -hdiff)
          · rw [hna_diff, hu0] at hdiff; exact hb (by linear_combination -hdiff)
        rw [hflt, Finset.card_empty]
    · have hne_vals : a⁻¹ * (1 + u * (quadraticChar F a : F)) ≠ a⁻¹ * (1 - u * (quadraticChar F a : F)) := by
        intro h
        have hc : (quadraticChar F a : F) ≠ 0 := by
          rcases quadraticChar_dichotomy ha with h1 | h1 <;> rw [h1] <;> simp [neg_ne_zero.mpr one_ne_zero]
        have hz : 2 * u * (quadraticChar F a : F) = 0 := by
          have := congrArg (a * ·) h
          simp only [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
          linear_combination this
        rcases mul_eq_zero.mp hz with h1 | h1
        · rcases mul_eq_zero.mp h1 with h2' | h2'
          · exact h2ne h2'
          · exact hu0 h2'
        · exact hc h1
      rw [if_neg (fun h => hu0 h.2)]
      by_cases hb1 : b = a⁻¹ * (1 + u * (quadraticChar F a : F))
      · rw [if_pos ⟨hu0, Or.inl hb1⟩]
        have hflt : ({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hdiff⟩
            · rfl
            · rw [hna_diff, hb1] at hdiff; exact False.elim (hne_vals hdiff.symm)
          · rintro rfl
            exact ⟨Or.inl rfl, by rw [h0_diff, hb1]⟩
        rw [hflt, Finset.card_singleton]
      · by_cases hb2 : b = a⁻¹ * (1 - u * (quadraticChar F a : F))
        · rw [if_pos ⟨hu0, Or.inr hb2⟩]
          have hflt : ({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b) = {-a} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hdiff⟩
              · rw [h0_diff, hb2] at hdiff; exact False.elim (hne_vals hdiff)
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, by rw [hna_diff, hb2]⟩
          rw [hflt, Finset.card_singleton]
        · rw [if_neg (fun h => by rcases h.2 with h' | h' <;> [exact hb1 h'; exact hb2 h'])]
          have hflt : ({0, -a} : Finset F).filter (fun x => nhF n u (x + a) - nhF n u x = b) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro (rfl | rfl) hdiff
            · rw [h0_diff] at hdiff; exact hb1 hdiff.symm
            · rw [hna_diff] at hdiff; exact hb2 hdiff.symm
          rw [hflt, Finset.card_empty]
  · intro hu
    rw [N2_count_eq_sum_cases hn hcard u a 0]
    have hsum_x : ∑ x : F, quadraticChar F (x + a) = 0 := by
      simpa using sum_chi_linear hodd_card one_ne_zero a
    have hsum_prod : ∑ x : F, quadraticChar F (x + a) * quadraticChar F x = -1 := by
      have heq : ∀ x : F, quadraticChar F (x + a) * quadraticChar F x =
          quadraticChar F (1 * x ^ 2 + a * x + 0) := fun x => by
        rw [← map_mul]; congr 1; ring
      simp_rw [heq]
      have hc1 := prove_claim_1 hodd_card 1 a 0 one_ne_zero
      dsimp at hc1
      have hd : a ^ 2 - 4 * 0 * 1 ≠ 0 := by simpa using pow_ne_zero 2 ha
      rw [hc1, if_pos hd, MulChar.map_one]
    rcases hu with rfl | rfl
    · have hNI : NI 1 a 0 = 0 := by
        unfold NI
        have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧
            quadraticChar F x = 1 ∧ 0 * x ^ 2 + a * 0 * x + a * (1 + 1) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro _ _ h
          have h2a : a * (1 + 1) = 0 := by linear_combination h
          exact (mul_eq_zero.mp h2a).elim ha (fun h1 => h2ne (by linear_combination h1))
        rw [hemp, Finset.card_empty]
      have hNII : NII 1 a 0 = 0 := by
        unfold NII
        have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧
            quadraticChar F x = -1 ∧ 0 * x ^ 2 + (1 + a * 0) * x - a * (1 - 1) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro _ hx h
          have hx0 : x = 0 := by linear_combination h
          simp [hx0, quadraticChar_zero] at hx
        rw [hemp, Finset.card_empty]
      have hNIII : NIII 1 a 0 = 0 := by
        unfold NIII
        have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧
            quadraticChar F x = 1 ∧ 0 * x ^ 2 - (1 - a * 0) * x + a * (1 + 1) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hxa _ h
          have hx0 : x + a = 0 := by linear_combination -h + a * h3
          simp [hx0, quadraticChar_zero] at hxa
        rw [hemp, Finset.card_empty]
      have hNIV : NIV 1 a 0 = (3 ^ n - 3) / 4 := by
        have hflt : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧
            quadraticChar F x = -1 ∧ 0 * x ^ 2 + a * 0 * x - a * (1 - 1) = 0) =
            Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1) := by
          ext x; simp
        have hsum : ∑ x : F, (1 - quadraticChar F (x + a)) * (1 - quadraticChar F x) =
            4 * (NIV 1 a 0 : ℤ) + 2 := by
          have hterm : ∀ x : F, (1 - quadraticChar F (x + a)) * (1 - quadraticChar F x) =
              if x = 0 then 1 - quadraticChar F a
              else if x = -a then 1 + quadraticChar F a
              else if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then 4
              else 0 := by
            intro x
            by_cases hx0 : x = 0
            · subst hx0; simp [quadraticChar_zero]
            · rw [if_neg hx0]
              by_cases hxna : x = -a
              · subst hxna
                have hcm : quadraticChar F (-a) = -quadraticChar F a := by
                  rw [show -a = (-1) * a by ring, map_mul, hneg1]; ring
                simp [hcm, quadraticChar_zero]
              · rw [if_neg hxna]
                have hxa0 : x + a ≠ 0 := fun h => hxna (eq_neg_of_add_eq_zero_left h)
                rcases quadraticChar_dichotomy hxa0 with h1 | h1 <;>
                rcases quadraticChar_dichotomy hx0 with h2' | h2' <;>
                simp [h1, h2']
          simp_rw [hterm]
          have h0na : (0 : F) ≠ -a := fun h => ha (neg_eq_zero.mp h.symm)
          have hsplit0 := Finset.add_sum_erase Finset.univ
            (fun x : F => if x = 0 then 1 - quadraticChar F a
              else if x = -a then 1 + quadraticChar F a
              else if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ)
              else 0) (Finset.mem_univ (0 : F))
          have hsplitna := Finset.add_sum_erase (Finset.univ.erase (0 : F))
            (fun x : F => if x = 0 then 1 - quadraticChar F a
              else if x = -a then 1 + quadraticChar F a
              else if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ)
              else 0) (Finset.mem_erase.mpr ⟨h0na.symm, Finset.mem_univ (-a)⟩)
          have hrest : ∑ x ∈ (Finset.univ.erase (0 : F)).erase (-a),
              (if x = 0 then 1 - quadraticChar F a
               else if x = -a then 1 + quadraticChar F a
               else if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ)
               else 0) =
              ∑ x : F, if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ) else 0 := by
            have h0v : (if (quadraticChar F ((0 : F) + a) = -1 ∧ quadraticChar F 0 = -1) then (4 : ℤ) else 0) = 0 := by
              simp [quadraticChar_zero]
            have hnav : (if (quadraticChar F (-a + a) = -1 ∧ quadraticChar F (-a) = -1) then (4 : ℤ) else 0) = 0 := by
              simp [quadraticChar_zero]
            have hr := Finset.sum_congr rfl (fun x (hx : x ∈ (Finset.univ.erase (0 : F)).erase (-a)) =>
              show (if x = 0 then 1 - quadraticChar F a
                    else if x = -a then 1 + quadraticChar F a
                    else if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ)
                    else 0) =
                   if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ) else 0 from by
                have hxna := (Finset.mem_erase.mp hx).1
                have hx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                rw [if_neg hx0, if_neg hxna])
            rw [hr]
            have he1 := Finset.add_sum_erase Finset.univ
              (fun x : F => if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ) else 0)
              (Finset.mem_univ (0 : F))
            have he2 := Finset.add_sum_erase (Finset.univ.erase (0 : F))
              (fun x : F => if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ) else 0)
              (Finset.mem_erase.mpr ⟨h0na.symm, Finset.mem_univ (-a)⟩)
            rw [h0v, zero_add] at he1
            rw [hnav, zero_add] at he2
            rw [he2, he1]
          have hcard_sum : ∑ x : F, (if quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 then (4 : ℤ) else 0) =
              4 * (NIV 1 a 0 : ℤ) := by
            unfold NIV
            rw [hflt, ← Finset.sum_filter]
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [← hsplit0, ← hsplitna, hrest, hcard_sum]
          simp [h0na.symm]
          ring
        have hsum2 : ∑ x : F, (1 - quadraticChar F (x + a)) * (1 - quadraticChar F x) = (3 ^ n : ℤ) - 1 := by
          have heq : ∀ x : F, (1 - quadraticChar F (x + a)) * (1 - quadraticChar F x) =
              1 - quadraticChar F (x + a) - quadraticChar F x +
              quadraticChar F (x + a) * quadraticChar F x := fun x => by ring
          simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, hcard, nsmul_eq_mul, mul_one, hsum_x,
            quadraticChar_sum_zero (ringChar_ne_two_of_odd_card hodd_card), hsum_prod]
          push_cast
          ring
        have h4eq : 4 * (NIV 1 a 0 : ℤ) = (3 ^ n : ℤ) - 3 := by linarith
        have h3n : 3 ≤ 3 ^ n := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
        have hnat : 4 * NIV 1 a 0 = 3 ^ n - 3 := by
          have hsub : ((3 ^ n - 3 : ℕ) : ℤ) = (3 ^ n : ℤ) - 3 := Int.ofNat_sub h3n
          omega
        rw [← hnat, Nat.mul_div_right _ (by decide)]
      rw [hNI, hNII, hNIII, hNIV]
      omega
    · have hNII : NII (-1) a 0 = 0 := by
        unfold NII
        have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧
            quadraticChar F x = -1 ∧ 0 * x ^ 2 + (-1 + a * 0) * x - a * (-1 - 1) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro hxa _ h
          have hx0 : x + a = 0 := by linear_combination -h + a * h3
          simp [hx0, quadraticChar_zero] at hxa
        rw [hemp, Finset.card_empty]
      have hNIII : NIII (-1) a 0 = 0 := by
        unfold NIII
        have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧
            quadraticChar F x = 1 ∧ 0 * x ^ 2 - (-1 - a * 0) * x + a * (-1 + 1) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro _ hx h
          have hx0 : x = 0 := by linear_combination h
          simp [hx0, quadraticChar_zero] at hx
        rw [hemp, Finset.card_empty]
      have hNIV : NIV (-1) a 0 = 0 := by
        unfold NIV
        have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧
            quadraticChar F x = -1 ∧ 0 * x ^ 2 + a * 0 * x - a * (-1 - 1) = 0) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          intro _ _ h
          have h2a : a * (2 : F) = 0 := by linear_combination h
          exact (mul_eq_zero.mp h2a).elim ha h2ne
        rw [hemp, Finset.card_empty]
      have hNI : NI (-1) a 0 = (3 ^ n - 3) / 4 := by
        have hflt : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧
            quadraticChar F x = 1 ∧ 0 * x ^ 2 + a * 0 * x + a * (-1 + 1) = 0) =
            Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1) := by
          ext x; simp
        have hsum : ∑ x : F, (1 + quadraticChar F (x + a)) * (1 + quadraticChar F x) =
            4 * (NI (-1) a 0 : ℤ) + 2 := by
          have hterm : ∀ x : F, (1 + quadraticChar F (x + a)) * (1 + quadraticChar F x) =
              if x = 0 then 1 + quadraticChar F a
              else if x = -a then 1 - quadraticChar F a
              else if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then 4
              else 0 := by
            intro x
            by_cases hx0 : x = 0
            · subst hx0; simp [quadraticChar_zero]
            · rw [if_neg hx0]
              by_cases hxna : x = -a
              · subst hxna
                have hcm : quadraticChar F (-a) = -quadraticChar F a := by
                  rw [show -a = (-1) * a by ring, map_mul, hneg1]; ring
                simp [hcm, quadraticChar_zero]
                ring
              · rw [if_neg hxna]
                have hxa0 : x + a ≠ 0 := fun h => hxna (eq_neg_of_add_eq_zero_left h)
                rcases quadraticChar_dichotomy hxa0 with h1 | h1 <;>
                rcases quadraticChar_dichotomy hx0 with h2' | h2' <;>
                simp [h1, h2']
          simp_rw [hterm]
          have h0na : (0 : F) ≠ -a := fun h => ha (neg_eq_zero.mp h.symm)
          have hsplit0 := Finset.add_sum_erase Finset.univ
            (fun x : F => if x = 0 then 1 + quadraticChar F a
              else if x = -a then 1 - quadraticChar F a
              else if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ)
              else 0) (Finset.mem_univ (0 : F))
          have hsplitna := Finset.add_sum_erase (Finset.univ.erase (0 : F))
            (fun x : F => if x = 0 then 1 + quadraticChar F a
              else if x = -a then 1 - quadraticChar F a
              else if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ)
              else 0) (Finset.mem_erase.mpr ⟨h0na.symm, Finset.mem_univ (-a)⟩)
          have hrest : ∑ x ∈ (Finset.univ.erase (0 : F)).erase (-a),
              (if x = 0 then 1 + quadraticChar F a
               else if x = -a then 1 - quadraticChar F a
               else if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ)
               else 0) =
              ∑ x : F, if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ) else 0 := by
            have h0v : (if (quadraticChar F ((0 : F) + a) = 1 ∧ quadraticChar F 0 = 1) then (4 : ℤ) else 0) = 0 := by
              simp [quadraticChar_zero]
            have hnav : (if (quadraticChar F (-a + a) = 1 ∧ quadraticChar F (-a) = 1) then (4 : ℤ) else 0) = 0 := by
              simp [quadraticChar_zero]
            have hr := Finset.sum_congr rfl (fun x (hx : x ∈ (Finset.univ.erase (0 : F)).erase (-a)) =>
              show (if x = 0 then 1 + quadraticChar F a
                    else if x = -a then 1 - quadraticChar F a
                    else if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ)
                    else 0) =
                   if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ) else 0 from by
                have hxna := (Finset.mem_erase.mp hx).1
                have hx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                rw [if_neg hx0, if_neg hxna])
            rw [hr]
            have he1 := Finset.add_sum_erase Finset.univ
              (fun x : F => if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ) else 0)
              (Finset.mem_univ (0 : F))
            have he2 := Finset.add_sum_erase (Finset.univ.erase (0 : F))
              (fun x : F => if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ) else 0)
              (Finset.mem_erase.mpr ⟨h0na.symm, Finset.mem_univ (-a)⟩)
            rw [h0v, zero_add] at he1
            rw [hnav, zero_add] at he2
            rw [he2, he1]
          have hcard_sum : ∑ x : F, (if quadraticChar F (x + a) = 1 ∧ quadraticChar F x = 1 then (4 : ℤ) else 0) =
              4 * (NI (-1) a 0 : ℤ) := by
            unfold NI
            rw [hflt, ← Finset.sum_filter]
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [← hsplit0, ← hsplitna, hrest, hcard_sum]
          simp [h0na.symm]
          ring
        have hsum2 : ∑ x : F, (1 + quadraticChar F (x + a)) * (1 + quadraticChar F x) = (3 ^ n : ℤ) - 1 := by
          have heq : ∀ x : F, (1 + quadraticChar F (x + a)) * (1 + quadraticChar F x) =
              1 + quadraticChar F (x + a) + quadraticChar F x +
              quadraticChar F (x + a) * quadraticChar F x := fun x => by ring
          simp_rw [heq, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, hcard, nsmul_eq_mul, mul_one, hsum_x,
            quadraticChar_sum_zero (ringChar_ne_two_of_odd_card hodd_card), hsum_prod]
          push_cast
          ring
        have h4eq : 4 * (NI (-1) a 0 : ℤ) = (3 ^ n : ℤ) - 3 := by linarith
        have h3n : 3 ≤ 3 ^ n := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
        have hnat : 4 * NI (-1) a 0 = 3 ^ n - 3 := by
          have hsub : ((3 ^ n - 3 : ℕ) : ℤ) = (3 ^ n : ℤ) - 3 := Int.ofNat_sub h3n
          omega
        rw [← hnat, Nat.mul_div_right _ (by decide)]
      rw [hNI, hNII, hNIII, hNIV]
      omega
  · rintro ⟨hu0, hu1, hum1⟩
    rw [N2_count_eq_sum_cases hn hcard u a 0]
    have hup1 : u + 1 ≠ 0 := fun h => hum1 (by linear_combination h)
    have hum1' : u - 1 ≠ 0 := fun h => hu1 (by linear_combination h)
    have hprod : quadraticChar F (u + 1) * quadraticChar F (u - 1) = -1 := by
      rcases quadraticChar_dichotomy hup1 with h1 | h1 <;>
      rcases quadraticChar_dichotomy hum1' with h2' | h2' <;>
      simp_all [inU0]
    have hNI : NI u a 0 = 0 := by
      unfold NI
      have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧
          quadraticChar F x = 1 ∧ 0 * x ^ 2 + a * 0 * x + a * (u + 1) = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro _ _ h
        have hz : a * (u + 1) = 0 := by linear_combination h
        exact (mul_eq_zero.mp hz).elim ha hup1
      rw [hemp, Finset.card_empty]
    have hNIV : NIV u a 0 = 0 := by
      unfold NIV
      have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧
          quadraticChar F x = -1 ∧ 0 * x ^ 2 + a * 0 * x - a * (u - 1) = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro _ _ h
        have hz : a * (u - 1) = 0 := by linear_combination -h
        exact (mul_eq_zero.mp hz).elim ha hum1'
      rw [hemp, Finset.card_empty]
    have hNII : NII u a 0 = 0 := by
      unfold NII
      have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = 1 ∧
          quadraticChar F x = -1 ∧ 0 * x ^ 2 + (u + a * 0) * x - a * (u - 1) = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hxa hx h
        have hux : u * x = a * (u - 1) := by linear_combination h
        by_cases hzu : u = 0
        · rw [hzu, zero_mul] at hux
          exact (mul_eq_zero.mp hux.symm).elim ha (fun h1 => hum1' (by rw [hzu]; exact h1))
        · have huxa : u * (x + a) = -a * (u + 1) := by
            linear_combination hux + (a * u) * h3
          have hmul : u ^ 2 * (x * (x + a)) = (-1) * a ^ 2 * ((u + 1) * (u - 1)) := by
            calc u ^ 2 * (x * (x + a)) = (u * x) * (u * (x + a)) := by ring
              _ = (a * (u - 1)) * (-a * (u + 1)) := by rw [hux, huxa]
              _ = (-1) * a ^ 2 * ((u + 1) * (u - 1)) := by ring
          have hchi := congrArg (quadraticChar F) hmul
          rw [chi_sq_mul hzu, map_mul, hxa, hx, mul_assoc (-1 : F),
              map_mul, hneg1, chi_sq_mul ha, map_mul, hprod] at hchi
          omega
      rw [hemp, Finset.card_empty]
    have hNIII : NIII u a 0 = 0 := by
      unfold NIII
      have hemp : Finset.univ.filter (fun x : F => quadraticChar F (x + a) = -1 ∧
          quadraticChar F x = 1 ∧ 0 * x ^ 2 - (u - a * 0) * x + a * (u + 1) = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hxa hx h
        have hux : u * x = a * (u + 1) := by linear_combination -h
        by_cases hzu : u = 0
        · rw [hzu, zero_mul] at hux
          exact (mul_eq_zero.mp hux.symm).elim ha (fun h1 => hup1 (by rw [hzu]; exact h1))
        · have huxa : u * (x + a) = -a * (u - 1) := by
            linear_combination hux + (a * u) * h3
          have hmul : u ^ 2 * (x * (x + a)) = (-1) * a ^ 2 * ((u + 1) * (u - 1)) := by
            calc u ^ 2 * (x * (x + a)) = (u * x) * (u * (x + a)) := by ring
              _ = (a * (u + 1)) * (-a * (u - 1)) := by rw [hux, huxa]
              _ = (-1) * a ^ 2 * ((u + 1) * (u - 1)) := by ring
          have hchi := congrArg (quadraticChar F) hmul
          rw [chi_sq_mul hzu, map_mul, hxa, hx, mul_assoc (-1 : F),
              map_mul, hneg1, chi_sq_mul ha, map_mul, hprod] at hchi
          omega
      rw [hemp, Finset.card_empty]
    rw [hNI, hNII, hNIII, hNIV]

lemma chi_a_mul_div_b {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (b x : F) :
    quadraticChar F (a * x / b) = quadraticChar F (x / (a * b)) := by
  have heq : a * x / b = a ^ 2 * (x / (a * b)) := by
    by_cases hb : b = 0
    · simp [hb]
    · field_simp [ha, hb]
  rw [heq, chi_sq_mul ha]

lemma quad_eq_iff_sq {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {A : F} (hA : A ≠ 0) (B C x : F) :
    A * x ^ 2 + B * x + C = 0 ↔ (2 * A * x + B) ^ 2 = B ^ 2 - 4 * A * C := by
  have h4A : 4 * A ≠ 0 := mul_ne_zero (by
    have h4 : (4 : F) = 2 * 2 := by ring
    rw [h4]; exact mul_ne_zero h2 h2) hA
  constructor
  · intro h
    calc (2 * A * x + B) ^ 2 = 4 * A * (A * x ^ 2 + B * x + C) + (B ^ 2 - 4 * A * C) := by ring
      _ = B ^ 2 - 4 * A * C := by rw [h, mul_zero, zero_add]
  · intro h
    have h1 : 4 * A * (A * x ^ 2 + B * x + C) = 0 := by
      calc 4 * A * (A * x ^ 2 + B * x + C) = (2 * A * x + B) ^ 2 - (B ^ 2 - 4 * A * C) := by ring
        _ = 0 := by rw [h, sub_self]
    exact (mul_eq_zero.mp h1).resolve_left h4A

lemma quad_roots_neg_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {A : F} (hA : A ≠ 0) (B C : F)
    (hneg : quadraticChar F (B ^ 2 - 4 * A * C) = -1) :
    ∀ x : F, A * x ^ 2 + B * x + C ≠ 0 := by
  have h2 := two_ne_zero_of_odd_card hodd
  intro x hx
  have hsq : IsSquare (B ^ 2 - 4 * A * C) :=
    ⟨2 * A * x + B, by rw [← sq, ← (quad_eq_iff_sq h2 hA B C x).mp hx]⟩
  have hns : ¬ IsSquare (B ^ 2 - 4 * A * C) := quadraticChar_neg_one_iff_not_isSquare.mp hneg
  exact hns hsq

lemma quad_roots_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {A : F} (hA : A ≠ 0) (B C : F)
    (hz : B ^ 2 - 4 * A * C = 0) (x : F) :
    A * x ^ 2 + B * x + C = 0 ↔ x = -B / (2 * A) := by
  have h2 := two_ne_zero_of_odd_card hodd
  have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
  rw [quad_eq_iff_sq h2 hA B C x, hz, sq_eq_zero_iff]
  constructor
  · intro h
    have h1 : 2 * A * x = -B := by linear_combination h
    exact (eq_div_iff h2A).mpr (by rw [mul_comm]; exact h1)
  · intro h
    rw [h]
    field_simp [h2A]
    ring

lemma quad_roots_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {A : F} (hA : A ≠ 0) (B C : F)
    (hone : quadraticChar F (B ^ 2 - 4 * A * C) = 1) :
    ∃ x₁ x₂ : F, x₁ ≠ x₂ ∧
      (2 * A * x₁ + B) ^ 2 = B ^ 2 - 4 * A * C ∧
      2 * A * x₁ + B = -(2 * A * x₂ + B) ∧
      x₁ * x₂ = C / A ∧
      (∀ x : F, A * x ^ 2 + B * x + C = 0 ↔ x = x₁ ∨ x = x₂) := by
  have h2 := two_ne_zero_of_odd_card hodd
  have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
  have hd0 : B ^ 2 - 4 * A * C ≠ 0 := by
    intro h; rw [h, quadraticChar_zero] at hone; omega
  have hsq : IsSquare (B ^ 2 - 4 * A * C) := (quadraticChar_one_iff_isSquare hd0).mp hone
  rcases hsq with ⟨r, hr⟩
  have hr2 : r ^ 2 = B ^ 2 - 4 * A * C := by rw [sq, hr]
  have hr0 : r ≠ 0 := by
    intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at hr2; exact hd0 hr2.symm
  refine ⟨(-B + r) / (2 * A), (-B - r) / (2 * A), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : 2 * r = 0 := by
      have := congrArg (2 * A * ·) h
      field_simp [h2A] at this
      linear_combination this
    exact (mul_ne_zero h2 hr0) h1
  · have heq : 2 * A * ((-B + r) / (2 * A)) + B = r := by field_simp [h2A]; ring
    rw [heq, hr2]
  · field_simp [h2A]; ring
  · have h4 : (4 : F) ≠ 0 := by
      have h4' : (4 : F) = 2 * 2 := by ring
      rw [h4']; exact mul_ne_zero h2 h2
    field_simp [h2A, hA]
    linear_combination -hr2
  · intro x
    rw [quad_eq_iff_sq h2 hA B C x, ← hr2, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; field_simp [h2A]; linear_combination h
      · right; field_simp [h2A]; linear_combination h
    · rintro (rfl | rfl)
      · left; field_simp [h2A]; ring
      · right; field_simp [h2A]; ring

lemma card_quad_same_chi {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (h3 : (3 : F) = 0) (hneg1 : quadraticChar F (-1) = -1)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    (Finset.univ.filter (fun x : F =>
      quadraticChar F (x + a) = t ∧ quadraticChar F x = t ∧
      b * x ^ 2 + a * b * x + c = 0)).card =
      if quadraticChar F (1 - c / (a ^ 2 * b)) = 1 ∧ quadraticChar F (-c / b) = 1
      then 1 else 0 := by
  have h4 : (4 : F) = 1 := by linear_combination h3
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hcb : -c / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have hdisc : (a * b) ^ 2 - 4 * b * c = (a * b) ^ 2 * (1 - c / (a ^ 2 * b)) := by
    rw [h4]; field_simp [ha, hb]
  have hchi_disc : quadraticChar F ((a * b) ^ 2 - 4 * b * c) =
      quadraticChar F (1 - c / (a ^ 2 * b)) := by
    rw [hdisc, chi_sq_mul hab]
  have hprod_x : ∀ x : F, b * x ^ 2 + a * b * x + c = 0 →
      quadraticChar F (x + a) * quadraticChar F x = quadraticChar F (-c / b) := by
    intro x hx
    have heq : x * (x + a) = -c / b := by
      have h1 : b * (x * (x + a)) = -c := by linear_combination hx
      field_simp [hb]; linear_combination h1
    rw [← map_mul, mul_comm (x + a) x, heq]
  by_cases hcb1 : quadraticChar F (-c / b) = 1
  · by_cases hd1 : quadraticChar F (1 - c / (a ^ 2 * b)) = 1
    · rw [if_pos ⟨hd1, hcb1⟩]
      rw [← hchi_disc] at hd1
      rcases quad_roots_one hodd hb (a * b) c hd1 with ⟨x₁, x₂, hne, _, _, hvieta, hroots⟩
      have hpx1 : quadraticChar F (x₁ + a) * quadraticChar F x₁ = 1 := by
        rw [hprod_x x₁ ((hroots x₁).mpr (Or.inl rfl)), hcb1]
      have hpx2 : quadraticChar F (x₂ + a) * quadraticChar F x₂ = 1 := by
        rw [hprod_x x₂ ((hroots x₂).mpr (Or.inr rfl)), hcb1]
      have hx12 : quadraticChar F x₁ * quadraticChar F x₂ = -1 := by
        rw [← map_mul, hvieta]
        have heq : c / b = (-1) * (-c / b) := by ring
        rw [heq, map_mul, hneg1, hcb1]; ring
      have hx1_ne : x₁ ≠ 0 := fun h => by
        rw [h, quadraticChar_zero, zero_mul] at hx12; omega
      have hx2_ne : x₂ ≠ 0 := fun h => by
        rw [h, quadraticChar_zero, mul_zero] at hx12; omega
      have hboth : (quadraticChar F x₁ = t ∧ quadraticChar F x₂ ≠ t) ∨
          (quadraticChar F x₂ = t ∧ quadraticChar F x₁ ≠ t) := by
        rcases ht with rfl | rfl <;>
        rcases quadraticChar_dichotomy hx1_ne with h1 | h1 <;>
        rcases quadraticChar_dichotomy hx2_ne with h2 | h2 <;>
        simp [h1, h2] at hx12 ⊢
      rcases hboth with ⟨h1t, h2nt⟩ | ⟨h2t, h1nt⟩
      · have hflt : Finset.univ.filter (fun x : F =>
            quadraticChar F (x + a) = t ∧ quadraticChar F x = t ∧
            b * x ^ 2 + a * b * x + c = 0) = {x₁} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hxt, hr⟩
            rcases (hroots x).mp hr with rfl | rfl
            · rfl
            · exact False.elim (h2nt hxt)
          · rintro hx
            subst x
            refine ⟨?_, h1t, (hroots x₁).mpr (Or.inl rfl)⟩
            rw [h1t] at hpx1
            rcases ht with rfl | rfl <;> omega
        rw [hflt, Finset.card_singleton]
      · have hflt : Finset.univ.filter (fun x : F =>
            quadraticChar F (x + a) = t ∧ quadraticChar F x = t ∧
            b * x ^ 2 + a * b * x + c = 0) = {x₂} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hxt, hr⟩
            rcases (hroots x).mp hr with rfl | rfl
            · exact False.elim (h1nt hxt)
            · rfl
          · rintro hx
            subst x
            refine ⟨?_, h2t, (hroots x₂).mpr (Or.inr rfl)⟩
            rw [h2t] at hpx2
            rcases ht with rfl | rfl <;> omega
        rw [hflt, Finset.card_singleton]
    · rw [if_neg (fun h => hd1 h.1)]
      have hd_neg : quadraticChar F (1 - c / (a ^ 2 * b)) = -1 := by
        by_cases hdz : 1 - c / (a ^ 2 * b) = 0
        · have hc_eq : -c / b = (-1) * a ^ 2 := by
            have h1 : c / (a ^ 2 * b) = 1 := by linear_combination -hdz
            field_simp [ha, hb] at h1 ⊢
            linear_combination -h1
          rw [hc_eq, map_mul, hneg1, quadraticChar_sq_one' ha, mul_one] at hcb1
          omega
        · rcases quadraticChar_dichotomy hdz with h1 | h1
          · exact False.elim (hd1 h1)
          · exact h1
      rw [← hchi_disc] at hd_neg
      have hemp : Finset.univ.filter (fun x : F =>
          quadraticChar F (x + a) = t ∧ quadraticChar F x = t ∧
          b * x ^ 2 + a * b * x + c = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro _ _ hr
        exact quad_roots_neg_one hodd hb (a * b) c hd_neg x hr
      rw [hemp, Finset.card_empty]
  · rw [if_neg (fun h => hcb1 h.2)]
    have hemp : Finset.univ.filter (fun x : F =>
        quadraticChar F (x + a) = t ∧ quadraticChar F x = t ∧
        b * x ^ 2 + a * b * x + c = 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hxa hx hr
      have hp := hprod_x x hr
      rw [hxa, hx] at hp
      have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
      rw [htt] at hp
      exact hcb1 hp.symm
    rw [hemp, Finset.card_empty]

lemma NI_formula {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u a b : F}
    (hu : inU0MinusF3 u) (ha : a ≠ 0) (hb : b ≠ 0) :
    NI u a b = if quadraticChar F (1 - (u + 1) / (a * b)) = 1 ∧
        quadraticChar F ((u + 1) / (a * b)) = -1 then 1 else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with ⟨_, _, _, hup1, _, _, _, _, _, _, _, _, _, _, _⟩
  have h := card_quad_same_chi hodd_card h3 hneg1 ha hb (mul_ne_zero ha hup1) (Or.inl rfl)
  change NI u a b = _ at h
  have h1 : 1 - a * (u + 1) / (a ^ 2 * b) = 1 - (u + 1) / (a * b) := by
    field_simp [ha, hb]
  have h2 : quadraticChar F (-(a * (u + 1)) / b) = 1 ↔
      quadraticChar F ((u + 1) / (a * b)) = -1 := by
    have heq : -(a * (u + 1)) / b = (-1) * a ^ 2 * ((u + 1) / (a * b)) := by
      field_simp [ha, hb]
    rw [heq, mul_assoc, map_mul, hneg1, chi_sq_mul ha]
    have hne : (u + 1) / (a * b) ≠ 0 := div_ne_zero hup1 (mul_ne_zero ha hb)
    rcases quadraticChar_dichotomy hne with hc | hc <;> rw [hc] <;> simp
  rw [h]
  simp only [h1, h2]

lemma NIV_formula {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u a b : F}
    (hu : inU0MinusF3 u) (ha : a ≠ 0) (hb : b ≠ 0) :
    NIV u a b = if quadraticChar F (1 + (u - 1) / (a * b)) = 1 ∧
        quadraticChar F ((u + 1) / (a * b)) = -1 then 1 else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with ⟨_, _, _, hup1, hum1', _, hprod, _, _, _, _, _, _, _, _⟩
  have hc : -a * (u - 1) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hum1'
  have h := card_quad_same_chi hodd_card h3 hneg1 ha hb hc (Or.inr rfl)
  have hniv : NIV u a b = (Finset.univ.filter (fun x : F =>
      quadraticChar F (x + a) = -1 ∧ quadraticChar F x = -1 ∧
      b * x ^ 2 + a * b * x + (-a * (u - 1)) = 0)).card := by
    unfold NIV
    congr 1; ext x; simp [sub_eq_add_neg, neg_mul]
  rw [hniv, h]
  have h1 : 1 - (-a * (u - 1)) / (a ^ 2 * b) = 1 + (u - 1) / (a * b) := by
    field_simp [ha, hb]; ring
  have h2 : quadraticChar F (-(-a * (u - 1)) / b) = 1 ↔
      quadraticChar F ((u + 1) / (a * b)) = -1 := by
    have heq : -(-a * (u - 1)) / b = a ^ 2 * ((u - 1) / (a * b)) := by
      field_simp [ha, hb]
    rw [heq, chi_sq_mul ha, chi_div, chi_div]
    rcases quadraticChar_dichotomy hup1 with hp1 | hp1 <;>
    rcases quadraticChar_dichotomy hum1' with hm1 | hm1 <;>
    rcases quadraticChar_dichotomy (mul_ne_zero ha hb) with hab | hab <;>
    rw [hp1, hm1] at hprod <;> simp [hp1, hm1, hab] at hprod ⊢
  simp only [h1, h2]

theorem prove_claim_13 : claim_13 := by
  intro n hodd F _ _ _ hcard u a b hu ha hb
  rw [NI_formula hodd hcard hu ha hb, NIV_formula hodd hcard hu ha hb]
  constructor
  · split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
  · split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩

theorem prove_claim_14 : claim_14 := by
  intro n hodd F _ _ _ hcard u a b hu ha hb
  rw [NI_formula hodd hcard hu ha hb, NIV_formula hodd hcard hu ha hb]
  constructor
  · rintro (h | h | ⟨h1, h2⟩) <;> (split_ifs with hc <;> [(rcases hc with ⟨hc1, hc2⟩; omega); rfl])
  · rintro (h | h | ⟨h1, h2⟩) <;> (split_ifs with hc <;> [(rcases hc with ⟨hc1, hc2⟩; omega); rfl])

lemma NIII_eq_flipped {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h3 : (3 : F) = 0) (hneg1 : quadraticChar F (-1) = -1) (u a b : F) :
    NIII u a b = (Finset.univ.filter (fun x : F =>
      quadraticChar F (x + a) = -1 ∧ quadraticChar F x = 1 ∧
      b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0)).card := by
  unfold NIII
  refine Finset.card_bij (fun y _ => -(y + a)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨hya, hy0, heq⟩
    have hc1 : quadraticChar F (-(y + a) + a) = -1 := by
      have he : -(y + a) + a = (-1) * y := by ring
      rw [he, map_mul, hneg1, hy0]; ring
    have hc2 : quadraticChar F (-(y + a)) = 1 := by
      have he : -(y + a) = (-1) * (y + a) := by ring
      rw [he, map_mul, hneg1, hya]; ring
    refine ⟨hc1, hc2, ?_⟩
    linear_combination heq - a * u * h3
  · intro y₁ _ y₂ _ h
    linear_combination -h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hxa, hx0, heq⟩
    refine ⟨-(x + a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by ring⟩
    · have he : -(x + a) + a = (-1) * x := by ring
      rw [he, map_mul, hneg1, hx0]; ring
    · have he : -(x + a) = (-1) * (x + a) := by ring
      rw [he, map_mul, hneg1, hxa]; ring
    · linear_combination heq + a * u * h3

lemma NII_add_NIII_eq_prod {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h3 : (3 : F) = 0) (hneg1 : quadraticChar F (-1) = -1) (u a b : F) :
    NII u a b + NIII u a b = (Finset.univ.filter (fun x : F =>
      b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0 ∧
      quadraticChar F (x * (x + a)) = -1)).card := by
  rw [NIII_eq_flipped h3 hneg1 u a b]
  unfold NII
  set S2 := Finset.univ.filter (fun x : F =>
    quadraticChar F (x + a) = 1 ∧ quadraticChar F x = -1 ∧
    b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0)
  set S3 := Finset.univ.filter (fun x : F =>
    quadraticChar F (x + a) = -1 ∧ quadraticChar F x = 1 ∧
    b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro x hx2 hx3
    simp only [S2, S3, Finset.mem_filter] at hx2 hx3
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, map_mul]
  constructor
  · rintro (⟨h1, h2, hq⟩ | ⟨h1, h2, hq⟩) <;> exact ⟨hq, by rw [h1, h2]; ring⟩
  · rintro ⟨hq, hp⟩
    have hx0 : x ≠ 0 := fun h => by rw [h, quadraticChar_zero, zero_mul] at hp; omega
    have hxa : x + a ≠ 0 := fun h => by rw [h, quadraticChar_zero, mul_zero] at hp; omega
    rcases quadraticChar_dichotomy hxa with ha1 | ha1 <;>
    rcases quadraticChar_dichotomy hx0 with hx1 | hx1
    · rw [ha1, hx1] at hp; omega
    · exact Or.inl ⟨ha1, hx1, hq⟩
    · exact Or.inr ⟨ha1, hx1, hq⟩
    · rw [ha1, hx1] at hp; omega

lemma NII_add_NIII_formula {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u a b : F}
    (hu : inU0MinusF3 u) (ha : a ≠ 0) (hb : b ≠ 0) :
    NII u a b + NIII u a b =
      if quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 1 ∧
         quadraticChar F (-u ^ 2 - a * b - a * b * sqrtChi F (1 - u ^ 2)) = 1 then 2
      else if quadraticChar F (u ^ 2 + a ^ 2 * b ^ 2 - a * b) = 0 ∧
         quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = 1 then 1
      else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h4 : (4 : F) = 1 := by linear_combination h3
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  set Δ := u ^ 2 + a ^ 2 * b ^ 2 - a * b
  set L := -u ^ 2 - a * b - a * b * s
  rw [NII_add_NIII_eq_prod h3 hneg1 u a b]
  have hflt_eq : Finset.univ.filter (fun x : F =>
      b * x ^ 2 + (u + a * b) * x - a * (u - 1) = 0 ∧
      quadraticChar F (x * (x + a)) = -1) =
      Finset.univ.filter (fun x : F =>
      b * x ^ 2 + (u + a * b) * x + (-a * (u - 1)) = 0 ∧
      quadraticChar F (x * (x + a)) = -1) := by
    ext x; simp [sub_eq_add_neg]
  rw [hflt_eq]
  have hdisc : (u + a * b) ^ 2 - 4 * b * (-a * (u - 1)) = Δ := by
    dsimp [Δ]; rw [h4]; linear_combination u * a * b * h3
  have hL_zero : L = 0 → Δ = 0 := by
    intro hl
    have hp : a * b * phiU u = -u ^ 2 := by
      dsimp [L] at hl; unfold phiU; linear_combination -hl
    have hab : a * b = -(1 - s) := by
      have := congrArg (· / phiU u) hp
      rw [mul_div_cancel_right₀ _ hphi0, neg_div, hdiv] at this
      exact this
    dsimp [Δ]
    calc u ^ 2 + a ^ 2 * b ^ 2 - a * b
        = u ^ 2 + (a * b) ^ 2 - a * b := by ring
      _ = u ^ 2 + (-(1 - s)) ^ 2 - (-(1 - s)) := by rw [hab]
      _ = (u ^ 2 + s ^ 2 - 1) + 3 * (1 - s) := by ring
      _ = 0 := by rw [hsq_eq, h3]; ring
  by_cases hD1 : quadraticChar F Δ = 1
  · have hL0 : L ≠ 0 := fun h => by
      have hz := hL_zero h
      rw [hz, quadraticChar_zero] at hD1
      omega
    have hD_cast := hD1
    rw [← hdisc] at hD_cast
    rcases quad_roots_one hodd_card hb (u + a * b) (-a * (u - 1)) hD_cast with
      ⟨x₁, x₂, hne, hsq1, hopp, _, hroots⟩
    set r := 2 * b * x₁ + (u + a * b)
    have hr2 : r ^ 2 = Δ := by dsimp [r]; rw [hsq1, hdisc]
    have hx1_eq : b * x₁ = u + a * b - r := by
      dsimp [r]; linear_combination b * x₁ * h3
    have hx2_eq : b * x₂ = u + a * b + r := by
      have hr_neg : r = -(2 * b * x₂ + (u + a * b)) := by dsimp [r]; exact hopp
      linear_combination b * x₂ * h3 - hr_neg
    set y₁ := b ^ 2 * (x₁ * (x₁ + a))
    set y₂ := b ^ 2 * (x₂ * (x₂ + a))
    have hy1 : y₁ = -u ^ 2 - a * b + u * r := by
      dsimp [y₁]
      calc b ^ 2 * (x₁ * (x₁ + a))
          = (b * x₁) * (b * x₁ + a * b) := by ring
        _ = (u + a * b - r) * (u + 2 * (a * b) - r) := by rw [hx1_eq]; ring
        _ = (u - r + a * b) * (u - r - a * b) := by rw [h2]; ring
        _ = u ^ 2 - 2 * u * r + r ^ 2 - a ^ 2 * b ^ 2 := by ring
        _ = u ^ 2 + u * r + (u ^ 2 + a ^ 2 * b ^ 2 - a * b) - a ^ 2 * b ^ 2 := by rw [h2, hr2]; ring
        _ = -u ^ 2 - a * b + u * r := by linear_combination (u ^ 2) * h3
    have hy2 : y₂ = -u ^ 2 - a * b - u * r := by
      dsimp [y₂]
      calc b ^ 2 * (x₂ * (x₂ + a))
          = (b * x₂) * (b * x₂ + a * b) := by ring
        _ = (u + a * b + r) * (u + 2 * (a * b) + r) := by rw [hx2_eq]; ring
        _ = (u + r + a * b) * (u + r - a * b) := by rw [h2]; ring
        _ = u ^ 2 + 2 * u * r + r ^ 2 - a ^ 2 * b ^ 2 := by ring
        _ = u ^ 2 - u * r + (u ^ 2 + a ^ 2 * b ^ 2 - a * b) - a ^ 2 * b ^ 2 := by rw [h2, hr2]; ring
        _ = -u ^ 2 - a * b - u * r := by linear_combination (u ^ 2) * h3
    have hy_prod : y₁ * y₂ = (a * b * s) ^ 2 := by
      rw [hy1, hy2]
      dsimp [Δ] at hr2
      calc (-u ^ 2 - a * b + u * r) * (-u ^ 2 - a * b - u * r)
          = (-u ^ 2 - a * b) ^ 2 - u ^ 2 * r ^ 2 := by ring
        _ = u ^ 4 + 2 * u ^ 2 * a * b + a ^ 2 * b ^ 2 - u ^ 2 * (u ^ 2 + a ^ 2 * b ^ 2 - a * b) := by rw [hr2]; ring
        _ = a ^ 2 * b ^ 2 * (1 - u ^ 2) + 3 * (u ^ 2 * a * b) := by ring
        _ = (a * b * s) ^ 2 := by rw [h3, ← hsq_eq]; ring
    have hy1_ne : y₁ ≠ 0 := fun h => by
      rw [h, zero_mul] at hy_prod
      exact mul_ne_zero (mul_ne_zero ha hb) hs0 (eq_zero_of_pow_eq_zero hy_prod.symm)
    have hsq_id : (y₁ - a * b * s) ^ 2 = (-1) * y₁ * L := by
      have hsum_y : y₁ + y₂ = u ^ 2 + a * b := by
        rw [hy1, hy2]
        linear_combination -(u ^ 2 + a * b) * h3
      calc (y₁ - a * b * s) ^ 2
          = y₁ ^ 2 - 2 * a * b * s * y₁ + (a * b * s) ^ 2 := by ring
        _ = y₁ ^ 2 + a * b * s * y₁ + y₁ * y₂ := by rw [h2, hy_prod]; ring
        _ = y₁ * (y₁ + y₂ + a * b * s) := by ring
        _ = y₁ * (u ^ 2 + a * b + a * b * s) := by rw [hsum_y]
        _ = (-1) * y₁ * L := by dsimp [L]; ring
    have hchi_y1 : quadraticChar F y₁ = -quadraticChar F L := by
      have hne0 : (-1) * y₁ * L ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hy1_ne) hL0
      have hsq_ne : y₁ - a * b * s ≠ 0 := fun h => by
        rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq_id; exact hne0 hsq_id.symm
      have h1 := congrArg (quadraticChar F) hsq_id
      rw [quadraticChar_sq_one' hsq_ne, mul_assoc (-1 : F), map_mul, hneg1, map_mul] at h1
      rcases quadraticChar_dichotomy hy1_ne with hc1 | hc1 <;>
      rcases quadraticChar_dichotomy hL0 with hc2 | hc2 <;>
      rw [hc1, hc2] at h1 ⊢ <;> omega
    have hchi_y2 : quadraticChar F y₂ = quadraticChar F y₁ := by
      have h1 := congrArg (quadraticChar F) hy_prod
      rw [map_mul, quadraticChar_sq_one' (mul_ne_zero (mul_ne_zero ha hb) hs0)] at h1
      have hy2_ne : y₂ ≠ 0 := fun h => by rw [h, mul_zero] at hy_prod; exact mul_ne_zero (mul_ne_zero ha hb) hs0 (eq_zero_of_pow_eq_zero hy_prod.symm)
      rcases quadraticChar_dichotomy hy1_ne with hc1 | hc1 <;>
      rcases quadraticChar_dichotomy hy2_ne with hc2 | hc2 <;>
      rw [hc1, hc2] at h1 ⊢ <;> omega
    have hchi_x1 : quadraticChar F (x₁ * (x₁ + a)) = -quadraticChar F L := by
      have h1 : quadraticChar F y₁ = quadraticChar F (x₁ * (x₁ + a)) := chi_sq_mul hb _
      rw [← h1, hchi_y1]
    have hchi_x2 : quadraticChar F (x₂ * (x₂ + a)) = -quadraticChar F L := by
      have h1 : quadraticChar F y₂ = quadraticChar F (x₂ * (x₂ + a)) := chi_sq_mul hb _
      rw [← h1, hchi_y2, hchi_y1]
    by_cases hL1 : quadraticChar F L = 1
    · rw [if_pos ⟨hD1, hL1⟩]
      have hflt : Finset.univ.filter (fun x : F =>
          b * x ^ 2 + (u + a * b) * x + (-a * (u - 1)) = 0 ∧
          quadraticChar F (x * (x + a)) = -1) = {x₁, x₂} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, _⟩; exact (hroots x).mp hr
        · rintro (hx | hx) <;> subst x
          · exact ⟨(hroots x₁).mpr (Or.inl rfl), by rw [hchi_x1, hL1]⟩
          · exact ⟨(hroots x₂).mpr (Or.inr rfl), by rw [hchi_x2, hL1]⟩
      rw [hflt, Finset.card_pair hne]
    · rw [if_neg (fun h => hL1 h.2), if_neg (fun h => by rw [h.1] at hD1; omega)]
      have hLm1 : quadraticChar F L = -1 := by
        rcases quadraticChar_dichotomy hL0 with hc | hc
        · exact False.elim (hL1 hc)
        · exact hc
      have hemp : Finset.univ.filter (fun x : F =>
          b * x ^ 2 + (u + a * b) * x + (-a * (u - 1)) = 0 ∧
          quadraticChar F (x * (x + a)) = -1) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hr hp
        rcases (hroots x).mp hr with hx | hx <;> subst x
        · rw [hchi_x1, hLm1] at hp; omega
        · rw [hchi_x2, hLm1] at hp; omega
      rw [hemp, Finset.card_empty]
  · rw [if_neg (fun h => hD1 h.1)]
    by_cases hD0 : quadraticChar F Δ = 0
    · have hDz : Δ = 0 := quadraticChar_eq_zero_iff.mp hD0
      have hdisc0 : (u + a * b) ^ 2 - 4 * b * (-a * (u - 1)) = 0 := by rw [hdisc, hDz]
      set x₀ := -(u + a * b) / (2 * b)
      have hx0_eq : x₀ = (u + a * b) / b := by
        dsimp [x₀]; rw [h2]; ring
      have hx0_prod : x₀ * (x₀ + a) = (-1) * ((a ^ 2 * b ^ 2 - u ^ 2) / b ^ 2) := by
        rw [hx0_eq]
        have h2ab : 2 * (a * b) = -(a * b) := by rw [h2]; ring
        field_simp [hb]
        calc (u + a * b) * (u + a * b + a * b)
            = (u + a * b) * (u + 2 * (a * b)) := by ring
          _ = (u + a * b) * (u - a * b) := by rw [h2ab]; ring
          _ = -(a ^ 2 * b ^ 2 - u ^ 2) := by ring
      have hchi_x0 : quadraticChar F (x₀ * (x₀ + a)) = -quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) := by
        rw [hx0_prod, map_mul, hneg1, chi_div, quadraticChar_sq_one' hb]
        ring
      by_cases hzu1 : quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = 1
      · rw [if_pos ⟨hD0, hzu1⟩]
        have hflt : Finset.univ.filter (fun x : F =>
            b * x ^ 2 + (u + a * b) * x + (-a * (u - 1)) = 0 ∧
            quadraticChar F (x * (x + a)) = -1) = {x₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [quad_roots_zero hodd_card hb (u + a * b) (-a * (u - 1)) hdisc0 x]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro hx; subst x; exact ⟨rfl, by rw [hchi_x0, hzu1]⟩
        rw [hflt, Finset.card_singleton]
      · rw [if_neg (fun h => hzu1 h.2)]
        have hzu_ne : a ^ 2 * b ^ 2 - u ^ 2 ≠ 0 := by
          intro h
          have hab2 : a ^ 2 * b ^ 2 = u ^ 2 := sub_eq_zero.mp h
          have hab_eq : a * b = -u ^ 2 := by
            have h1 : Δ = 0 := hDz
            dsimp [Δ] at h1
            rw [hab2] at h1
            linear_combination -h1 + u ^ 2 * h3
          have hu4 : u ^ 4 = u ^ 2 := by
            calc u ^ 4 = (-u ^ 2) ^ 2 := by ring
              _ = (a * b) ^ 2 := by rw [hab_eq]
              _ = a ^ 2 * b ^ 2 := by ring
              _ = u ^ 2 := hab2
          have hu2 : u ^ 2 = 1 := by
            have h1 : u ^ 2 * (u ^ 2 - 1) = 0 := by linear_combination hu4
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hu0))
          have hu_pm : (u - 1) * (u + 1) = 0 := by linear_combination hu2
          rcases mul_eq_zero.mp hu_pm with h1 | h1
          · exact hum1' h1
          · exact hup1 h1
        have hzum1 : quadraticChar F (a ^ 2 * b ^ 2 - u ^ 2) = -1 := by
          rcases quadraticChar_dichotomy hzu_ne with hc | hc
          · exact False.elim (hzu1 hc)
          · exact hc
        have hemp : Finset.univ.filter (fun x : F =>
            b * x ^ 2 + (u + a * b) * x + (-a * (u - 1)) = 0 ∧
            quadraticChar F (x * (x + a)) = -1) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
          rw [quad_roots_zero hodd_card hb (u + a * b) (-a * (u - 1)) hdisc0 x]
          rintro hx hp; subst x
          rw [hchi_x0, hzum1] at hp
          omega
        rw [hemp, Finset.card_empty]
    · rw [if_neg (fun h => hD0 h.1)]
      have hD_ne : Δ ≠ 0 := fun h => hD0 (by rw [h, quadraticChar_zero])
      have hDm1 : quadraticChar F Δ = -1 := by
        rcases quadraticChar_dichotomy hD_ne with hc | hc
        · exact False.elim (hD1 hc)
        · exact hc
      rw [← hdisc] at hDm1
      have hemp : Finset.univ.filter (fun x : F =>
          b * x ^ 2 + (u + a * b) * x + (-a * (u - 1)) = 0 ∧
          quadraticChar F (x * (x + a)) = -1) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hr _
        exact quad_roots_neg_one hodd_card hb (u + a * b) (-a * (u - 1)) hDm1 x hr
      rw [hemp, Finset.card_empty]

theorem prove_claim_15 : claim_15 := by
  intro n hodd F _ _ _ hcard u a b hu ha hb
  rw [NII_add_NIII_formula hodd hcard hu ha hb]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 (by decide), fun h1' => absurd h1' h1⟩
  · exact ⟨fun h0 => absurd h0 (by decide), fun h1' => absurd h1' h1⟩

theorem prove_claim_16 : claim_16 := by
  intro n hodd F _ _ _ hcard u a b hu ha hb
  rw [NII_add_NIII_formula hodd hcard hu ha hb]
  split_ifs with h1 h2
  · exact ⟨fun h0 => absurd h0 (by decide), fun h2' => by have := h1.1; have := h2'.1; omega⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 (by decide), fun h2' => absurd h2' h2⟩

theorem prove_claim_17 : claim_17 := by
  intro n hodd F _ _ _ hcard u a b hu ha hb hcond
  rw [NII_add_NIII_formula hodd hcard hu ha hb]
  rcases hcond with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  (split_ifs with c1 c2 <;>
  [(rcases c1 with ⟨a1, a2⟩; omega); (rcases c2 with ⟨b1, b2⟩; omega); rfl])

noncomputable def deltaZ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u z : F) : ℕ :=
  if z = 0 then 0 else
    (if z = 1 + u ∨ z = 1 - u then 1 else 0) +
    (if quadraticChar F (1 - (u + 1) / z) = 1 ∧ quadraticChar F ((u + 1) / z) = -1 then 1 else 0) +
    (if quadraticChar F (1 + (u - 1) / z) = 1 ∧ quadraticChar F ((u + 1) / z) = -1 then 1 else 0) +
    (if quadraticChar F (u ^ 2 + z ^ 2 - z) = 1 ∧
        quadraticChar F (-u ^ 2 - z - z * sqrtChi F (1 - u ^ 2)) = 1 then 2
     else if quadraticChar F (u ^ 2 + z ^ 2 - z) = 0 ∧
        quadraticChar F (z ^ 2 - u ^ 2) = 1 then 1 else 0)

lemma deltaNH_eq_deltaZ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u a : F}
    (hu : inU0MinusF3 u) (ha : a ≠ 0) (b : F) :
    deltaNH n u a b = deltaZ u (a * b) := by
  have hn3 := three_le_of_inU0MinusF3 hodd hcard hu
  have hn : 0 < n := lt_of_lt_of_le (by decide) hn3
  rcases u_props hodd hcard hu with ⟨hu0, hu1, hum1, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [deltaNH_eq_N1_add_N2, N2_count_eq_sum_cases hn hcard]
  by_cases hb : b = 0
  · subst hb
    rw [mul_zero, deltaZ, if_pos rfl]
    have hc24 := prove_claim_24 n hn3 hodd hcard u a ha
    have hN2 : N2_count n u a 0 = 0 := hc24.2.2 ⟨hu.1, hu1, hum1⟩
    rw [N2_count_eq_sum_cases hn hcard u a 0] at hN2
    have hN1 : N1_count n u a 0 = 0 := by
      rw [hc24.1 0, if_neg (fun h => hu0 h.2), if_neg]
      rintro ⟨_, h | h⟩
      · have h1 : u * (quadraticChar F a : F) = -1 := by
          have := congrArg (a * ·) h
          simp only [mul_zero, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
          linear_combination -this
        rcases quadraticChar_dichotomy ha with hca | hca <;> rw [hca] at h1
        · exact hum1 (by simpa using h1)
        · exact hu1 (by simp only [Int.cast_neg, Int.cast_one] at h1; linear_combination -h1)
      · have h1 : u * (quadraticChar F a : F) = 1 := by
          have := congrArg (a * ·) h
          simp only [mul_zero, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
          linear_combination this
        rcases quadraticChar_dichotomy ha with hca | hca <;> rw [hca] at h1
        · exact hu1 (by simpa using h1)
        · exact hum1 (by simp only [Int.cast_neg, Int.cast_one] at h1; linear_combination -h1)
    omega
  · have hab : a * b ≠ 0 := mul_ne_zero ha hb
    rw [deltaZ, if_neg hab]
    have hc24 := prove_claim_24 n hn3 hodd hcard u a ha
    have hN1 : N1_count n u a b = if a * b = 1 + u ∨ a * b = 1 - u then 1 else 0 := by
      rw [hc24.1 b, if_neg (fun h => hu0 h.2)]
      have heq : (u ≠ 0 ∧ (b = a⁻¹ * (1 + u * (quadraticChar F a : F)) ∨
          b = a⁻¹ * (1 - u * (quadraticChar F a : F)))) ↔ (a * b = 1 + u ∨ a * b = 1 - u) := by
        constructor
        · rintro ⟨_, h | h⟩ <;>
          have := congrArg (a * ·) h <;>
          simp only [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this <;>
          rcases quadraticChar_dichotomy ha with hca | hca <;> rw [hca] at this <;>
          simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg] at this
          · exact Or.inl this
          · exact Or.inr (by linear_combination this)
          · exact Or.inr this
          · exact Or.inl (by linear_combination this)
        · intro h
          refine ⟨hu0, ?_⟩
          rcases quadraticChar_dichotomy ha with hca | hca <;> rw [hca] <;>
          simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg]
          · rcases h with h | h <;> [left; right] <;>
            exact eq_inv_mul_iff_mul_eq₀ ha |>.mpr h
          · rcases h with h | h <;> [right; left] <;>
            exact eq_inv_mul_iff_mul_eq₀ ha |>.mpr (by linear_combination h)
      by_cases hp : a * b = 1 + u ∨ a * b = 1 - u
      · rw [if_pos (heq.mpr hp), if_pos hp]
      · rw [if_neg (fun h => hp (heq.mp h)), if_neg hp]
    rw [show NI u a b + NII u a b + NIII u a b + NIV u a b =
        NI u a b + (NII u a b + NIII u a b) + NIV u a b by ring]
    rw [hN1, NI_formula hodd hcard hu ha hb, NIV_formula hodd hcard hu ha hb,
        NII_add_NIII_formula hodd hcard hu ha hb]
    have hsq : u ^ 2 + a ^ 2 * b ^ 2 - a * b = u ^ 2 + (a * b) ^ 2 - a * b := by ring
    have hsq2 : a ^ 2 * b ^ 2 - u ^ 2 = (a * b) ^ 2 - u ^ 2 := by ring
    rw [hsq, hsq2]
    omega

lemma partA_cases (c1 c2 c3 : ℤ) (hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = -1)
    (hc2 : c2 = 1 ∨ c2 = -1) (hc3 : c3 = 0 ∨ c3 = 1 ∨ c3 = -1)
    (h13 : (c1 = 0 ∨ c3 = 0) → c2 = 1) :
    let A : ℕ := (if c1 = 0 ∨ c3 = 0 then 1 else 0) +
      (if c1 = 1 ∧ c2 = -1 then 1 else 0) + (if c3 = 1 ∧ c2 = -1 then 1 else 0)
    A ≤ 2 ∧
    (A = 2 ↔ c1 = 1 ∧ c2 = -1 ∧ c3 = 1) ∧
    (A = 1 ↔ (c1 = 0 ∨ c3 = 0) ∨ (c1 = 1 ∧ c2 = -1 ∧ c3 = -1) ∨ (c1 = -1 ∧ c2 = -1 ∧ c3 = 1)) ∧
    (A = 0 ↔ (c1 = -1 ∧ c3 = -1) ∨ (c1 = -1 ∧ c3 = 1 ∧ c2 = 1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 1)) := by
  rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl <;> simp_all

lemma partB_cases (c4 c5 c6 : ℤ) (hc4 : c4 = 0 ∨ c4 = 1 ∨ c4 = -1)
    (hc5 : c5 = 0 ∨ c5 = 1 ∨ c5 = -1) (hc6 : c6 = 0 ∨ c6 = 1 ∨ c6 = -1)
    (h41 : c4 = 1 → c5 ≠ 0) (h40 : c4 = 0 → c6 ≠ 0) :
    let B : ℕ := if c4 = 1 ∧ c5 = 1 then 2 else if c4 = 0 ∧ c6 = 1 then 1 else 0
    B ≤ 2 ∧
    (B = 2 ↔ c4 = 1 ∧ c5 = 1) ∧
    (B = 1 ↔ c4 = 0 ∧ c6 = 1) ∧
    (B = 0 ↔ c4 = -1 ∨ (c4 = 1 ∧ c5 = -1) ∨ (c4 = 0 ∧ c6 = -1)) := by
  rcases hc4 with rfl | rfl | rfl <;> rcases hc5 with rfl | rfl | rfl <;> rcases hc6 with rfl | rfl | rfl <;> simp_all

lemma dval_table (c1 c2 c3 c4 c5 c6 : ℤ) (p1 p3 : Prop)
    (hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1) (hc3 : c3 = 0 ∨ c3 = 1 ∨ c3 = -1)
    (hc4 : c4 = 0 ∨ c4 = 1 ∨ c4 = -1) (hc5 : c5 = 0 ∨ c5 = 1 ∨ c5 = -1) (hc6 : c6 = 0 ∨ c6 = 1 ∨ c6 = -1)
    (hp1 : p1 ↔ c1 = 0) (hp3 : p3 ↔ c3 = 0)
    (h13_2 : (c1 = 0 ∨ c3 = 0) → c2 = 1)
    (h13_4 : (c1 = 0 ∨ c3 = 0) → c4 ≠ 0)
    (h40 : c4 = 0 → c2 = 1 ∧ c1 ≠ 0 ∧ c3 ≠ 0 ∧ c6 ≠ 0)
    (h41 : c4 = 1 → c5 ≠ 0) :
    let d : ℕ := (if c1 = 0 ∨ c3 = 0 then 1 else 0) + (if c1 = 1 ∧ c2 = -1 then 1 else 0) +
      (if c3 = 1 ∧ c2 = -1 then 1 else 0) + (if c4 = 1 ∧ c5 = 1 then 2 else if c4 = 0 ∧ c6 = 1 then 1 else 0)
    d ≤ 4 ∧
    (d = 4 ↔ c2 = -1 ∧ c1 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1) ∧
    (d = 3 ↔ ((p1 ∨ p3) ∧ c4 = 1 ∧ c5 = 1) ∨ (c1 = 1 ∧ c2 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = -1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1)) ∧
    (d = 2 ↔ (c1 = 1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = -1) ∨ (c1 = 1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = -1) ∨
      (c1 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = 1) ∨ (c1 = -1 ∧ c3 = 1 ∧ c2 = 1 ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = 1) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1)) ∧
    (d = 1 ↔ ((p1 ∨ p3) ∧ c4 = -1) ∨ ((p1 ∨ p3) ∧ c4 = 1 ∧ c5 = -1) ∨ (c4 = 0 ∧ c6 = 1) ∨
      (c1 = 1 ∧ c2 = -1 ∧ c3 = -1 ∧ c4 = -1) ∨ (c1 = -1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = -1) ∨
      (c1 = 1 ∧ c2 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = -1) ∨ (c1 = -1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = -1)) ∧
    (d = 0 ↔ (c4 = 0 ∧ c6 = -1) ∨ (c1 = -1 ∧ c3 = -1 ∧ c4 = -1) ∨ (c1 = -1 ∧ c3 = 1 ∧ c2 = 1 ∧ c4 = -1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1 ∧ c4 = -1) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = -1) ∨
      (c1 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = -1) ∨ (c1 = -1 ∧ c3 = 1 ∧ c2 = 1 ∧ c4 = 1 ∧ c5 = -1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = -1) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = -1)) := by
  rcases partA_cases c1 c2 c3 hc1 hc2 hc3 h13_2 with ⟨hAle, hA2, hA1, hA0⟩
  rcases partB_cases c4 c5 c6 hc4 hc5 hc6 h41 (fun h => (h40 h).2.2.2) with ⟨hBle, hB2, hB1, hB0⟩
  dsimp only; rw [hp1, hp3]
  set A : ℕ := (if c1 = 0 ∨ c3 = 0 then 1 else 0) + (if c1 = 1 ∧ c2 = -1 then 1 else 0) + (if c3 = 1 ∧ c2 = -1 then 1 else 0)
  set B : ℕ := if c4 = 1 ∧ c5 = 1 then 2 else if c4 = 0 ∧ c6 = 1 then 1 else 0
  have hc4_A : c4 = 0 → A = 0 := by
    intro h; rcases h40 h with ⟨hc20, hc10, hc30, _⟩; rw [hA0]
    rcases hc1 with rfl | rfl | rfl <;> rcases hc3 with rfl | rfl | rfl <;> simp_all
  have hA_c4 : c4 = 0 → A ≠ 1 ∧ A ≠ 2 := fun h => by have := hc4_A h; omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h
    · have hAeq : A = 2 := by omega
      have hBeq : B = 2 := by omega
      have ha := hA2.mp hAeq; have hb := hB2.mp hBeq
      exact ⟨ha.2.1, ha.1, ha.2.2, hb.1, hb.2⟩
    · have ha : A = 2 := hA2.mpr ⟨h.2.1, h.1, h.2.2.1⟩
      have hb : B = 2 := hB2.mpr ⟨h.2.2.2.1, h.2.2.2.2⟩
      omega
  · constructor <;> intro h
    · have : (A = 1 ∧ B = 2) ∨ (A = 2 ∧ B = 1) := by omega
      rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' := hA1.mp ha; have hb' := hB2.mp hb
        rcases ha' with h13 | h12 | h32
        · exact Or.inl ⟨h13, hb'⟩
        · exact Or.inr (Or.inl ⟨h12.1, h12.2.1, h12.2.2, hb'.1, hb'.2⟩)
        · exact Or.inr (Or.inr ⟨h32.1, h32.2.1, h32.2.2, hb'.1, hb'.2⟩)
      · exfalso; exact (hA_c4 (hB1.mp hb).1).2 ha
    · rcases h with ⟨h13, hc41, hc51⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · have ha : A = 1 := hA1.mpr (Or.inl h13); have hb : B = 2 := hB2.mpr ⟨hc41, hc51⟩; omega
      · have ha : A = 1 := hA1.mpr (Or.inr (Or.inl ⟨h1, h2, h3⟩)); have hb : B = 2 := hB2.mpr ⟨h4, h5⟩; omega
      · have ha : A = 1 := hA1.mpr (Or.inr (Or.inr ⟨h1, h2, h3⟩)); have hb : B = 2 := hB2.mpr ⟨h4, h5⟩; omega
  · constructor <;> intro h
    · have : (A = 2 ∧ B = 0) ∨ (A = 0 ∧ B = 2) ∨ (A = 1 ∧ B = 1) := by omega
      rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' := hA2.mp ha; have hb' := hB0.mp hb
        rcases hb' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl ⟨ha'.1, ha'.2.1, ha'.2.2, rfl⟩
        · exact Or.inr (Or.inl ⟨ha'.1, ha'.2.1, ha'.2.2, rfl, rfl⟩)
        · exfalso; exact (hA_c4 rfl).2 ha
      · have ha' := hA0.mp ha; have hb' := hB2.mp hb
        rcases ha' with ⟨h1, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, hb'.1, hb'.2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, h2, hb'.1, hb'.2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, hb'.1, hb'.2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hb'.1, hb'.2⟩))))
      · exfalso; exact (hA_c4 (hB1.mp hb).1).1 ha
    · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h3, h4, h5⟩ | ⟨h1, h3, h2, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · have ha : A = 2 := hA2.mpr ⟨h1, h2, h3⟩; have hb : B = 0 := hB0.mpr (Or.inl h4); omega
      · have ha : A = 2 := hA2.mpr ⟨h1, h2, h3⟩; have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨h4, h5⟩)); omega
      · have ha : A = 0 := hA0.mpr (Or.inl ⟨h1, h3⟩); have hb : B = 2 := hB2.mpr ⟨h4, h5⟩; omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inl ⟨h1, h3, h2⟩)); have hb : B = 2 := hB2.mpr ⟨h4, h5⟩; omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))); have hb : B = 2 := hB2.mpr ⟨h4, h5⟩; omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))); have hb : B = 2 := hB2.mpr ⟨h4, h5⟩; omega
  · constructor <;> intro h
    · have : (A = 1 ∧ B = 0) ∨ (A = 0 ∧ B = 1) := by omega
      rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' := hA1.mp ha; have hb' := hB0.mp hb
        rcases ha' with h13 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hb' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl ⟨h13, rfl⟩
        · exact Or.inr (Or.inl ⟨h13, rfl, rfl⟩)
        · exfalso; exact h13_4 h13 rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, rfl⟩)))))
        · exfalso; exact (hA_c4 rfl).1 ha
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, rfl, rfl⟩)))))
        · exfalso; exact (hA_c4 rfl).1 ha
      · exact Or.inr (Or.inr (Or.inl (hB1.mp hb)))
    · rcases h with ⟨h13, rfl⟩ | ⟨h13, rfl, rfl⟩ | ⟨rfl, hc61⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩
      · have ha : A = 1 := hA1.mpr (Or.inl h13); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 1 := hA1.mpr (Or.inl h13); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
      · have ha : A = 0 := hc4_A rfl; have hb : B = 1 := hB1.mpr ⟨rfl, hc61⟩; omega
      · have ha : A = 1 := hA1.mpr (Or.inr (Or.inl ⟨h1, h2, h3⟩)); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 1 := hA1.mpr (Or.inr (Or.inr ⟨h1, h2, h3⟩)); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 1 := hA1.mpr (Or.inr (Or.inl ⟨h1, h2, h3⟩)); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
      · have ha : A = 1 := hA1.mpr (Or.inr (Or.inr ⟨h1, h2, h3⟩)); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
  · constructor <;> intro h
    · have ha : A = 0 := by omega
      have hb : B = 0 := by omega
      have ha' := hA0.mp ha; have hb' := hB0.mp hb
      rcases hb' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hc6m1⟩
      · rcases ha' with ⟨h1, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inl ⟨h1, h3, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h2, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩))))
      · rcases ha' with ⟨h1, h3⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, h2, rfl, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, rfl⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, rfl, rfl⟩)))))))
      · exact Or.inl ⟨rfl, hc6m1⟩
    · rcases h with ⟨rfl, hc6m1⟩ | ⟨h1, h3, rfl⟩ | ⟨h1, h3, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h3, rfl, rfl⟩ | ⟨h1, h3, h2, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩
      · have ha : A = 0 := hc4_A rfl; have hb : B = 0 := hB0.mpr (Or.inr (Or.inr ⟨rfl, hc6m1⟩)); omega
      · have ha : A = 0 := hA0.mpr (Or.inl ⟨h1, h3⟩); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inl ⟨h1, h3, h2⟩)); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))); have hb : B = 0 := hB0.mpr (Or.inl rfl); omega
      · have ha : A = 0 := hA0.mpr (Or.inl ⟨h1, h3⟩); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inl ⟨h1, h3, h2⟩)); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
      · have ha : A = 0 := hA0.mpr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))); have hb : B = 0 := hB0.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega

lemma chi_trichotomy {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x = 0 ∨ quadraticChar F x = 1 ∨ quadraticChar F x = -1 := by
  by_cases hx : x = 0
  · left; simp [hx]
  · right; exact quadraticChar_dichotomy hx

lemma deltaZ_spec {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u z : F}
    (hu : inU0MinusF3 u) (hz : z ≠ 0) :
    let c1 := quadraticChar F (1 - (u + 1) / z)
    let c2 := quadraticChar F ((u + 1) / z)
    let c3 := quadraticChar F (1 + (u - 1) / z)
    let c4 := quadraticChar F (u ^ 2 + z ^ 2 - z)
    let c5 := quadraticChar F (-u ^ 2 - z - z * sqrtChi F (1 - u ^ 2))
    let c6 := quadraticChar F (z ^ 2 - u ^ 2)
    deltaZ u z ≤ 4 ∧
    (deltaZ u z = 4 ↔ c2 = -1 ∧ c1 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1) ∧
    (deltaZ u z = 3 ↔ ((z = 1 + u ∨ z = 1 - u) ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = 1 ∧ c2 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = -1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1)) ∧
    (deltaZ u z = 2 ↔ (c1 = 1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = -1) ∨
      (c1 = 1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = -1) ∨
      (c1 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = -1 ∧ c3 = 1 ∧ c2 = 1 ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = 1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1)) ∧
    (deltaZ u z = 1 ↔ ((z = 1 + u ∨ z = 1 - u) ∧ c4 = -1) ∨
      ((z = 1 + u ∨ z = 1 - u) ∧ c4 = 1 ∧ c5 = -1) ∨
      (c4 = 0 ∧ c6 = 1) ∨
      (c1 = 1 ∧ c2 = -1 ∧ c3 = -1 ∧ c4 = -1) ∨
      (c1 = -1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = -1) ∨
      (c1 = 1 ∧ c2 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = -1) ∨
      (c1 = -1 ∧ c2 = -1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = -1)) ∧
    (deltaZ u z = 0 ↔ (c4 = 0 ∧ c6 = -1) ∨
      (c1 = -1 ∧ c3 = -1 ∧ c4 = -1) ∨ (c1 = -1 ∧ c3 = 1 ∧ c2 = 1 ∧ c4 = -1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1 ∧ c4 = -1) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = -1) ∨
      (c1 = -1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = -1) ∨ (c1 = -1 ∧ c3 = 1 ∧ c2 = 1 ∧ c4 = 1 ∧ c5 = -1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = -1 ∧ c4 = 1 ∧ c5 = -1) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = -1)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  set c1 := quadraticChar F (1 - (u + 1) / z)
  set c2 := quadraticChar F ((u + 1) / z)
  set c3 := quadraticChar F (1 + (u - 1) / z)
  set c4 := quadraticChar F (u ^ 2 + z ^ 2 - z)
  set c5 := quadraticChar F (-u ^ 2 - z - z * s)
  set c6 := quadraticChar F (z ^ 2 - u ^ 2)
  have hp1 : z = 1 + u ↔ c1 = 0 := by
    dsimp [c1]; rw [quadraticChar_eq_zero_iff]; field_simp [hz]
    constructor <;> intro h <;> linear_combination h
  have hp3 : z = 1 - u ↔ c3 = 0 := by
    dsimp [c3]; rw [quadraticChar_eq_zero_iff]; field_simp [hz]
    constructor <;> intro h <;> linear_combination h
  have h13_2 : (c1 = 0 ∨ c3 = 0) → c2 = 1 := by
    rintro (h | h)
    · have hz1 : z = 1 + u := hp1.mpr h
      dsimp [c2]; rw [hz1, add_comm 1 u, div_self hup1, MulChar.map_one]
    · have hz1 : z = 1 - u := hp3.mpr h
      have heq : (u + 1) / (1 - u) = ((-1) * (u + 1)) / (u - 1) := by
        rw [show (1 : F) - u = -(u - 1) by ring, div_neg]; ring
      dsimp [c2]; rw [hz1, heq, chi_div, map_mul, hneg1]
      rcases quadraticChar_dichotomy hup1 with ha | ha <;>
      rcases quadraticChar_dichotomy hum1' with hb | hb <;>
      rw [ha, hb] at hprod ⊢ <;> omega
  have h13_4 : (c1 = 0 ∨ c3 = 0) → c4 ≠ 0 := by
    rintro (h | h) hc
    · have hz1 : z = 1 + u := hp1.mpr h
      have hdz : u ^ 2 + z ^ 2 - z = 0 := quadraticChar_eq_zero_iff.mp hc
      rw [hz1] at hdz
      have hfac : u * (1 - u) = 0 := by linear_combination hdz - u ^ 2 * h3
      exact (mul_eq_zero.mp hfac).elim hu0 (fun h0 => hum1' (by linear_combination -h0))
    · have hz1 : z = 1 - u := hp3.mpr h
      have hdz : u ^ 2 + z ^ 2 - z = 0 := quadraticChar_eq_zero_iff.mp hc
      rw [hz1] at hdz
      have hfac : -(u * (u + 1)) = 0 := by linear_combination hdz - u ^ 2 * h3
      exact (mul_eq_zero.mp (neg_eq_zero.mp hfac)).elim hu0 hup1
  have h40 : c4 = 0 → c2 = 1 ∧ c1 ≠ 0 ∧ c3 ≠ 0 ∧ c6 ≠ 0 := by
    intro hc40
    have hc1n : c1 ≠ 0 := fun h => h13_4 (Or.inl h) hc40
    have hc3n : c3 ≠ 0 := fun h => h13_4 (Or.inr h) hc40
    have hdz : u ^ 2 + z ^ 2 - z = 0 := quadraticChar_eq_zero_iff.mp hc40
    have hc6n : c6 ≠ 0 := by
      intro h
      have hz2 : z ^ 2 - u ^ 2 = 0 := quadraticChar_eq_zero_iff.mp h
      have hz_eq : z = -u ^ 2 := by linear_combination -hdz + hz2 + u ^ 2 * h3
      have hu4 : u ^ 4 = u ^ 2 := by
        calc u ^ 4 = (-u ^ 2) ^ 2 := by ring
          _ = z ^ 2 := by rw [hz_eq]
          _ = u ^ 2 := sub_eq_zero.mp hz2
      have hu2 : u ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hu4 : u ^ 2 * (u ^ 2 - 1) = 0)).resolve_left (pow_ne_zero 2 hu0))
      have hpm : (u - 1) * (u + 1) = 0 := by linear_combination hu2
      rcases mul_eq_zero.mp hpm with h1 | h1
      · exact hum1' h1
      · exact hup1 h1
    have hsqz : (z + 1) ^ 2 = s ^ 2 := by
      rw [hsq_eq]
      linear_combination hdz + z * h3
    have hc2_1 : c2 = 1 := by
      dsimp [c2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqz with hzp | hzm
      · have hz_eq : z = -(u ^ 2 / phiU u) := by
          rw [hdiv]; linear_combination hzp
        have heq : (u + 1) / z = ((-1) * ((u + 1) * phiU u)) / u ^ 2 := by
          rw [hz_eq]; field_simp [hu0, hphi0]
        rw [heq, chi_div, map_mul, hneg1, hchiprod, quadraticChar_sq_one' hu0]; ring
      · have hz_eq : z = -phiU u := by
          unfold phiU; linear_combination hzm
        have heq : (u + 1) / (-phiU u) = ((-1) * ((u + 1) * phiU u)) / phiU u ^ 2 := by
          field_simp [hphi0]
        rw [hz_eq, heq, chi_div, map_mul, hneg1, hchiprod, quadraticChar_sq_one' hphi0]; ring
    exact ⟨hc2_1, hc1n, hc3n, hc6n⟩
  have h41 : c4 = 1 → c5 ≠ 0 := by
    intro hc41 hc50
    have hl : -u ^ 2 - z - z * s = 0 := quadraticChar_eq_zero_iff.mp hc50
    have hp : z * phiU u = -u ^ 2 := by unfold phiU; linear_combination -hl
    have hzb : z = -(1 - s) := by
      have := congrArg (· / phiU u) hp
      rw [mul_div_cancel_right₀ _ hphi0, neg_div, hdiv] at this
      exact this
    have hdz : u ^ 2 + z ^ 2 - z = 0 := by
      rw [hzb]
      calc u ^ 2 + (-(1 - s)) ^ 2 - (-(1 - s))
          = (u ^ 2 + s ^ 2 - 1) + 3 * (1 - s) := by ring
        _ = 0 := by rw [hsq_eq, h3]; ring
    dsimp [c4] at hc41
    rw [hdz, quadraticChar_zero] at hc41
    omega
  have htab := dval_table c1 c2 c3 c4 c5 c6 (z = 1 + u) (z = 1 - u)
    (chi_trichotomy _) (quadraticChar_dichotomy (div_ne_zero hup1 hz)) (chi_trichotomy _)
    (chi_trichotomy _) (chi_trichotomy _) (chi_trichotomy _) hp1 hp3 h13_2 h13_4 h40 h41
  have hdz_eq : deltaZ u z = (if c1 = 0 ∨ c3 = 0 then 1 else 0) + (if c1 = 1 ∧ c2 = -1 then 1 else 0) +
      (if c3 = 1 ∧ c2 = -1 then 1 else 0) + (if c4 = 1 ∧ c5 = 1 then 2 else if c4 = 0 ∧ c6 = 1 then 1 else 0) := by
    rw [deltaZ, if_neg hz]
    simp only [hp1, hp3]; rfl
  rw [← hdz_eq] at htab
  exact htab

theorem prove_claim_25 : claim_25 := by
  intro n hodd F _ _ _ hcard u a b hu ha
  by_cases hb : b = 0
  · subst hb
    rw [deltaNH_eq_deltaZ hodd hcard hu ha 0, mul_zero, deltaZ, if_pos rfl]
    simp
  · rw [deltaNH_eq_deltaZ hodd hcard hu ha b]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hspec := (deltaZ_spec hodd hcard hu hab).2.1
    rw [hspec]
    simp only [hb, ne_eq, not_false_eq_true, true_and, mul_pow]

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  let p : Polynomial (ZMod 3) := Polynomial.X ^ 3 - Polynomial.X + 1
  have hp_deg : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have hp_irr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide) ?_
    intro x hx
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let pb := AdjoinRoot.powerBasis hp_irr.ne_zero
  have : Module.Finite (ZMod 3) (AdjoinRoot p) := pb.finite
  have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 3)
  letI : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  letI : DecidableEq (AdjoinRoot p) := Classical.decEq _
  have hcard : Fintype.card (AdjoinRoot p) = 3 ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, pb.finrank, AdjoinRoot.powerBasis_dim, hp_deg]
  let w : AdjoinRoot p := AdjoinRoot.root p
  have hw : w ^ 3 - w + 1 = 0 := by simpa [p, w] using AdjoinRoot.eval₂_root p
  have h3 : (3 : AdjoinRoot p) = 0 := three_eq_zero_of_card (by decide) hcard
  have h2 : (2 : AdjoinRoot p) = -1 := two_eq_neg_one_char3 h3
  have hneg1 : quadraticChar (AdjoinRoot p) (-1) = -1 := chi_neg_one_of_odd_pow (by decide) hcard
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hw; norm_num at hw
  let u : AdjoinRoot p := -w ^ 2
  have hu0 : u ≠ 0 := by dsimp [u]; exact neg_ne_zero.mpr (pow_ne_zero 2 hw0)
  have hu1 : u ≠ 1 := fun h0 => by
    have hw2 : w ^ 2 = -1 := by dsimp [u] at h0; linear_combination -h0
    have hw1 : w = -1 := by
      have h1 : w ^ 3 = w * w ^ 2 := by ring
      rw [hw2] at h1
      linear_combination -h1 + hw + w * h3
    rw [hw1] at hw2
    have h2z : (2 : AdjoinRoot p) = 0 := by linear_combination hw2
    rw [h2] at h2z; exact one_ne_zero (neg_eq_zero.mp h2z)
  have hum1 : u ≠ -1 := fun h0 => by
    have hw2 : w ^ 2 = 1 := by dsimp [u] at h0; linear_combination -h0
    have h1 : w ^ 3 = w * w ^ 2 := by ring
    rw [hw2] at h1
    exact one_ne_zero (by linear_combination hw - h1)
  let t1 : AdjoinRoot p := 1 + w + w ^ 2
  have ht1_sq : t1 ^ 2 = -(u + 1) := by
    dsimp [t1, u]; linear_combination (2 + w) * hw + (w + w ^ 2) * h3
  have ht1_ne : t1 ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at ht1_sq
    exact hum1 (by linear_combination ht1_sq)
  have hchi_up1 : quadraticChar (AdjoinRoot p) (u + 1) = -1 := by
    have heq : u + 1 = (-1) * t1 ^ 2 := by linear_combination ht1_sq
    rw [heq, map_mul, hneg1, quadraticChar_sq_one' ht1_ne]; ring
  let t2 : AdjoinRoot p := w - w ^ 2
  have ht2_sq : t2 ^ 2 = u - 1 := by
    dsimp [t2, u]; linear_combination (-2 + w) * hw + (1 - w + w ^ 2) * h3
  have ht2_ne : t2 ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at ht2_sq
    exact hu1 (by linear_combination -ht2_sq)
  have hchi_um1 : quadraticChar (AdjoinRoot p) (u - 1) = 1 := by
    rw [← ht2_sq, quadraticChar_sq_one' ht2_ne]
  have hu_in : inU0MinusF3 u := by
    refine ⟨?_, ?_⟩
    · change quadraticChar (AdjoinRoot p) (u + 1) ≠ quadraticChar (AdjoinRoot p) (u - 1)
      rw [hchi_up1, hchi_um1]; decide
    · rintro (h0 | h0 | h0)
      · exact hu0 h0
      · exact hu1 h0
      · exact hum1 h0
  rcases u_props (by decide : Odd 3) hcard hu_in with
    ⟨_, _, _, _, _, _, _, _, hsq_eq, hsq_chi, _, _, _, _, _⟩
  let s0 : AdjoinRoot p := w + w ^ 2
  have hs0_sq : s0 ^ 2 = 1 - u ^ 2 := by
    dsimp [s0, u]; linear_combination (2 + 2 * w) * hw + (-1 + w ^ 2) * h3
  let t3 : AdjoinRoot p := 1 - w + w ^ 2
  have ht3_sq : t3 ^ 2 = s0 := by
    dsimp [t3, s0]; linear_combination (-2 + w) * hw + (1 - 2 * w + w ^ 2) * h3
  have hs0_ne : s0 ≠ 0 := fun h0 => by
    rw [h0] at hs0_sq
    have : (1 - u) * (1 + u) = 0 := by linear_combination -hs0_sq
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hu1 (by linear_combination -h1)
    · exact hum1 (by linear_combination h1)
  have ht3_ne : t3 ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at ht3_sq; exact hs0_ne ht3_sq.symm
  have hchi_s0 : quadraticChar (AdjoinRoot p) s0 = 1 := by
    rw [← ht3_sq, quadraticChar_sq_one' ht3_ne]
  have hs_eq : sqrtChi (AdjoinRoot p) (1 - u ^ 2) = s0 := by
    have hdiff : (sqrtChi (AdjoinRoot p) (1 - u ^ 2) - s0) *
        (sqrtChi (AdjoinRoot p) (1 - u ^ 2) + s0) = 0 := by
      linear_combination hsq_eq - hs0_sq
    rcases mul_eq_zero.mp hdiff with h1 | h1
    · exact sub_eq_zero.mp h1
    · exfalso
      have heq : sqrtChi (AdjoinRoot p) (1 - u ^ 2) = (-1) * s0 := by linear_combination h1
      have hbad : (1 : ℤ) = -1 * 1 := by
        calc (1 : ℤ) = quadraticChar (AdjoinRoot p) (sqrtChi (AdjoinRoot p) (1 - u ^ 2)) := hsq_chi.symm
          _ = quadraticChar (AdjoinRoot p) ((-1) * s0) := by rw [heq]
          _ = -1 * 1 := by rw [map_mul, hneg1, hchi_s0]
      omega
  have h18 := (h 3 (by decide) hcard u 1 1 hu_in one_ne_zero).mpr
  have h25 := (prove_claim_25 3 (by decide) hcard u 1 1 hu_in one_ne_zero).mp
  have hdelta : deltaNH 3 u 1 1 = 4 := by
    refine h18 ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hchi_up1
    · have heq : 1 - (u + 1) / ((1 : AdjoinRoot p) * 1) = w ^ 2 := by dsimp [u]; ring
      rw [heq, quadraticChar_sq_one' hw0]
    · have heq : 1 - (u - 1) / ((1 : AdjoinRoot p) * 1) = t1 ^ 2 := by
        dsimp [t1, u]; linear_combination (-2 - w) * hw + (1 - w - w ^ 2) * h3
      rw [heq, quadraticChar_sq_one' ht1_ne]
    · have heq : u ^ 2 + (1 : AdjoinRoot p) ^ 2 * 1 ^ 2 - 1 * 1 = u ^ 2 := by ring
      rw [heq, quadraticChar_sq_one' hu0]
    · rw [hs_eq]
      have heq : -u ^ 2 - (1 : AdjoinRoot p) * 1 - 1 * 1 * s0 = t1 ^ 2 := by
        dsimp [t1, u, s0]; linear_combination (-2 - 2 * w) * hw + (-w - 2 * w ^ 2) * h3
      rw [heq, quadraticChar_sq_one' ht1_ne]
  have hgood := (h25 hdelta).2.2.2.1
  have hbad : quadraticChar (AdjoinRoot p) (1 + (u - 1) / ((1 : AdjoinRoot p) * 1)) = -1 := by
    have heq : 1 + (u - 1) / ((1 : AdjoinRoot p) * 1) = (-1) * w ^ 2 := by dsimp [u]; ring
    rw [heq, map_mul, hneg1, quadraticChar_sq_one' hw0]; ring
  rw [hbad] at hgood
  omega

theorem prove_claim_19 : claim_19 := by
  intro n hodd F _ _ _ hcard u a b hu ha
  by_cases hb : b = 0
  · subst hb
    rw [deltaNH_eq_deltaZ hodd hcard hu ha 0, mul_zero, deltaZ, if_pos rfl]
    rcases u_props hodd hcard hu with ⟨_, hu1, hum1, _, _, _, _, _, _, _, _, _, _, _, _⟩
    constructor
    · intro h; omega
    · rintro (⟨h1 | h1, _, _⟩ | ⟨hb0, _⟩ | ⟨hb0, _⟩)
      · exact absurd (by linear_combination -h1 : u = -1) hum1
      · exact absurd (by linear_combination h1 : u = 1) hu1
      · exact False.elim (hb0 rfl)
      · exact False.elim (hb0 rfl)
  · rw [deltaNH_eq_deltaZ hodd hcard hu ha b]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hspec := (deltaZ_spec hodd hcard hu hab).2.2.1
    rw [hspec, chi_a_mul_div_b ha b (u + 1)]
    simp only [hb, ne_eq, not_false_eq_true, true_and, mul_pow]

theorem prove_claim_20 : claim_20 := by
  intro n hodd F _ _ _ hcard u a b hu ha
  by_cases hb : b = 0
  · subst hb
    rw [deltaNH_eq_deltaZ hodd hcard hu ha 0, mul_zero, deltaZ, if_pos rfl]
    simp
  · rw [deltaNH_eq_deltaZ hodd hcard hu ha b]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hspec := (deltaZ_spec hodd hcard hu hab).2.2.2.1
    rw [hspec, chi_a_mul_div_b ha b (u + 1)]
    simp only [hb, ne_eq, not_false_eq_true, true_and, mul_pow]

theorem prove_claim_21 : claim_21 := by
  intro n hodd F _ _ _ hcard u a b hu ha
  by_cases hb : b = 0
  · subst hb
    rw [deltaNH_eq_deltaZ hodd hcard hu ha 0, mul_zero, deltaZ, if_pos rfl]
    rcases u_props hodd hcard hu with ⟨hu0, hu1, hum1, _, _, _, _, _, _, _, _, _, _, _, _⟩
    constructor
    · intro h; omega
    · rintro (⟨h1 | h1, _⟩ | ⟨h1 | h1, _, _⟩ | ⟨h4, _⟩ | ⟨hb0, _⟩ | ⟨hb0, _⟩ | ⟨hb0, _⟩ | ⟨hb0, _⟩)
      · exact absurd (by linear_combination -h1 : u = -1) hum1
      · exact absurd (by linear_combination h1 : u = 1) hu1
      · exact absurd (by linear_combination -h1 : u = -1) hum1
      · exact absurd (by linear_combination h1 : u = 1) hu1
      · have hsq : u ^ 2 + a ^ 2 * (0 : F) ^ 2 - 0 = u ^ 2 := by ring
        rw [hsq, quadraticChar_sq_one' hu0] at h4; omega
      · exact False.elim (hb0 rfl)
      · exact False.elim (hb0 rfl)
      · exact False.elim (hb0 rfl)
      · exact False.elim (hb0 rfl)
  · rw [deltaNH_eq_deltaZ hodd hcard hu ha b]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hspec := (deltaZ_spec hodd hcard hu hab).2.2.2.2.1
    rw [hspec, chi_a_mul_div_b ha b (u + 1)]
    simp only [hb, ne_eq, not_false_eq_true, true_and, mul_pow]

theorem prove_claim_22 : claim_22 := by
  intro n hodd F _ _ _ hcard u a b hu ha
  by_cases hb : b = 0
  · subst hb
    rw [deltaNH_eq_deltaZ hodd hcard hu ha 0, mul_zero, deltaZ, if_pos rfl]
    simp
  · rw [deltaNH_eq_deltaZ hodd hcard hu ha b]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hspec := (deltaZ_spec hodd hcard hu hab).2.2.2.2.2
    rw [hspec, chi_a_mul_div_b ha b (u + 1)]
    simp only [hb, ne_eq, not_false_eq_true, true_and, false_or, mul_pow]

lemma deltaZ_le_four {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F}
    (hu : inU0MinusF3 u) (z : F) : deltaZ u z ≤ 4 := by
  by_cases hz : z = 0
  · subst hz; rw [deltaZ, if_pos rfl]; omega
  · exact (deltaZ_spec hodd hcard hu hz).1

lemma omegaNH_eq_mul_deltaZ_card {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F}
    (hu : inU0MinusF3 u) (i : ℕ) :
    omegaNH n u i = (3 ^ n - 1) * (Finset.univ.filter (fun z : F => deltaZ u z = i)).card := by
  unfold omegaNH
  set S1 := Finset.univ.filter (fun p : F × F => p.1 ≠ 0 ∧ deltaNH n u p.1 p.2 = i)
  set A1 := Finset.univ.erase (0 : F)
  set Z1 := Finset.univ.filter (fun z : F => deltaZ u z = i)
  have hcard_A1 : A1.card = 3 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hcard]
  rw [← hcard_A1, ← Finset.card_product]
  refine Finset.card_bij (fun p _ => (p.1, p.1 * p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, A1, Z1, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, Finset.mem_filter]
    refine ⟨hp.1, ?_⟩
    rw [← deltaNH_eq_deltaZ hodd hcard hu hp.1 p.2]
    exact hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hfst : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
    have hsnd1 : p₁.1 * p₁.2 = p₂.1 * p₂.2 := (Prod.mk.inj heq).2
    have hsnd : p₁.1 * p₂.2 = p₁.1 * p₁.2 := by
      calc p₁.1 * p₂.2 = p₂.1 * p₂.2 := by rw [hfst]
        _ = p₁.1 * p₁.2 := hsnd1.symm
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext hfst (mul_left_cancel₀ hp₁.1 hsnd).symm
  · intro q hq
    simp only [Finset.mem_product, A1, Z1, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, Finset.mem_filter] at hq
    refine ⟨(q.1, q.2 / q.1), ?_, ?_⟩
    · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hq.1, ?_⟩
      rw [deltaNH_eq_deltaZ hodd hcard hu hq.1 (q.2 / q.1), mul_div_cancel₀ _ hq.1]
      exact hq.2
    · exact Prod.ext rfl (mul_div_cancel₀ _ hq.1)

lemma deltaZ_totals {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F}
    (hu : inU0MinusF3 u) :
    ((Finset.univ.filter (fun z : F => deltaZ u z = 0)).card : ℤ) +
    ((Finset.univ.filter (fun z : F => deltaZ u z = 1)).card : ℤ) +
    ((Finset.univ.filter (fun z : F => deltaZ u z = 2)).card : ℤ) +
    ((Finset.univ.filter (fun z : F => deltaZ u z = 3)).card : ℤ) +
    ((Finset.univ.filter (fun z : F => deltaZ u z = 4)).card : ℤ) = (3 : ℤ) ^ n ∧
    ((Finset.univ.filter (fun z : F => deltaZ u z = 1)).card : ℤ) +
    2 * ((Finset.univ.filter (fun z : F => deltaZ u z = 2)).card : ℤ) +
    3 * ((Finset.univ.filter (fun z : F => deltaZ u z = 3)).card : ℤ) +
    4 * ((Finset.univ.filter (fun z : F => deltaZ u z = 4)).card : ℤ) = (3 : ℤ) ^ n := by
  have hsum_ind : ∀ (k : ℕ) (c : ℤ),
      ∑ z : F, (if deltaZ u z = k then c else 0) =
      c * ((Finset.univ.filter (fun z : F => deltaZ u z = k)).card : ℤ) := by
    intro k c
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h1 : ∀ z : F, (1 : ℤ) =
      (if deltaZ u z = 0 then 1 else 0) + (if deltaZ u z = 1 then 1 else 0) +
      (if deltaZ u z = 2 then 1 else 0) + (if deltaZ u z = 3 then 1 else 0) +
      (if deltaZ u z = 4 then 1 else 0) := by
    intro z
    have hle := deltaZ_le_four hodd hcard hu z
    rcases (by omega : deltaZ u z = 0 ∨ deltaZ u z = 1 ∨ deltaZ u z = 2 ∨ deltaZ u z = 3 ∨ deltaZ u z = 4) with
      h | h | h | h | h <;> simp [h]
  have h2 : ∀ z : F, (deltaZ u z : ℤ) =
      (if deltaZ u z = 1 then 1 else 0) + (if deltaZ u z = 2 then 2 else 0) +
      (if deltaZ u z = 3 then 3 else 0) + (if deltaZ u z = 4 then 4 else 0) := by
    intro z
    have hle := deltaZ_le_four hodd hcard hu z
    rcases (by omega : deltaZ u z = 0 ∨ deltaZ u z = 1 ∨ deltaZ u z = 2 ∨ deltaZ u z = 3 ∨ deltaZ u z = 4) with
      h | h | h | h | h <;> simp [h]
  constructor
  · have hs : ∑ z : F, (1 : ℤ) =
        ((Finset.univ.filter (fun z : F => deltaZ u z = 0)).card : ℤ) +
        ((Finset.univ.filter (fun z : F => deltaZ u z = 1)).card : ℤ) +
        ((Finset.univ.filter (fun z : F => deltaZ u z = 2)).card : ℤ) +
        ((Finset.univ.filter (fun z : F => deltaZ u z = 3)).card : ℤ) +
        ((Finset.univ.filter (fun z : F => deltaZ u z = 4)).card : ℤ) := by
      calc ∑ z : F, (1 : ℤ)
          = ∑ z : F, ((if deltaZ u z = 0 then (1 : ℤ) else 0) +
              (if deltaZ u z = 1 then 1 else 0) + (if deltaZ u z = 2 then 1 else 0) +
              (if deltaZ u z = 3 then 1 else 0) + (if deltaZ u z = 4 then 1 else 0)) :=
            Finset.sum_congr rfl fun z _ => h1 z
        _ = _ := by
          simp only [Finset.sum_add_distrib, hsum_ind, one_mul]
    have hcardZ : ∑ _ : F, (1 : ℤ) = (3 : ℤ) ^ n := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]; norm_cast
    linarith
  · have hs : ∑ z : F, (deltaZ u z : ℤ) =
        ((Finset.univ.filter (fun z : F => deltaZ u z = 1)).card : ℤ) +
        2 * ((Finset.univ.filter (fun z : F => deltaZ u z = 2)).card : ℤ) +
        3 * ((Finset.univ.filter (fun z : F => deltaZ u z = 3)).card : ℤ) +
        4 * ((Finset.univ.filter (fun z : F => deltaZ u z = 4)).card : ℤ) := by
      calc ∑ z : F, (deltaZ u z : ℤ)
          = ∑ z : F, ((if deltaZ u z = 1 then (1 : ℤ) else 0) +
              (if deltaZ u z = 2 then 2 else 0) + (if deltaZ u z = 3 then 3 else 0) +
              (if deltaZ u z = 4 then 4 else 0)) :=
            Finset.sum_congr rfl fun z _ => h2 z
        _ = _ := by
          simp only [Finset.sum_add_distrib, hsum_ind, one_mul]
    have hsum_nh : ∑ z : F, deltaZ u z = 3 ^ n := by
      calc ∑ z : F, deltaZ u z
          = ∑ b : F, deltaNH n u 1 b := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [deltaNH_eq_deltaZ hodd hcard hu one_ne_zero z, one_mul]
        _ = ∑ b : F, ∑ x : F, (if nhF n u (x + 1) - nhF n u x = b then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [deltaNH, Finset.card_filter]
        _ = ∑ x : F, ∑ b : F, (if nhF n u (x + 1) - nhF n u x = b then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ _ : F, 1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_ite_eq Finset.univ (nhF n u (x + 1) - nhF n u x) (fun _ => 1)]
            exact if_pos (Finset.mem_univ _)
        _ = 3 ^ n := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one]
    have hsum_nhZ : ∑ z : F, (deltaZ u z : ℤ) = (3 : ℤ) ^ n := by
      have : (∑ z : F, (deltaZ u z : ℤ)) = ((∑ z : F, deltaZ u z : ℕ) : ℤ) := by norm_cast
      rw [this, hsum_nh]; norm_cast
    linarith

noncomputable def P4val {F : Type} [Field F] [Fintype F] [DecidableEq F] (u z : F) : ℤ :=
  (1 + quadraticChar F (g1 u z)) * (1 + quadraticChar F (g2 u z)) *
  (1 + quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
  (1 + quadraticChar F (g5 u z))

noncomputable def P3val {F : Type} [Field F] [Fintype F] [DecidableEq F] (u z : F) : ℤ :=
  (1 + quadraticChar F (g1 u z)) * (1 + quadraticChar F (g2 u z)) *
  (1 - quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
  (1 + quadraticChar F (g5 u z)) +
  (1 + quadraticChar F (g1 u z)) * (1 - quadraticChar F (g2 u z)) *
  (1 + quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
  (1 + quadraticChar F (g5 u z))

noncomputable def P2val {F : Type} [Field F] [Fintype F] [DecidableEq F] (u z : F) : ℤ :=
  2 * (1 + quadraticChar F (g1 u z)) * (1 + quadraticChar F (g2 u z)) *
    (1 + quadraticChar F (g3 u z)) * (1 - quadraticChar F (g4 u z)) +
  2 * (1 - quadraticChar F (g2 u z)) * (1 - quadraticChar F (g3 u z)) *
    (1 + quadraticChar F (g4 u z)) * (1 + quadraticChar F (g5 u z)) +
  (1 + quadraticChar F (g1 u z)) * (1 + quadraticChar F (g2 u z)) *
    (1 + quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
    (1 - quadraticChar F (g5 u z)) +
  (1 - quadraticChar F (g1 u z)) * (1 - quadraticChar F (g2 u z)) *
    (1 + quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
    (1 + quadraticChar F (g5 u z)) +
  (1 - quadraticChar F (g1 u z)) * (1 + quadraticChar F (g2 u z)) *
    (1 - quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
    (1 + quadraticChar F (g5 u z)) +
  (1 - quadraticChar F (g1 u z)) * (1 + quadraticChar F (g2 u z)) *
    (1 + quadraticChar F (g3 u z)) * (1 + quadraticChar F (g4 u z)) *
    (1 + quadraticChar F (g5 u z))

lemma P4_P3_P2_sums {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (hodd : Odd n) (hcard : Fintype.card F = 3 ^ n) {u : F}
    (hu : inU0MinusF3 u) :
    ∑ z : F, P4val u z = (3 : ℤ) ^ n + 1 + Gamma4 u ∧
    ∑ z : F, P3val u z = 2 * ((3 : ℤ) ^ n + 1 + 2 * Gamma3 u - Gamma4 u) ∧
    ∑ z : F, P2val u z = 8 * (3 : ℤ) ^ n - 36 - 8 * Gamma3 u + 8 * quadraticChar F (u + 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hodd)
  have h3 := three_eq_zero_of_card hn hcard
  have hodd_card := odd_card_of_card_three_pow hcard
  rcases u_props hodd hcard hu with
    ⟨_, _, _, hup1, hum1', h1mu2, _, _, _, _, _, hphi0, _, hchiphi, _⟩
  have hs1 : ∑ z : F, quadraticChar F (g1 u z) = 0 := by
    have heq : (fun z : F => g1 u z) = fun z => -(u + 1) * z + 0 := by
      funext z; simp [g1]
    simp_rw [heq]
    exact sum_chi_linear hodd_card (neg_ne_zero.mpr hup1) 0
  have hs2 : ∑ z : F, quadraticChar F (g2 u z) = -1 := by
    have heq : (fun z : F => g2 u z) = fun z => 1 * z ^ 2 + (-1 - u) * z + 0 := by
      funext z; dsimp [g2]; ring
    simp_rw [heq]
    have hc := prove_claim_1 hodd_card 1 (-1 - u) 0 one_ne_zero
    have hd : (-1 - u) ^ 2 - 4 * 0 * 1 ≠ 0 := by
      have : (-1 - u) ^ 2 - 4 * 0 * 1 = (u + 1) ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 hup1
    rw [hc, if_pos hd, MulChar.map_one]
  have hs3 : ∑ z : F, quadraticChar F (g3 u z) = -1 := by
    have heq : (fun z : F => g3 u z) = fun z => 1 * z ^ 2 + (u - 1) * z + 0 := by
      funext z; dsimp [g3]; ring
    simp_rw [heq]
    have hc := prove_claim_1 hodd_card 1 (u - 1) 0 one_ne_zero
    have hd : (u - 1) ^ 2 - 4 * 0 * 1 ≠ 0 := by
      have : (u - 1) ^ 2 - 4 * 0 * 1 = (u - 1) ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 hum1'
    rw [hc, if_pos hd, MulChar.map_one]
  have hs4 : ∑ z : F, quadraticChar F (g4 u z) = -1 := by
    have heq : (fun z : F => g4 u z) = fun z => 1 * z ^ 2 + (-1) * z + u ^ 2 := by
      funext z; dsimp [g4]; ring
    simp_rw [heq]
    have hc := prove_claim_1 hodd_card 1 (-1) (u ^ 2) one_ne_zero
    have hd : (-1 : F) ^ 2 - 4 * u ^ 2 * 1 = 1 - u ^ 2 := by
      linear_combination -u ^ 2 * h3
    rw [hc, if_pos (by rw [hd]; exact h1mu2), MulChar.map_one]
  have hs5 : ∑ z : F, quadraticChar F (g5 u z) = 0 := by
    have heq : (fun z : F => g5 u z) = fun z => -(phiU u) * z + (-u ^ 2) := by
      funext z; dsimp [g5]; field_simp [hphi0]; ring
    simp_rw [heq]
    exact sum_chi_linear hodd_card (neg_ne_zero.mpr hphi0) (-u ^ 2)
  rcases prove_claim_2 n hodd hcard u hu with ⟨hs12, hs13, hs15, hs23, hs125, hs135⟩
  have hs45 := prove_claim_3 n hodd hcard u hu
  have hs145 := prove_claim_4 n hodd hcard u hu
  rcases prove_claim_5 n hodd hcard u hu with ⟨hs1345, hs1245⟩
  have hs234 := prove_claim_6 n hodd hcard u hu
  have hs7 := prove_claim_7 n hodd hcard u hu
  rcases prove_claim_8 n hodd hcard u hu with ⟨hs8a, hs8b⟩
  have hs9 := prove_claim_9 n hodd hcard u hu
  have hs10 := prove_claim_10 n hodd hcard u hu
  rcases prove_claim_11 n hodd hcard u hu with ⟨hs11a, hs11b⟩
  have hs14 : ∑ z : F, quadraticChar F (g1 u z * g4 u z) = Gamma3 u := rfl
  have hs123 : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z) = -Gamma3 u := by
    linarith [hs7, hs14]
  have hs1234 : ∑ z : F, quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z) = Gamma4 u := rfl
  have hs0 : ∑ _ : F, (1 : ℤ) = (3 : ℤ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]; norm_cast
  have hs0_8 : ∑ _ : F, (8 : ℤ) = 8 * (3 : ℤ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_cast; ring
  have hexp4 : ∀ z : F, P4val u z =
      1 + quadraticChar F (g1 u z) + quadraticChar F (g2 u z) + quadraticChar F (g3 u z) +
      quadraticChar F (g4 u z) + quadraticChar F (g5 u z) +
      quadraticChar F (g1 u z * g2 u z) + quadraticChar F (g1 u z * g3 u z) +
      quadraticChar F (g1 u z * g5 u z) + quadraticChar F (g2 u z * g3 u z) +
      quadraticChar F (g1 u z * g2 u z * g5 u z) + quadraticChar F (g1 u z * g3 u z * g5 u z) +
      quadraticChar F (g2 u z * g3 u z * g4 u z) +
      (quadraticChar F (g1 u z * g4 u z) + quadraticChar F (g1 u z * g2 u z * g3 u z)) +
      (quadraticChar F (g4 u z * g5 u z) + quadraticChar F (g1 u z * g4 u z * g5 u z)) +
      (quadraticChar F (g2 u z * g4 u z) + quadraticChar F (g1 u z * g2 u z * g4 u z)) +
      (quadraticChar F (g3 u z * g4 u z) + quadraticChar F (g1 u z * g3 u z * g4 u z)) +
      (quadraticChar F (g2 u z * g3 u z * g5 u z) + quadraticChar F (g1 u z * g2 u z * g3 u z * g5 u z)) +
      (quadraticChar F (g2 u z * g3 u z * g4 u z * g5 u z) + quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z)) +
      (quadraticChar F (g2 u z * g5 u z) + quadraticChar F (g3 u z * g4 u z * g5 u z) + quadraticChar F (g1 u z * g3 u z * g4 u z * g5 u z)) +
      (quadraticChar F (g3 u z * g5 u z) + quadraticChar F (g2 u z * g4 u z * g5 u z) + quadraticChar F (g1 u z * g2 u z * g4 u z * g5 u z)) +
      quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z) := by
    intro z
    simp only [P4val, map_mul]
    ring
  have hexp3 : ∀ z : F, P3val u z =
      2 * (1 + quadraticChar F (g1 u z) + quadraticChar F (g4 u z) + quadraticChar F (g5 u z) +
      quadraticChar F (g1 u z * g4 u z) + quadraticChar F (g1 u z * g5 u z) +
      (quadraticChar F (g4 u z * g5 u z) + quadraticChar F (g1 u z * g4 u z * g5 u z)) -
      quadraticChar F (g2 u z * g3 u z) - quadraticChar F (g1 u z * g2 u z * g3 u z) -
      quadraticChar F (g2 u z * g3 u z * g4 u z) - quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z) -
      (quadraticChar F (g2 u z * g3 u z * g5 u z) + quadraticChar F (g1 u z * g2 u z * g3 u z * g5 u z)) -
      (quadraticChar F (g2 u z * g3 u z * g4 u z * g5 u z) + quadraticChar F (g1 u z * g2 u z * g3 u z * g4 u z * g5 u z))) := by
    intro z
    simp only [P3val, map_mul]
    ring
  have hexp2 : ∀ z : F, P2val u z =
      8 + 2 * quadraticChar F (g2 u z) + 2 * quadraticChar F (g3 u z) +
      4 * quadraticChar F (g4 u z) + 4 * quadraticChar F (g5 u z) +
      2 * quadraticChar F (g1 u z * g2 u z) + 2 * quadraticChar F (g1 u z * g3 u z) -
      4 * quadraticChar F (g1 u z * g5 u z) + 4 * quadraticChar F (g2 u z * g3 u z) -
      2 * (quadraticChar F (g2 u z * g4 u z) + quadraticChar F (g1 u z * g2 u z * g4 u z)) -
      2 * (quadraticChar F (g3 u z * g4 u z) + quadraticChar F (g1 u z * g3 u z * g4 u z)) -
      2 * quadraticChar F (g1 u z * g2 u z * g5 u z) - 2 * quadraticChar F (g1 u z * g3 u z * g5 u z) -
      2 * (quadraticChar F (g2 u z * g5 u z) + quadraticChar F (g3 u z * g4 u z * g5 u z) + quadraticChar F (g1 u z * g3 u z * g4 u z * g5 u z)) -
      2 * (quadraticChar F (g3 u z * g5 u z) + quadraticChar F (g2 u z * g4 u z * g5 u z) + quadraticChar F (g1 u z * g2 u z * g4 u z * g5 u z)) +
      4 * quadraticChar F (g4 u z * g5 u z) - 4 * quadraticChar F (g1 u z * g4 u z * g5 u z) -
      4 * quadraticChar F (g1 u z * g4 u z) + 4 * quadraticChar F (g1 u z * g2 u z * g3 u z) := by
    intro z
    simp only [P2val, map_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hexp4]
    simp only [Finset.sum_add_distrib]
    linarith [hs0, hs1, hs2, hs3, hs4, hs5, hs12, hs13, hs15, hs23, hs125, hs135, hs234,
      hs7, hs45, hs145, hs8a, hs8b, hs9, hs10, hs11a, hs1345, hs11b, hs1245, hs1234]
  · simp_rw [hexp3]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [hs0, hs1, hs4, hs5, hs14, hs15, hs45, hs145, hs23, hs123, hs234, hs1234, hs9, hs10]
  · simp_rw [hexp2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hs0_8, hs2, hs3, hs4, hs5, hs12, hs13, hs15, hs23, hs8a, hs8b, hs125, hs135,
      hs11a, hs1345, hs11b, hs1245, hs45, hs145, hs14, hs123, hchiphi]

lemma P4_outside (x1 x2 x3 x4 x5 : ℤ)
    (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1) (h3 : x3 = 1 ∨ x3 = -1)
    (h4 : x4 = 1 ∨ x4 = -1) (h5 : x5 = 1 ∨ x5 = -1) :
    (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) =
      if (-x1 = -1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = 1) then 32 else 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> decide

lemma P3_outside (x1 x2 x3 x4 x5 : ℤ)
    (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1) (h3 : x3 = 1 ∨ x3 = -1)
    (h4 : x4 = 1 ∨ x4 = -1) (h5 : x5 = 1 ∨ x5 = -1) :
    (1 + x1) * (1 + x2) * (1 - x3) * (1 + x4) * (1 + x5) +
    (1 + x1) * (1 - x2) * (1 + x3) * (1 + x4) * (1 + x5) =
      if ((x2 = 1 ∧ -x1 = -1 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = 1) ∨
          (x2 = -1 ∧ -x1 = -1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = 1)) then 32 else 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> decide

lemma P2_outside (x1 x2 x3 x4 x5 : ℤ)
    (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1) (h3 : x3 = 1 ∨ x3 = -1)
    (h4 : x4 = 1 ∨ x4 = -1) (h5 : x5 = 1 ∨ x5 = -1) :
    2 * (1 + x1) * (1 + x2) * (1 + x3) * (1 - x4) +
    2 * (1 - x2) * (1 - x3) * (1 + x4) * (1 + x5) +
    (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 - x5) +
    (1 - x1) * (1 - x2) * (1 + x3) * (1 + x4) * (1 + x5) +
    (1 - x1) * (1 + x2) * (1 - x3) * (1 + x4) * (1 + x5) +
    (1 - x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) =
      if ((x2 = 1 ∧ -x1 = -1 ∧ x3 = 1 ∧ x4 = -1) ∨
          (x2 = 1 ∧ -x1 = -1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = -1) ∨
          (x2 = -1 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = 1) ∨
          (x2 = -1 ∧ x3 = 1 ∧ -x1 = 1 ∧ x4 = 1 ∧ x5 = 1) ∨
          (x2 = 1 ∧ -x1 = 1 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = 1) ∨
          (x2 = 1 ∧ -x1 = 1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = 1)) then 32 else 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> decide

theorem prove_claim_23 : claim_23 := by
  intro n hn3 hodd F _ _ _ hcard u hu
  have hn : 0 < n := lt_of_lt_of_le (by decide) hn3
  have h3 := three_eq_zero_of_card hn hcard
  have h2 : (2 : F) = -1 := two_eq_neg_one_char3 h3
  have hodd_card := odd_card_of_card_three_pow hcard
  have h2ne := two_ne_zero_of_odd_card hodd_card
  have hneg1 := chi_neg_one_of_odd_pow hodd hcard
  rcases u_props hodd hcard hu with
    ⟨hu0, hu1, hum1, hup1, hum1', h1mu2, hprod, hchi1mu2, hsq_eq, hsq_chi, hs0, hphi0, hdiv, hchiphi, hchiprod⟩
  set s := sqrtChi F (1 - u ^ 2)
  have hchi_g1_nz : ∀ z : F, z ≠ 0 → quadraticChar F (g1 u z) = -quadraticChar F ((u + 1) / z) := by
    intro z hz
    have heq : g1 u z = (-1) * (z ^ 2 * ((u + 1) / z)) := by
      dsimp [g1]; field_simp [hz]
    rw [heq, map_mul, hneg1, chi_sq_mul hz]; ring
  have hchi_g2_nz : ∀ z : F, z ≠ 0 → quadraticChar F (g2 u z) = quadraticChar F (1 - (u + 1) / z) := by
    intro z hz
    have heq : g2 u z = z ^ 2 * (1 - (u + 1) / z) := by
      dsimp [g2]; field_simp [hz]; ring
    rw [heq, chi_sq_mul hz]
  have hchi_g3_nz : ∀ z : F, z ≠ 0 → quadraticChar F (g3 u z) = quadraticChar F (1 + (u - 1) / z) := by
    intro z hz
    have heq : g3 u z = z ^ 2 * (1 + (u - 1) / z) := by
      dsimp [g3]; field_simp [hz]; ring
    rw [heq, chi_sq_mul hz]
  have hg4_eq : ∀ z : F, g4 u z = u ^ 2 + z ^ 2 - z := fun z => by dsimp [g4]; ring
  have hg5_eq : ∀ z : F, g5 u z = -u ^ 2 - z - z * s := by
    intro z
    have h1 : g5 u z = -u ^ 2 - z * phiU u := by dsimp [g5]; field_simp [hphi0]; ring
    rw [h1]; unfold phiU; dsimp [s]; ring
  have hg4_fac : ∀ z : F, g4 u z = (z + 1 - s) * (z + 1 + s) := by
    intro z; dsimp [g4, s]
    linear_combination hsq_eq - z * h3
  have hg5_fac : ∀ z : F, g5 u z = -(phiU u) * (z - (s - 1)) := by
    intro z; dsimp [g5, s]; rw [hdiv]; ring
  have h0_ne_sp : (0 : F) ≠ 1 + u := fun h => hup1 (by linear_combination -h)
  have h0_ne_sm : (0 : F) ≠ 1 - u := fun h => hum1' (by linear_combination h)
  have h0_ne_s1 : (0 : F) ≠ s - 1 := fun h => by
    have hs1 : s - 1 = 0 := h.symm
    have hss : s ^ 2 = 1 := by linear_combination (s + 1) * hs1
    have hu2 : u ^ 2 = 0 := by dsimp [s] at hss; linear_combination hsq_eq - hss
    exact pow_ne_zero 2 hu0 hu2
  have h0_ne_s2 : (0 : F) ≠ -1 - s := fun h => by
    have hs1 : s + 1 = 0 := by linear_combination h
    have hss : s ^ 2 = 1 := by linear_combination (s - 1) * hs1
    have hu2 : u ^ 2 = 0 := by dsimp [s] at hss; linear_combination hsq_eq - hss
    exact pow_ne_zero 2 hu0 hu2
  have hsp_ne_sm : 1 + u ≠ 1 - u := fun h => hu0 (by
    have h2u : 2 * u = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2u).resolve_left h2ne)
  have hg4_sp : g4 u (1 + u) = -u * (u - 1) := by
    dsimp [g4]; linear_combination u ^ 2 * h3
  have hg4_sm : g4 u (1 - u) = -u * (u + 1) := by
    dsimp [g4]; linear_combination u ^ 2 * h3
  have hsp_ne_s1 : 1 + u ≠ s - 1 := fun h => by
    have hz : g4 u (1 + u) = 0 := by rw [hg4_fac, h]; ring
    rw [hg4_sp] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hu0 (neg_eq_zero.mp h0)
    · exact hum1' h0
  have hsp_ne_s2 : 1 + u ≠ -1 - s := fun h => by
    have hz : g4 u (1 + u) = 0 := by rw [hg4_fac, h]; ring
    rw [hg4_sp] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hu0 (neg_eq_zero.mp h0)
    · exact hum1' h0
  have hsm_ne_s1 : 1 - u ≠ s - 1 := fun h => by
    have hz : g4 u (1 - u) = 0 := by rw [hg4_fac, h]; ring
    rw [hg4_sm] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hu0 (neg_eq_zero.mp h0)
    · exact hup1 h0
  have hsm_ne_s2 : 1 - u ≠ -1 - s := fun h => by
    have hz : g4 u (1 - u) = 0 := by rw [hg4_fac, h]; ring
    rw [hg4_sm] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hu0 (neg_eq_zero.mp h0)
    · exact hup1 h0
  have hs1_ne_s2 : s - 1 ≠ -1 - s := fun h => by
    have h2s : 2 * s = 0 := by linear_combination h
    exact hs0 ((mul_eq_zero.mp h2s).resolve_left h2ne)
  let A : Finset F := {0, 1 + u, 1 - u, s - 1, -1 - s}
  have hmemA : ∀ z : F, z ∉ A → z ≠ 0 ∧ z ≠ 1 + u ∧ z ≠ 1 - u ∧ z ≠ s - 1 ∧ z ≠ -1 - s := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
  have hc4_zero_x1 : ∀ z : F, z ≠ 0 → (z = s - 1 ∨ z = -1 - s) → quadraticChar F (g1 u z) = -1 := by
    intro z hz hzs
    rw [hchi_g1_nz z hz]
    rcases hzs with rfl | rfl
    · have heq : (u + 1) / (s - 1) = (-1) * ((u + 1) * phiU u) / u ^ 2 := by
        have hsm : s - 1 = -(u ^ 2 / phiU u) := by rw [hdiv]; ring
        rw [hsm]; field_simp [hu0, hphi0]
      rw [heq, chi_div, map_mul, hneg1, hchiprod, quadraticChar_sq_one' hu0]; ring
    · have heq : (u + 1) / (-1 - s) = (-1) * ((u + 1) * phiU u) / phiU u ^ 2 := by
        have hsp : (-1 - s : F) = -phiU u := by unfold phiU; ring
        rw [hsp]; field_simp [hphi0]
      rw [heq, chi_div, map_mul, hneg1, hchiprod, quadraticChar_sq_one' hphi0]; ring
  have hc4_zero_delta : ∀ z : F, z ≠ 0 → (z = s - 1 ∨ z = -1 - s) →
      deltaZ u z ≠ 4 ∧ deltaZ u z ≠ 3 ∧ deltaZ u z ≠ 2 := by
    intro z hz hzs
    have hc4 : quadraticChar F (u ^ 2 + z ^ 2 - z) = 0 := by
      rw [← hg4_eq z, hg4_fac]
      have hz0 : (z + 1 - s) * (z + 1 + s) = 0 := by rcases hzs with rfl | rfl <;> ring
      rw [hz0, quadraticChar_zero]
    have hsp := deltaZ_spec hodd hcard hu hz
    refine ⟨?_, ?_, ?_⟩
    · intro h; rcases hsp.2.1.mp h with ⟨_, _, _, hc41, _⟩; omega
    · intro h; rcases hsp.2.2.1.mp h with ⟨_, hc41, _⟩ | ⟨_, _, _, hc41, _⟩ | ⟨_, _, _, hc41, _⟩ <;> omega
    · intro h; rcases hsp.2.2.2.1.mp h with ⟨_, _, _, hc41⟩ | ⟨_, _, _, hc41, _⟩ | ⟨_, _, hc41, _⟩ | ⟨_, _, _, hc41, _⟩ | ⟨_, _, _, hc41, _⟩ | ⟨_, _, _, hc41, _⟩ <;> omega
  have hP0 : P4val u 0 = 0 ∧ P3val u 0 = 0 ∧ P2val u 0 = 4 ∧ deltaZ u 0 ≠ 4 ∧ deltaZ u 0 ≠ 3 ∧ deltaZ u 0 ≠ 2 := by
    have hx1 : quadraticChar F (g1 u 0) = 0 := by simp [g1, quadraticChar_zero]
    have hx2 : quadraticChar F (g2 u 0) = 0 := by simp [g2, quadraticChar_zero]
    have hx3 : quadraticChar F (g3 u 0) = 0 := by simp [g3, quadraticChar_zero]
    have hx4 : quadraticChar F (g4 u 0) = 1 := by
      have : g4 u 0 = u ^ 2 := by dsimp [g4]; ring
      rw [this, quadraticChar_sq_one' hu0]
    have hx5 : quadraticChar F (g5 u 0) = -1 := by
      have : g5 u 0 = (-1) * u ^ 2 := by dsimp [g5]; field_simp [hphi0]; ring
      rw [this, map_mul, hneg1, quadraticChar_sq_one' hu0]; ring
    have hdz0 : deltaZ u 0 = 0 := by rw [deltaZ, if_pos rfl]
    simp [P4val, P3val, P2val, hx1, hx2, hx3, hx4, hx5, hdz0]
  have hPs1 : P4val u (s - 1) = 0 ∧ P3val u (s - 1) = 0 ∧ P2val u (s - 1) = 8 ∧
      deltaZ u (s - 1) ≠ 4 ∧ deltaZ u (s - 1) ≠ 3 ∧ deltaZ u (s - 1) ≠ 2 := by
    have hne0 : s - 1 ≠ 0 := h0_ne_s1.symm
    have hx1 : quadraticChar F (g1 u (s - 1)) = -1 := hc4_zero_x1 (s - 1) hne0 (Or.inl rfl)
    have hx4 : quadraticChar F (g4 u (s - 1)) = 0 := by rw [hg4_fac]; simp [quadraticChar_zero]
    have hx5 : quadraticChar F (g5 u (s - 1)) = 0 := by rw [hg5_fac]; simp [quadraticChar_zero]
    rcases hc4_zero_delta (s - 1) hne0 (Or.inl rfl) with ⟨h4, h3z, h2z⟩
    refine ⟨?_, ?_, ?_, h4, h3z, h2z⟩ <;> simp [P4val, P3val, P2val, hx1, hx4, hx5] <;> ring
  have hPs2 : P4val u (-1 - s) = 0 ∧ P3val u (-1 - s) = 0 ∧ P2val u (-1 - s) = 8 + 8 * quadraticChar F (u + 1) ∧
      deltaZ u (-1 - s) ≠ 4 ∧ deltaZ u (-1 - s) ≠ 3 ∧ deltaZ u (-1 - s) ≠ 2 := by
    have hne0 : -1 - s ≠ 0 := h0_ne_s2.symm
    have hx1 : quadraticChar F (g1 u (-1 - s)) = -1 := hc4_zero_x1 (-1 - s) hne0 (Or.inr rfl)
    have hx4 : quadraticChar F (g4 u (-1 - s)) = 0 := by
      rw [hg4_fac]; have : (-1 - s : F) + 1 + s = 0 := by ring
      rw [this, mul_zero, quadraticChar_zero]
    have hx5 : quadraticChar F (g5 u (-1 - s)) = quadraticChar F (u + 1) := by
      have heq : g5 u (-1 - s) = (-1) * phiU u * s := by
        rw [hg5_fac]
        have : -1 - s - (s - 1) = -2 * s := by ring
        rw [this, h2]; ring
      rw [heq, map_mul, map_mul, hneg1, hchiphi, hsq_chi]; ring
    rcases hc4_zero_delta (-1 - s) hne0 (Or.inr rfl) with ⟨h4, h3z, h2z⟩
    refine ⟨?_, ?_, ?_, h4, h3z, h2z⟩ <;> simp [P4val, P3val, P2val, hx1, hx4, hx5] <;> ring
  have hPsp : P4val u (1 + u) = 0 ∧ P3val u (1 + u) = 0 ∧
      P2val u (1 + u) = (if quadraticChar F u = quadraticChar F (u + 1) ∧
          quadraticChar F ((u + 1) * s + (u - 1) ^ 2) = -1 then 32 else 0) ∧
      deltaZ u (1 + u) ≠ 4 ∧ deltaZ u (1 + u) ≠ 2 ∧
      (deltaZ u (1 + u) = 3 ↔ quadraticChar F u = quadraticChar F (u + 1) ∧
          quadraticChar F ((u + 1) * s + (u - 1) ^ 2) = -1) := by
    have hne0 : (1 + u : F) ≠ 0 := h0_ne_sp.symm
    have hx1 : quadraticChar F (g1 u (1 + u)) = -1 := by
      rw [hchi_g1_nz (1 + u) hne0, add_comm 1 u, div_self hup1, MulChar.map_one]
    have hx2 : quadraticChar F (g2 u (1 + u)) = 0 := by
      have : g2 u (1 + u) = 0 := by dsimp [g2]; ring
      rw [this, quadraticChar_zero]
    have hx4_eq : quadraticChar F (g4 u (1 + u)) = quadraticChar F u * quadraticChar F (u + 1) := by
      rw [hg4_sp, map_mul, show (-u : F) = (-1) * u by ring, map_mul, hneg1]
      rcases quadraticChar_dichotomy hup1 with ha | ha <;>
      rcases quadraticChar_dichotomy hum1' with hb | hb <;>
      rw [ha, hb] at hprod ⊢ <;> ring_nf at hprod ⊢ <;> omega
    have hx3_eq : quadraticChar F (g3 u (1 + u)) = -quadraticChar F (g4 u (1 + u)) := by
      have heq : g3 u (1 + u) = (-1) * u * (u + 1) := by
        dsimp [g3]
        have : (1 + u) * (1 + u - 1 + u) = 2 * u * (1 + u) := by ring
        rw [this, h2]; ring
      rw [heq, map_mul, map_mul, hneg1, hx4_eq]; ring
    have hg5_ne0 : g5 u (1 + u) ≠ 0 := by
      rw [hg5_fac]; exact mul_ne_zero (neg_ne_zero.mpr hphi0) (sub_ne_zero.mpr hsp_ne_s1)
    have hg5_eq_sp : g5 u (1 + u) = (-1) * ((u + 1) * s + (u - 1) ^ 2) := by
      rw [hg5_eq]; dsimp [s]; linear_combination -u * h3
    have hx5_iff : quadraticChar F (g5 u (1 + u)) = 1 ↔ quadraticChar F ((u + 1) * s + (u - 1) ^ 2) = -1 := by
      rw [hg5_eq_sp, map_mul, hneg1]
      have hne : (u + 1) * s + (u - 1) ^ 2 ≠ 0 := fun h => hg5_ne0 (by rw [hg5_eq_sp, h, mul_zero])
      rcases quadraticChar_dichotomy hne with h | h <;> rw [h] <;> constructor <;> intro h0 <;> try exact (by omega) <;> rfl
    have hx4_iff : quadraticChar F (g4 u (1 + u)) = 1 ↔ quadraticChar F u = quadraticChar F (u + 1) := by
      rw [hx4_eq]
      rcases quadraticChar_dichotomy hu0 with ha | ha <;> rcases quadraticChar_dichotomy hup1 with hb | hb <;>
      rw [ha, hb] <;> decide
    have hsp := deltaZ_spec hodd hcard hu hne0
    have hdz4 : deltaZ u (1 + u) ≠ 4 := by
      intro h; rcases hsp.2.1.mp h with ⟨_, hc1, _, _, _⟩
      rw [← hchi_g2_nz (1 + u) hne0, hx2] at hc1; omega
    have hdz2 : deltaZ u (1 + u) ≠ 2 := by
      intro h
      rw [← hchi_g2_nz (1 + u) hne0, hx2] at hsp
      rcases hsp.2.2.2.1.mp h with ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩ <;> omega
    have hdz3 : deltaZ u (1 + u) = 3 ↔ quadraticChar F u = quadraticChar F (u + 1) ∧
        quadraticChar F ((u + 1) * s + (u - 1) ^ 2) = -1 := by
      rw [hsp.2.2.1, ← hx4_iff, ← hx5_iff, ← hg4_eq, ← hg5_eq]
      have hc10 : quadraticChar F (1 - (u + 1) / (1 + u)) = 0 := by
        rw [← hchi_g2_nz (1 + u) hne0, hx2]
      rw [hc10]
      constructor
      · rintro (⟨_, h4, h5⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact ⟨h4, h5⟩
        · omega
        · omega
      · rintro ⟨h4, h5⟩; exact Or.inl ⟨Or.inl rfl, h4, h5⟩
    have hx4d : quadraticChar F (g4 u (1 + u)) = 1 ∨ quadraticChar F (g4 u (1 + u)) = -1 := by
      rw [hx4_eq]; rcases quadraticChar_dichotomy hu0 with ha | ha <;> rcases quadraticChar_dichotomy hup1 with hb | hb <;> simp [ha, hb]
    have hx5d := quadraticChar_dichotomy hg5_ne0
    have hP2_sp : P2val u (1 + u) =
        if quadraticChar F (g4 u (1 + u)) = 1 ∧ quadraticChar F (g5 u (1 + u)) = 1 then 32 else 0 := by
      simp only [P2val, hx1, hx2, hx3_eq]
      rcases hx4d with h4 | h4 <;> rcases hx5d with h5 | h5 <;> rw [h4, h5] <;> decide
    refine ⟨by simp [P4val, hx1], by simp [P3val, hx1], ?_, hdz4, hdz2, hdz3⟩
    simp only [hP2_sp, hx4_iff, hx5_iff]
  have hPsm : P4val u (1 - u) = 0 ∧ P3val u (1 - u) = 0 ∧
      P2val u (1 - u) = (if quadraticChar F u = quadraticChar F (u - 1) ∧
          quadraticChar F ((1 - u) * s + (u + 1) ^ 2) = -1 then 32 else 0) ∧
      deltaZ u (1 - u) ≠ 4 ∧ deltaZ u (1 - u) ≠ 2 ∧
      (deltaZ u (1 - u) = 3 ↔ quadraticChar F u = quadraticChar F (u - 1) ∧
          quadraticChar F ((1 - u) * s + (u + 1) ^ 2) = -1) := by
    have hne0 : (1 - u : F) ≠ 0 := h0_ne_sm.symm
    have hx1 : quadraticChar F (g1 u (1 - u)) = -1 := by
      rw [hchi_g1_nz (1 - u) hne0]
      have heq : (u + 1) / (1 - u) = ((-1) * (u + 1)) / (u - 1) := by
        rw [show (1 : F) - u = -(u - 1) by ring, div_neg]; ring
      rw [heq, chi_div, map_mul, hneg1]
      rcases quadraticChar_dichotomy hup1 with ha | ha <;>
      rcases quadraticChar_dichotomy hum1' with hb | hb <;>
      rw [ha, hb] at hprod ⊢ <;> simp_all
    have hx3 : quadraticChar F (g3 u (1 - u)) = 0 := by
      have : g3 u (1 - u) = 0 := by dsimp [g3]; ring
      rw [this, quadraticChar_zero]
    have hx4_eq : quadraticChar F (g4 u (1 - u)) = quadraticChar F u * quadraticChar F (u - 1) := by
      rw [hg4_sm, map_mul, show (-u : F) = (-1) * u by ring, map_mul, hneg1]
      rcases quadraticChar_dichotomy hup1 with ha | ha <;>
      rcases quadraticChar_dichotomy hum1' with hb | hb <;>
      rw [ha, hb] at hprod ⊢ <;> ring_nf at hprod ⊢ <;> omega
    have hx2_eq : quadraticChar F (g2 u (1 - u)) = -quadraticChar F (g4 u (1 - u)) := by
      have heq : g2 u (1 - u) = (-1) * u * (u - 1) := by
        dsimp [g2]
        have : (1 - u) * (1 - u - 1 - u) = (1 - u) * (-2 * u) := by ring
        rw [this, h2]; ring
      rw [heq, map_mul, map_mul, hneg1, hx4_eq]; ring
    have hg5_ne0 : g5 u (1 - u) ≠ 0 := by
      rw [hg5_fac]; exact mul_ne_zero (neg_ne_zero.mpr hphi0) (sub_ne_zero.mpr hsm_ne_s1)
    have hg5_eq_sm : g5 u (1 - u) = (-1) * ((1 - u) * s + (u + 1) ^ 2) := by
      rw [hg5_eq]; dsimp [s]; linear_combination u * h3
    have hx5_iff : quadraticChar F (g5 u (1 - u)) = 1 ↔ quadraticChar F ((1 - u) * s + (u + 1) ^ 2) = -1 := by
      rw [hg5_eq_sm, map_mul, hneg1]
      have hne : (1 - u) * s + (u + 1) ^ 2 ≠ 0 := fun h => hg5_ne0 (by rw [hg5_eq_sm, h, mul_zero])
      rcases quadraticChar_dichotomy hne with h | h <;> rw [h] <;> constructor <;> intro h0 <;> try exact (by omega) <;> rfl
    have hx4_iff : quadraticChar F (g4 u (1 - u)) = 1 ↔ quadraticChar F u = quadraticChar F (u - 1) := by
      rw [hx4_eq]
      rcases quadraticChar_dichotomy hu0 with ha | ha <;> rcases quadraticChar_dichotomy hum1' with hb | hb <;>
      rw [ha, hb] <;> decide
    have hsp := deltaZ_spec hodd hcard hu hne0
    have hdz4 : deltaZ u (1 - u) ≠ 4 := by
      intro h; rcases hsp.2.1.mp h with ⟨_, _, hc3, _, _⟩
      rw [← hchi_g3_nz (1 - u) hne0, hx3] at hc3; omega
    have hdz2 : deltaZ u (1 - u) ≠ 2 := by
      intro h
      rw [← hchi_g3_nz (1 - u) hne0, hx3] at hsp
      rcases hsp.2.2.2.1.mp h with ⟨_, _, hc3, _⟩ | ⟨_, _, hc3, _, _⟩ | ⟨_, hc3, _, _⟩ | ⟨_, hc3, _, _, _⟩ | ⟨_, _, hc3, _, _⟩ | ⟨_, _, hc3, _, _⟩ <;> omega
    have hdz3 : deltaZ u (1 - u) = 3 ↔ quadraticChar F u = quadraticChar F (u - 1) ∧
        quadraticChar F ((1 - u) * s + (u + 1) ^ 2) = -1 := by
      rw [hsp.2.2.1, ← hx4_iff, ← hx5_iff, ← hg4_eq, ← hg5_eq]
      have hc30 : quadraticChar F (1 + (u - 1) / (1 - u)) = 0 := by
        rw [← hchi_g3_nz (1 - u) hne0, hx3]
      rw [hc30]
      constructor
      · rintro (⟨_, h4, h5⟩ | ⟨_, _, h3z, _⟩ | ⟨_, _, h3z, _⟩)
        · exact ⟨h4, h5⟩
        · omega
        · omega
      · rintro ⟨h4, h5⟩; exact Or.inl ⟨Or.inr rfl, h4, h5⟩
    have hx4d : quadraticChar F (g4 u (1 - u)) = 1 ∨ quadraticChar F (g4 u (1 - u)) = -1 := by
      rw [hx4_eq]; rcases quadraticChar_dichotomy hu0 with ha | ha <;> rcases quadraticChar_dichotomy hum1' with hb | hb <;> simp [ha, hb]
    have hx5d := quadraticChar_dichotomy hg5_ne0
    have hP2_sm : P2val u (1 - u) =
        if quadraticChar F (g4 u (1 - u)) = 1 ∧ quadraticChar F (g5 u (1 - u)) = 1 then 32 else 0 := by
      simp only [P2val, hx1, hx3, hx2_eq]
      rcases hx4d with h4 | h4 <;> rcases hx5d with h5 | h5 <;> rw [h4, h5] <;> decide
    refine ⟨by simp [P4val, hx1], by simp [P3val, hx1], ?_, hdz4, hdz2, hdz3⟩
    simp only [hP2_sm, hx4_iff, hx5_iff]
  have hout : ∀ z : F, z ∉ A →
      P4val u z = (if deltaZ u z = 4 then 32 else 0) ∧
      P3val u z = (if deltaZ u z = 3 then 32 else 0) ∧
      P2val u z = (if deltaZ u z = 2 then 32 else 0) := by
    intro z hznA
    rcases hmemA z hznA with ⟨hz0, hzp, hzm, hzs1, hzs2⟩
    have hg1n : g1 u z ≠ 0 := by
      dsimp [g1]; exact mul_ne_zero (neg_ne_zero.mpr hup1) hz0
    have hg2n : g2 u z ≠ 0 := by
      dsimp [g2]; exact mul_ne_zero hz0 (fun h => hzp (by linear_combination h))
    have hg3n : g3 u z ≠ 0 := by
      dsimp [g3]; exact mul_ne_zero hz0 (fun h => hzm (by linear_combination h))
    have hg4n : g4 u z ≠ 0 := by
      rw [hg4_fac]
      exact mul_ne_zero (fun h => hzs1 (by linear_combination h)) (fun h => hzs2 (by linear_combination h))
    have hg5n : g5 u z ≠ 0 := by
      rw [hg5_fac]; exact mul_ne_zero (neg_ne_zero.mpr hphi0) (sub_ne_zero.mpr hzs1)
    have hx1d := quadraticChar_dichotomy hg1n
    have hx2d := quadraticChar_dichotomy hg2n
    have hx3d := quadraticChar_dichotomy hg3n
    have hx4d := quadraticChar_dichotomy hg4n
    have hx5d := quadraticChar_dichotomy hg5n
    have hsp := deltaZ_spec hodd hcard hu hz0
    dsimp only [s] at hg5_eq
    rw [← hchi_g2_nz z hz0, ← hchi_g3_nz z hz0, ← hg4_eq z, ← hg5_eq z] at hsp
    have hneg_x1 : quadraticChar F ((u + 1) / z) = -quadraticChar F (g1 u z) := by
      rw [hchi_g1_nz z hz0]; ring
    have hP4 := P4_outside _ _ _ _ _ hx1d hx2d hx3d hx4d hx5d
    have hP3 := P3_outside _ _ _ _ _ hx1d hx2d hx3d hx4d hx5d
    have hP2 := P2_outside _ _ _ _ _ hx1d hx2d hx3d hx4d hx5d
    refine ⟨?_, ?_, ?_⟩
    · change P4val u z = _; rw [P4val, hP4]
      simp only [← hneg_x1, hsp.2.1]
    · change P3val u z = _; rw [P3val, hP3]
      have h3iff : deltaZ u z = 3 ↔
          (quadraticChar F (g2 u z) = 1 ∧ quadraticChar F ((u + 1) / z) = -1 ∧ quadraticChar F (g3 u z) = -1 ∧
            quadraticChar F (g4 u z) = 1 ∧ quadraticChar F (g5 u z) = 1) ∨
          (quadraticChar F (g2 u z) = -1 ∧ quadraticChar F ((u + 1) / z) = -1 ∧ quadraticChar F (g3 u z) = 1 ∧
            quadraticChar F (g4 u z) = 1 ∧ quadraticChar F (g5 u z) = 1) := by
        rw [hsp.2.2.1]; simp only [hzp, hzm, or_self, false_and, false_or]
      rw [← hneg_x1]; simp only [← h3iff]
    · change P2val u z = _; rw [P2val, hP2]
      rw [← hneg_x1]; simp only [← hsp.2.2.2.1]
  have hsumA : ∀ f : F → ℤ,
      ∑ z ∈ A, f z = f 0 + f (1 + u) + f (1 - u) + f (s - 1) + f (-1 - s) := by
    intro f
    have h1 : (0 : F) ∉ ({1 + u, 1 - u, s - 1, -1 - s} : Finset F) := by
      simp [h0_ne_sp, h0_ne_sm, h0_ne_s1, h0_ne_s2]
    have h2m : (1 + u : F) ∉ ({1 - u, s - 1, -1 - s} : Finset F) := by
      simp [hsp_ne_sm, hsp_ne_s1, hsp_ne_s2]
    have h3m : (1 - u : F) ∉ ({s - 1, -1 - s} : Finset F) := by
      simp [hsm_ne_s1, hsm_ne_s2]
    have h4m : (s - 1 : F) ∉ ({-1 - s} : Finset F) := by
      simp [hs1_ne_s2]
    dsimp [A]
    rw [Finset.sum_insert h1, Finset.sum_insert h2m, Finset.sum_insert h3m, Finset.sum_insert h4m,
      Finset.sum_singleton]
    ring
  have hsplit : ∀ f : F → ℤ, ∑ z : F, f z = (∑ z ∈ Finset.univ \ A, f z) + ∑ z ∈ A, f z :=
    fun f => (Finset.sum_sdiff (Finset.subset_univ A)).symm
  have hsum_ind32 : ∀ k : ℕ,
      ∑ z : F, (if deltaZ u z = k then (32 : ℤ) else 0) =
      32 * ((Finset.univ.filter (fun z : F => deltaZ u z = k)).card : ℤ) := by
    intro k; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  set n0 : ℤ := ((Finset.univ.filter (fun z : F => deltaZ u z = 0)).card : ℤ)
  set n1 : ℤ := ((Finset.univ.filter (fun z : F => deltaZ u z = 1)).card : ℤ)
  set n2 : ℤ := ((Finset.univ.filter (fun z : F => deltaZ u z = 2)).card : ℤ)
  set n3 : ℤ := ((Finset.univ.filter (fun z : F => deltaZ u z = 3)).card : ℤ)
  set n4 : ℤ := ((Finset.univ.filter (fun z : F => deltaZ u z = 4)).card : ℤ)
  rcases P4_P3_P2_sums hodd hcard hu with ⟨hP4sum, hP3sum, hP2sum⟩
  have hn4_eq : 32 * n4 = (3 : ℤ) ^ n + 1 + Gamma4 u := by
    have h1 : ∑ z : F, P4val u z = ∑ z : F, (if deltaZ u z = 4 then (32 : ℤ) else 0) := by
      rw [hsplit (P4val u), hsplit (fun z => if deltaZ u z = 4 then (32 : ℤ) else 0)]
      have hl : ∑ z ∈ Finset.univ \ A, P4val u z =
          ∑ z ∈ Finset.univ \ A, (if deltaZ u z = 4 then (32 : ℤ) else 0) :=
        Finset.sum_congr rfl fun z hz => (hout z (Finset.mem_sdiff.mp hz).2).1
      have hr : ∑ z ∈ A, P4val u z = 0 := by
        rw [hsumA]; simp [hP0.1, hPs1.1, hPs2.1, hPsp.1, hPsm.1]
      have hr2 : ∑ z ∈ A, (if deltaZ u z = 4 then (32 : ℤ) else 0) = 0 := by
        rw [hsumA]; simp [hP0.2.2.2.1, hPs1.2.2.2.1, hPs2.2.2.2.1, hPsp.2.2.2.1, hPsm.2.2.2.1]
      rw [hl, hr, hr2]
    rw [hsum_ind32 4] at h1
    linarith
  have heps_sum :
      (if quadraticChar F u = quadraticChar F (u + 1) ∧ quadraticChar F ((u + 1) * s + (u - 1) ^ 2) = -1 then (32 : ℤ) else 0) +
      (if quadraticChar F u = quadraticChar F (u - 1) ∧ quadraticChar F ((1 - u) * s + (u + 1) ^ 2) = -1 then (32 : ℤ) else 0) =
      32 * epsNH u := by
    have hdisj : ¬ ((quadraticChar F u = quadraticChar F (u + 1) ∧ quadraticChar F ((u + 1) * s + (u - 1) ^ 2) = -1) ∧
        (quadraticChar F u = quadraticChar F (u - 1) ∧ quadraticChar F ((1 - u) * s + (u + 1) ^ 2) = -1)) := by
      rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
      rw [ha] at hb
      rcases quadraticChar_dichotomy hup1 with h | h <;> rw [← hb, h] at hprod <;> omega
    dsimp only [s]
    by_cases ha : quadraticChar F u = quadraticChar F (u + 1) ∧ quadraticChar F ((u + 1) * sqrtChi F (1 - u ^ 2) + (u - 1) ^ 2) = -1 <;>
    by_cases hb : quadraticChar F u = quadraticChar F (u - 1) ∧ quadraticChar F ((1 - u) * sqrtChi F (1 - u ^ 2) + (u + 1) ^ 2) = -1
    · exact False.elim (hdisj ⟨ha, hb⟩)
    · rw [if_pos ha, if_neg hb]; unfold epsNH; rw [if_pos (Or.inl ha)]; ring
    · rw [if_neg ha, if_pos hb]; unfold epsNH; rw [if_pos (Or.inr hb)]; ring
    · rw [if_neg ha, if_neg hb]; unfold epsNH; rw [if_neg (not_or.mpr ⟨ha, hb⟩)]; ring
  have hn3_eq : 16 * (n3 - epsNH u) = (3 : ℤ) ^ n + 1 + 2 * Gamma3 u - Gamma4 u := by
    have h1 : ∑ z : F, P3val u z =
        (∑ z : F, (if deltaZ u z = 3 then (32 : ℤ) else 0)) - 32 * epsNH u := by
      rw [hsplit (P3val u), hsplit (fun z => if deltaZ u z = 3 then (32 : ℤ) else 0)]
      have hl : ∑ z ∈ Finset.univ \ A, P3val u z =
          ∑ z ∈ Finset.univ \ A, (if deltaZ u z = 3 then (32 : ℤ) else 0) :=
        Finset.sum_congr rfl fun z hz => (hout z (Finset.mem_sdiff.mp hz).2).2.1
      have hr : ∑ z ∈ A, P3val u z = 0 := by
        rw [hsumA]; simp [hP0.2.1, hPs1.2.1, hPs2.2.1, hPsp.2.1, hPsm.2.1]
      have hr2 : ∑ z ∈ A, (if deltaZ u z = 3 then (32 : ℤ) else 0) = 32 * epsNH u := by
        rw [hsumA]
        simp only [if_neg hP0.2.2.2.2.1, if_neg hPs1.2.2.2.2.1, if_neg hPs2.2.2.2.2.1,
          hPsp.2.2.2.2.2, hPsm.2.2.2.2.2]
        linarith [heps_sum]
      rw [hl, hr, hr2]; ring
    rw [hsum_ind32 3] at h1
    linarith
  have hn2_eq : 4 * n2 = (3 : ℤ) ^ n - 7 - Gamma3 u - 4 * epsNH u := by
    have h1 : ∑ z : F, P2val u z =
        (∑ z : F, (if deltaZ u z = 2 then (32 : ℤ) else 0)) +
        (20 + 8 * quadraticChar F (u + 1) + 32 * epsNH u) := by
      rw [hsplit (P2val u), hsplit (fun z => if deltaZ u z = 2 then (32 : ℤ) else 0)]
      have hl : ∑ z ∈ Finset.univ \ A, P2val u z =
          ∑ z ∈ Finset.univ \ A, (if deltaZ u z = 2 then (32 : ℤ) else 0) :=
        Finset.sum_congr rfl fun z hz => (hout z (Finset.mem_sdiff.mp hz).2).2.2
      have hr : ∑ z ∈ A, P2val u z = 20 + 8 * quadraticChar F (u + 1) + 32 * epsNH u := by
        rw [hsumA, hP0.2.2.1, hPs1.2.2.1, hPs2.2.2.1, hPsp.2.2.1, hPsm.2.2.1]
        linarith [heps_sum]
      have hr2 : ∑ z ∈ A, (if deltaZ u z = 2 then (32 : ℤ) else 0) = 0 := by
        rw [hsumA]; simp [hP0.2.2.2.2.2, hPs1.2.2.2.2.2, hPs2.2.2.2.2.2, hPsp.2.2.2.2.1, hPsm.2.2.2.2.1]
      rw [hl, hr, hr2]; ring
    rw [hsum_ind32 2] at h1
    linarith
  rcases deltaZ_totals hodd hcard hu with ⟨htot0, htot1⟩
  have h1le : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have how : ∀ i : ℕ, (omegaNH n u i : ℚ) = ((3 : ℚ) ^ n - 1) *
      ((((Finset.univ.filter (fun z : F => deltaZ u z = i)).card : ℤ) : ℚ)) := by
    intro i
    rw [omegaNH_eq_mul_deltaZ_card hodd hcard hu i, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_pow]
    norm_num
  have hq4 : (32 : ℚ) * (n4 : ℚ) = (3 : ℚ) ^ n + 1 + (Gamma4 u : ℚ) := by exact_mod_cast hn4_eq
  have hq3 : (16 : ℚ) * ((n3 : ℚ) - (epsNH u : ℚ)) = (3 : ℚ) ^ n + 1 + 2 * (Gamma3 u : ℚ) - (Gamma4 u : ℚ) := by exact_mod_cast hn3_eq
  have hq2 : (4 : ℚ) * (n2 : ℚ) = (3 : ℚ) ^ n - 7 - (Gamma3 u : ℚ) - 4 * (epsNH u : ℚ) := by exact_mod_cast hn2_eq
  have hqt0 : (n0 : ℚ) + (n1 : ℚ) + (n2 : ℚ) + (n3 : ℚ) + (n4 : ℚ) = (3 : ℚ) ^ n := by
    dsimp [n0, n1, n2, n3, n4]; exact_mod_cast htot0
  have hqt1 : (n1 : ℚ) + 2 * (n2 : ℚ) + 3 * (n3 : ℚ) + 4 * (n4 : ℚ) = (3 : ℚ) ^ n := by
    dsimp [n1, n2, n3, n4]; exact_mod_cast htot1
  have hn4_q : (n4 : ℚ) = ((3 : ℚ) ^ n + 1 + (Gamma4 u : ℚ)) / 32 := by linarith
  have hn3_q : (n3 : ℚ) = (epsNH u : ℚ) + ((3 : ℚ) ^ n + 1 + 2 * (Gamma3 u : ℚ) - (Gamma4 u : ℚ)) / 16 := by linarith
  have hn2_q : (n2 : ℚ) = -(epsNH u : ℚ) + ((3 : ℚ) ^ n - 7 - (Gamma3 u : ℚ)) / 4 := by linarith
  have hn1_q : (n1 : ℚ) = 3 - (epsNH u : ℚ) + (3 * (3 : ℚ) ^ n + 3 + 2 * (Gamma3 u : ℚ) + (Gamma4 u : ℚ)) / 16 := by linarith
  have hn0_q : (n0 : ℚ) = -1 + (epsNH u : ℚ) + (5 * (3 * (3 : ℚ) ^ n) - 17 - (Gamma4 u : ℚ)) / 32 := by linarith
  have hpow : (3 : ℚ) ^ (n + 1) = 3 * (3 : ℚ) ^ n := by rw [pow_succ]; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [how 0, hpow]; exact congrArg (((3 : ℚ) ^ n - 1) * ·) hn0_q
  · rw [how 1, hpow]; exact congrArg (((3 : ℚ) ^ n - 1) * ·) hn1_q
  · rw [how 2]; exact congrArg (((3 : ℚ) ^ n - 1) * ·) hn2_q
  · rw [how 3]; exact congrArg (((3 : ℚ) ^ n - 1) * ·) hn3_q
  · rw [how 4]; linear_combination ((3 : ℚ) ^ n - 1) * hn4_q

end Audit.A3391
