import Mathlib

set_option autoImplicit false

namespace Audit.A2892s14

structure QnElem (n D Cval : ℤ) where
  α : ℤ
  β : ℤ
  γ : ℤ
  r : ℤ
  s : ℤ
  hα : 0 < α
  hγ : 0 < γ
  hdisc : β ^ 2 - 4 * (n * α) * γ = D
  hgcd : Int.gcd r (n * s) = 1
  hval : (n * α) * r ^ 2 + β * r * (n * s) + γ * (n * s) ^ 2 = n * Cval

structure QnhElem (n h np D Cval : ℤ) where
  α : ℤ
  β : ℤ
  γ : ℤ
  r : ℤ
  s : ℤ
  hα : 0 < α
  hγ : 0 < (γ : ℚ) / (h : ℚ)
  hdisc : (β : ℚ) ^ 2 - 4 * (n : ℚ) * (α : ℚ) * ((γ : ℚ) / (h : ℚ)) = (D : ℚ)
  hcong : γ ≡ α [ZMOD h]
  hgcd : Int.gcd r (np * s) = 1
  hval : (n : ℚ) * (α : ℚ) * (r : ℚ) ^ 2 + (β : ℚ) * (r : ℚ) * ((n : ℚ) * (s : ℚ)) + ((γ : ℚ) / (h : ℚ)) * ((n : ℚ) * (s : ℚ)) ^ 2 = (Cval : ℚ)

def ReachN {n D Cval : ℤ} (x y : QnElem n D Cval) : Prop :=
  ∃ a b c d : ℤ, a * d - b * c = 1 ∧ n ∣ c ∧
    n * y.α = (n * x.α) * a ^ 2 + x.β * a * c + x.γ * c ^ 2 ∧
    y.β = 2 * (n * x.α) * a * b + x.β * (a * d + b * c) + 2 * x.γ * c * d ∧
    y.γ = (n * x.α) * b ^ 2 + x.β * b * d + x.γ * d ^ 2 ∧
    y.r = d * x.r - b * (n * x.s) ∧
    n * y.s = -c * x.r + a * (n * x.s)

def ReachH {n h np D Cval : ℤ} (x y : QnhElem n h np D Cval) : Prop :=
  ∃ a b c d : ℤ, a * d - np * b * c = 1 ∧ a * c ≡ b * d [ZMOD h] ∧
    n * y.α = n * (x.α * a ^ 2 + x.β * a * c + np * x.γ * c ^ 2) ∧
    y.β = 2 * np * x.α * a * b + x.β * (a * d + np * b * c) + 2 * x.γ * np * c * d ∧
    (y.γ : ℚ) = ((np * x.α * b ^ 2 + x.β * b * d + x.γ * d ^ 2 : ℤ) : ℚ) ∧
    y.r = x.r * a + np * x.s * b ∧
    y.s = x.r * c + x.s * d

def OrbitN (n D Cval : ℤ) : Type :=
  {S : Set (QnElem n D Cval) // ∃ x : QnElem n D Cval, S = {y | ReachN x y}}

def OrbitH (n h np D Cval : ℤ) : Type :=
  {S : Set (QnhElem n h np D Cval) // ∃ x : QnhElem n h np D Cval, S = {y | ReachH x y}}

def MSetA (n D Cval : ℤ) : Type :=
  {m : ℤ // 0 ≤ m ∧ m < 2 * n * Cval ∧ m ^ 2 ≡ D [ZMOD 4 * n * Cval]}

def MSetB (n np D Cval : ℤ) : Type :=
  {m : ℤ // 0 ≤ m ∧ m < 2 * n * Cval ∧ m ^ 2 ≡ D + 4 * Cval ^ 2 * np [ZMOD 4 * n * Cval]}

def claim_1 : Prop :=
  (∀ n D Cval : ℤ, 1 ≤ n → D < 0 → 0 < Cval →
    Nonempty (MSetA n D Cval ≃ OrbitN n D Cval)) ∧
  (∀ n h np D Cval : ℤ, 1 ≤ n → 0 < h → h ∣ n → h ∣ (24 : ℤ) → n = h * np →
    Int.gcd (np - 1) h = 1 → D < 0 → 0 < Cval →
    Nonempty (MSetB n np D Cval ≃ OrbitH n h np D Cval))

end Audit.A2892s14
