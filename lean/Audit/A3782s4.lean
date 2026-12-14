import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s4

def TwEval (F : Type) [Field F] (k t h : ℕ) (η : F) (a : Fin k → F) (x : F) : F :=
  (∑ i : Fin k, a i * x ^ i.val) + η * (∑ i : Fin k, if i.val = h then a i * x ^ (k - 1 + t) else 0)

def CodeSet (F : Type) [Field F] (n k t h : ℕ) (η : F) (α v : Fin n → F) : Set (Fin n → F) :=
  {c | ∃ a : Fin k → F, ∀ j : Fin n, c j = v j * TwEval F k t h η a (α j)}

def Uval (F : Type) [Field F] (n : ℕ) (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ \ {i}, (α i - α j)⁻¹

def Lval (F : Type) [Field F] (n : ℕ) (α : Fin n → F) (m : ℤ) : F :=
  ∑ l : Fin n, Uval F n α l * (α l) ^ (((n : ℤ) - 1) + m)

def TildeLVal (F : Type) [Field F] (n k t h : ℕ) (α : Fin n → F) (η : F) : F :=
  (∑ m ∈ Finset.Icc 1 (k - h - 1), Lval F n α (m : ℤ) * Lval F n α (((k + t - h - 1 - m : ℕ) : ℤ))) -
    η⁻¹ * (1 + η * Lval F n α (((k + t - h - 1 : ℕ) : ℤ)))

def HEntry (F : Type) [Field F] (n k t h : ℕ) (η : F) (α v : Fin n → F) (r : ℕ) (j : Fin n) : F :=
  (Uval F n α j / v j) *
    (if r ≤ n - (k + t + 1) then (α j) ^ r
     else if r = n - (k + t + 1) + 1 then
       ((α j) ^ (n - (h + 1)) -
         ∑ m ∈ Finset.Icc 1 (k - h - 1), Lval F n α (m : ℤ) * (α j) ^ (n - (h + 1) - m) +
         TildeLVal F n k t h α η * (α j) ^ (n - (k + t)))
     else
       ((α j) ^ (n - (k + t - 1) + (r - (n - (k + t + 1) + 2))) -
         Lval F n α (((r - (n - (k + t + 1) + 1) : ℕ) : ℤ)) * (α j) ^ (n - (k + t))))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k t h : ℕ),
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r) →
    Fintype.card F = q →
    0 < n → 0 < k → 0 < t → h < k → k + t ≤ n → k ≤ q →
    ∀ (α v : Fin n → F), Function.Injective α → (∀ i : Fin n, v i ≠ 0) →
    ∀ η : F, η ≠ 0 →
      (∀ mi : ℤ, ∀ j : Fin n, Lval F n α mi = ∑ l : Fin n, Uval F n α l * (α l) ^ (((n : ℤ) - 1) + mi)) →
      (∀ i : Fin n, Uval F n α i = ∏ j ∈ Finset.univ \ {i}, (α i - α j)⁻¹) →
      ∀ c : Fin n → F,
        c ∈ CodeSet F n k t h η α v ↔
          ∀ r : ℕ, r < n - k → ∑ j : Fin n, HEntry F n k t h η α v r j * c j = 0

end Audit.A3782s4
