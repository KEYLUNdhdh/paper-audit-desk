import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s6

def TwEval (F : Type) [Field F] (k t h : ℕ) (η : F) (a : Fin k → F) (x : F) : F :=
  (∑ i : Fin k, a i * x ^ i.val) + η * (∑ i : Fin k, if i.val = h then a i * x ^ (k - 1 + t) else 0)

def CodeSet (F : Type) [Field F] (n k t h : ℕ) (η : F) (α v : Fin n → F) : Set (Fin n → F) :=
  {c | ∃ a : Fin k → F, ∀ j : Fin n, c j = v j * TwEval F k t h η a (α j)}

def DualSet (F : Type) [Field F] (n k t h : ℕ) (η : F) (α v : Fin n → F) : Set (Fin n → F) :=
  {c | ∀ d : Fin n → F, d ∈ CodeSet F n k t h η α v → ∑ j : Fin n, c j * d j = 0}

def IsSelfDual (F : Type) [Field F] (n k t h : ℕ) (η : F) (α v : Fin n → F) : Prop :=
  ∀ c : Fin n → F, c ∈ CodeSet F n k t h η α v ↔ c ∈ DualSet F n k t h η α v

def Uval (F : Type) [Field F] (n : ℕ) (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ \ {i}, (α i - α j)⁻¹

def SigmaVal (F : Type) [Field F] (n : ℕ) (α : Fin n → F) (i : ℕ) : F :=
  (-1 : F) ^ (n - i) *
    ∑ I ∈ Finset.powersetCard (n - i) Finset.univ, ∏ j ∈ I, α j

def Conditions123 (F : Type) [Field F] (n k t h : ℕ) (η : F) (α v : Fin n → F) : Prop :=
  (h + t = k) ∧
    (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / Uval F n α i = lam) ∧
    ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → SigmaVal F n α (n - m) = 0) ∧
      2 - η * SigmaVal F n α (n - (2 * t - 1)) = 0)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k t h : ℕ),
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r) →
    Fintype.card F = q →
    n = 2 * k → 4 ≤ k → 1 ≤ t → k - 1 + t ≤ n →
    ∀ (α v : Fin n → F), Function.Injective α → (∀ i : Fin n, v i ≠ 0) →
    ∀ η : F, η ≠ 0 →
      ((Conditions123 F n k t h η α v → IsSelfDual F n k t h η α v) ∧
        ((h ≥ t ∧ IsSelfDual F n k t h η α v) → Conditions123 F n k t h η α v))

end Audit.A3782s6
