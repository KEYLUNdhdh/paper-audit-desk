import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s8

def evalT {F : Type} [Field F] {k : ℕ} (a : Fin k → F) (h t : ℕ) (η x : F) : F :=
  (∑ i, a i * x ^ i.val) + η * (∑ i, if i.val = h then a i else 0) * x ^ (k - 1 + t)

def TGRS {F : Type} [Field F] {n k : ℕ} (α v : Fin n → F) (t h : ℕ) (η : F) : Set (Fin n → F) :=
  {w | ∃ a : Fin k → F, ∀ i, w i = v i * evalT a h t η (α i)}

def Orth {F : Type} [Field F] {n : ℕ} (C : Set (Fin n → F)) : Set (Fin n → F) :=
  {w | ∀ c ∈ C, ∑ i, w i * c i = 0}

def SelfDual {F : Type} [Field F] {n : ℕ} (C : Set (Fin n → F)) : Prop :=
  C = Orth C

def IsMDS {F : Type} [Field F] {n k : ℕ} (C : Set (Fin n → F)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → n + 1 - k ≤ Nat.card {i // c i ≠ 0}

def claim_1 : Prop :=
  ∀ (s m t : ℕ) (F : Type) [Field F] [Fintype F],
    0 < s → 0 < m → 0 < t → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    Nat.card F = 2 ^ m →
    ∀ (S : Subfield F), Nat.card S = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → F), Function.Injective α →
      (∀ x : F, x ∈ S ↔ ∃ i, α i = x) →
      ∀ (η : F), η ≠ 0 → η ∉ S →
      ∀ (v : Fin (2 ^ s) → F),
        (∀ i, v i = ∑ j ∈ Finset.univ.erase i, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹) →
        SelfDual (TGRS (k := 2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η) ∧
        IsMDS (n := 2 ^ s) (k := 2 ^ (s - 1)) (TGRS (k := 2 ^ (s - 1)) α v t (2 ^ (s - 1) - t) η)

end Audit.A3782s8
