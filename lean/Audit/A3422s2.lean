import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s2

def RamseyProp {D : Type} (T : ∀ n : ℕ, (Fin n → D) → (Fin n → D) → Prop) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, ∀ p : Fin n → D, ∀ H : Finset D,
    ∃ S : Finset D, ∀ χ : (Fin n → D) → Fin k,
      ∃ e : D → D, Function.Injective e ∧ (∀ x : D, x ∈ H → e x ∈ S) ∧
        ∃ col : Fin k, ∀ t : Fin n → D,
          (∀ j : Fin n, ∃ x : D, x ∈ H ∧ e x = t j) → T n t p → χ t = col
def IsOrdRam {D : Type} (T : ∀ n : ℕ, (Fin n → D) → (Fin n → D) → Prop)
    (lt : D → D → Prop) : Prop :=
  (∀ x y : D, x ≠ y → lt x y ∨ lt y x) ∧ RamseyProp T
def ProdType {m : ℕ} {D : Fin m → Type}
    (T : ∀ i : Fin m, ∀ n : ℕ, (Fin n → D i) → (Fin n → D i) → Prop)
    {n : ℕ} (t a : Fin n → ∀ i : Fin m, D i) : Prop :=
  ∀ i : Fin m, T i n (fun j => t j i) (fun j => a j i)
def claim_1 : Prop :=
  ∀ (m : ℕ) (D : Fin m → Type),
    ∀ (T : ∀ i : Fin m, ∀ n : ℕ, (Fin n → D i) → (Fin n → D i) → Prop),
    ∀ (lt : ∀ i : Fin m, D i → D i → Prop),
    (∀ i : Fin m, IsOrdRam (T i) (lt i)) →
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, ∀ a : Fin n → ∀ i : Fin m, D i,
    ∀ F : ∀ i : Fin m, Finset (D i),
    ∃ S : ∀ i : Fin m, Finset (D i),
      ∀ χ : (Fin n → ∀ i : Fin m, D i) → Fin k,
        ∃ e : ∀ i : Fin m, D i → D i,
          (∀ i : Fin m, Function.Injective (e i)) ∧
          (∀ i : Fin m, ∀ x : D i, x ∈ F i → e i x ∈ S i) ∧
          ∃ col : Fin k, ∀ t : Fin n → ∀ i : Fin m, D i,
            (∀ j : Fin n, ∀ i : Fin m, ∃ x : D i, x ∈ F i ∧ e i x = t j i) →
            ProdType T t a → χ t = col

end Audit.A3422s2
