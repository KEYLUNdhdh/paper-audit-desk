import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s81

open Polynomial
noncomputable def hamming {F : Type} [Field F] [DecidableEq F] (D : Finset F) (u v : Polynomial F) : ℕ :=
  (D.filter (fun a => Polynomial.eval a u ≠ Polynomial.eval a v)).card
noncomputable def distRS {F : Type} [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (u : Polynomial F) : ℕ :=
  sInf { d : ℕ | ∃ v : Polynomial F, v.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) ∧ d = hamming D u v }
def esym {F : Type} [Field F] [DecidableEq F] {N : ℕ} (x : Fin N → F) (s : ℕ) : F :=
  ∑ S ∈ Finset.univ.powersetCard s, ∏ i ∈ S, x i
def claim_1 : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (p n k m : ℕ) [Fact p.Prime] [CharP F p]
    (D : Finset F) (u : Polynomial F) (b : ℕ → F),
    D.card = n → 0 < n → 1 ≤ k → k ≤ n → m ≤ n - k →
    u.Monic → u.degree = ((k + m : ℕ) : WithBot ℕ) →
    (∀ t : ℕ, 1 ≤ t → t ≤ m → u.coeff (k + m - t) = (-1 : F) ^ t * b t) →
    (distRS D k u = n - (k + m) ↔
      ∃ (v : Polynomial F) (x : Fin (k + m) → F),
        v.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) ∧
        u - v = ∏ i, (Polynomial.X - Polynomial.C (x i)) ∧
        Function.Injective x ∧ ∀ i, x i ∈ D) ∧
    ((∃ (v : Polynomial F) (x : Fin (k + m) → F),
        v.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) ∧
        u - v = ∏ i, (Polynomial.X - Polynomial.C (x i)) ∧
        Function.Injective x ∧ ∀ i, x i ∈ D) ↔
      ∃ x : Fin (k + m) → F,
        Function.Injective x ∧ (∀ i, x i ∈ D) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ m → esym x t = b t)

end Audit.A3348s81
