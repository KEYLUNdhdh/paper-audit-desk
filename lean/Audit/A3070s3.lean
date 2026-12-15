import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s3

noncomputable def psiC (p : ℕ) (Fr : Type) [Field Fr] [CharP Fr p]
    [Algebra (ZMod p) Fr] [Module.Finite (ZMod p) Fr] [Module.Free (ZMod p) Fr]
    (x : Fr) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (Algebra.trace (ZMod p) Fr x).val

def C0sub {Fr : Type} [Field Fr] (α : Frˣ) (N : ℕ) : Subgroup Frˣ :=
  Subgroup.zpowers (α ^ N)

noncomputable instance fintypeC0sub {Fr : Type} [Field Fr] [Fintype Fr]
    (α : Frˣ) (N : ℕ) : Fintype ↥(C0sub α N) :=
  Fintype.ofFinite ↥(C0sub α N)

noncomputable def codeWeight (Fq Fr : Type) [Field Fq] [Field Fr] [Algebra Fq Fr]
    [Module.Finite Fq Fr] [Module.Free Fq Fr] (n u : ℕ)
    (g : Fin u → Frˣ) (a : Fin u → Fr) : ℕ :=
  Nat.card {t : Fin n // Algebra.trace Fq Fr
    (∑ i : Fin u, a i * (((g i ^ t.val) : Frˣ) : Fr)) ≠ 0}

def claim_1 : Prop :=
  ∀ (p s m q r u : ℕ) (Fq Fr : Type) [Field Fq] [Field Fr] [Fintype Fq] [Fintype Fr]
    [DecidableEq Fq] [DecidableEq Fr] [Algebra Fq Fr]
    [Module.Finite Fq Fr] [Module.Free Fq Fr]
    [Algebra (ZMod p) Fq] [Module.Finite (ZMod p) Fq] [Module.Free (ZMod p) Fq]
    [Algebra (ZMod p) Fr] [Module.Finite (ZMod p) Fr] [Module.Free (ZMod p) Fr]
    [CharP Fq p] [CharP Fr p],
    Nat.Prime p → 0 < s → 0 < m → q = p ^ s → r = q ^ m →
    Fintype.card Fq = q → Fintype.card Fr = r →
    ∀ (α : Frˣ) (n_i N_i : Fin u → ℕ) (g : Fin u → Frˣ) (a : Fin u → Fr),
      orderOf α = r - 1 →
      (∀ i : Fin u, orderOf (g i) = n_i i) →
      (∀ i : Fin u, r - 1 = n_i i * N_i i) →
      (∀ i j : Fin u, i ≠ j → Nat.Coprime (n_i i) (n_i j)) →
      (codeWeight Fq Fr (∏ i : Fin u, n_i i) u g a : ℂ) =
        ((q : ℂ) - 1) * (∏ i : Fin u, n_i i : ℂ) / (q : ℂ) -
          (1 / (q : ℂ)) * ∑ y : Fqˣ, ∏ i : Fin u,
            ∑ x : C0sub α (N_i i),
              psiC p Fr (algebraMap Fq Fr (y : Fq) * a i * (((x : Frˣ)) : Fr))

end Audit.A3070s3
