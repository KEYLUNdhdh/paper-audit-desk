import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s17

open Classical

def cDerivative {F : Type*} [AddGroup F] [Mul F] (c : F) (a : F) (G : F → F) (x : F) : F :=
  G (x + a) - c * G x

def isPcN {F : Type*} [AddCommGroup F] [Mul F] (c : F) (G : F → F) : Prop :=
  ∀ a : F, Function.Bijective (cDerivative c a G)

def cDiffUniformityLE {F : Type*} [AddCommGroup F] [Mul F] [Fintype F]
    (c : F) (G : F → F) (δ : ℕ) : Prop :=
  ∀ a b : F, (Finset.filter (fun x => cDerivative c a G x = b) Finset.univ).card ≤ δ

def isAPcN {F : Type*} [AddCommGroup F] [Mul F] [Fintype F]
    (c : F) (G : F → F) : Prop :=
  cDiffUniformityLE c G 2 ∧ ¬ cDiffUniformityLE c G 1

def isTwoToOneOn {α β : Type*} [Fintype α] (f : α → β) (s : Finset α) : Prop :=
  ∀ y ∈ s.image f, (Finset.filter (fun x => x ∈ s ∧ f x = y) Finset.univ).card = 2

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (m n : ℕ) [NeZero m] [NeZero n]
    (Fq Fqn : Type*) [Field Fq] [Field Fqn] [Fintype Fq] [Fintype Fqn]
    [Algebra Fq Fqn]
    (hFq : Fintype.card Fq = p ^ m)
    (hFqn : Fintype.card Fqn = (p ^ m) ^ n)
    (u : Fq) (hu : u ≠ 0)
    (c : Fq) (hc : c ≠ 1)
    (ϕ : Fqn →ₗ[Fq] Fqn)
    (g : Polynomial Fqn)
    (t : ℕ) (d : Fin t → ℕ)
    (hd_div : ∀ i, d i ∣ (p ^ m - 1))
    (hd_range : ∀ i, 1 ≤ d i ∧ d i ≤ p ^ m - 1),
    let q := p ^ m
    let u_Fqn := algebraMap Fq Fqn u
    let c_Fqn := algebraMap Fq Fqn c
    let J : Finset Fqn := Finset.image (fun x : Fqn => x ^ q - x) Finset.univ
    let F : Fqn → Fqn := fun x =>
      u_Fqn * ϕ x + ∑ i : Fin t, (g.eval (x ^ q - x)) ^ ((q ^ n - 1) / d i)
    let Fq_sub : Finset Fqn := Finset.image (algebraMap Fq Fqn) Finset.univ
    ((isPcN c_Fqn F ↔
        (Finset.filter (fun x => ϕ x = 0) Fq_sub = {0}) ∧
        (∀ y ∈ J, ∃! x ∈ J, ϕ x = y)) ∧
     (q = 2 ^ m →
      isTwoToOneOn (fun x : Fq => (ϕ (algebraMap Fq Fqn x))) Finset.univ →
      (∀ y ∈ J, ∃! x ∈ J, ϕ x = y) →
      isAPcN c_Fqn F))

end Audit.A3475s17
