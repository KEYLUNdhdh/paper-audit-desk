import Mathlib

set_option autoImplicit false

namespace Audit.A3075s4

noncomputable def linEval (p m n : ℕ) [Fact p.Prime] (a : Fin n → GaloisField p (m * n)) (x : GaloisField p (m * n)) : GaloisField p (m * n) :=
  ∑ i, a i * x ^ ((p ^ m) ^ i.val)

noncomputable def traceToBase (p m n : ℕ) [Fact p.Prime] (y : GaloisField p (m * n)) : GaloisField p (m * n) :=
  ∑ i ∈ Finset.range n, y ^ ((p ^ m) ^ i)

noncomputable def twistedCode (p m n k s h : ℕ) [Fact p.Prime] (hn : 0 < n) (η : GaloisField p (m * n)) : Set (Fin n → GaloisField p (m * n)) :=
  {a | ∃ b : ℕ → GaloisField p (m * n), a = (∑ t ∈ Finset.range k, Pi.single (⟨s * t % n, Nat.mod_lt _ hn⟩ : Fin n) (b t)) + Pi.single (⟨s * k % n, Nat.mod_lt _ hn⟩ : Fin n) (η * (b 0) ^ ((p ^ m) ^ h))}

noncomputable def delsarteDual (p m n : ℕ) [Fact p.Prime] (C : Set (Fin n → GaloisField p (m * n))) : Set (Fin n → GaloisField p (m * n)) :=
  {f | ∀ g ∈ C, traceToBase p m n (∑ i, f i * g i) = 0}

def codesEquivalent (p m n : ℕ) [Fact p.Prime] (C C' : Set (Fin n → GaloisField p (m * n))) : Prop :=
  ∃ L1 L2 : Fin n → GaloisField p (m * n),
    Function.Bijective (linEval p m n L1) ∧
    Function.Bijective (linEval p m n L2) ∧
    ∃ i, i < m ∧ ∀ c, (c ∈ C' ↔ ∃ a ∈ C, linEval p m n c = linEval p m n L1 ∘ linEval p m n (fun j => (a j) ^ (p ^ i)) ∘ linEval p m n L2)

def claim_1 : Prop :=
  ∀ (p m n k s h : ℕ) [Fact p.Prime] (hn : 0 < n),
    0 < m →
    0 < k →
    0 < s →
    0 < h →
    h < n →
    k < n →
    Nat.Coprime n s →
    ∀ η : GaloisField p (m * n),
      (∏ j ∈ Finset.range n, η ^ ((p ^ m) ^ (s * j))) ≠ (-1 : GaloisField p (m * n)) ^ (n * k) →
      codesEquivalent p m n
        (delsarteDual p m n (twistedCode p m n k s h hn η))
        (twistedCode p m n (n - k) s (n - h) hn (-η))

end Audit.A3075s4
