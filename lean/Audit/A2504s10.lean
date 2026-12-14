import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s10

noncomputable def leeZ4 (a : ZMod 4) : ℕ :=
  if a = 0 then 0 else if a = 2 then 2 else 1

noncomputable def leeWeight {r s : ℕ} (c : (Fin r → ZMod 4) × (Fin s → ZMod 4)) : ℕ :=
  (∑ i, leeZ4 (c.1 i)) + (∑ j, leeZ4 (c.2 j))

noncomputable def rotVec {n : ℕ} [NeZero n] (k : ℕ) (v : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun i => v ⟨(i.val + n - k % n) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

noncomputable def shiftPair (k : ℕ) (c : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :
    (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4) :=
  (rotVec k c.1, rotVec k c.2)

noncomputable def grayZ4 (a : ZMod 4) : Fin 2 → ZMod 2 :=
  if a = 1 then ![0, 1] else if a = 2 then ![1, 1] else if a = 3 then ![1, 0] else ![0, 0]

noncomputable def grayPair (c : (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :
    (Fin 1 → Fin 2 → ZMod 2) × (Fin 7 → Fin 2 → ZMod 2) :=
  (fun i => grayZ4 (c.1 i), fun j => grayZ4 (c.2 j))

noncomputable def genVec (f2 g2 l : Polynomial (ZMod 4)) :
    (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4) :=
  (fun i => l.coeff i.val, fun j => (f2 + 2 * g2).coeff j.val)

noncomputable def S3Set (f2 g2 l : Polynomial (ZMod 4)) :
    Set ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :=
  {y | ∃ i : ℕ, i ≤ 3 ∧ y = shiftPair i (genVec f2 g2 l)}

noncomputable def codeSub (f2 g2 l : Polynomial (ZMod 4)) :
    Submodule (ZMod 4) ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)) :=
  Submodule.span (ZMod 4) (S3Set f2 g2 l)

noncomputable def coeffCode (f2 g2 l : Polynomial (ZMod 4)) (a : Fin 4 → ZMod 4) :
    (Fin 1 → ZMod 4) × (Fin 7 → ZMod 4) :=
  ∑ i, a i • shiftPair i.val (genVec f2 g2 l)

noncomputable def enumSum (f2 g2 l : Polynomial (ZMod 4)) : Polynomial (Polynomial ℤ) :=
  ∑ a : Fin 4 → ZMod 4,
    Polynomial.C (Polynomial.X ^ leeWeight (coeffCode f2 g2 l a)) *
      Polynomial.X ^ (16 - leeWeight (coeffCode f2 g2 l a))

noncomputable def claim_1 : Prop :=
  ∃ f2 g2 l : Polynomial (ZMod 4),
    l = 1 ∧
    f2 = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3 ∧
    g2 = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3 ∧
    f2 + 2 * g2 = 3 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1 ∧
    (∀ c ∈ codeSub f2 g2 l, ∃ a : Fin 4 → ZMod 4, c = coeffCode f2 g2 l a) ∧
    shiftPair 0 (genVec f2 g2 l) = (![1], ![1, 3, 2, 3, 0, 0, 0]) ∧
    shiftPair 1 (genVec f2 g2 l) = (![1], ![0, 1, 3, 2, 3, 0, 0]) ∧
    shiftPair 2 (genVec f2 g2 l) = (![1], ![0, 0, 1, 3, 2, 3, 0]) ∧
    shiftPair 3 (genVec f2 g2 l) = (![1], ![0, 0, 0, 1, 3, 2, 3]) ∧
    Nat.card (codeSub f2 g2 l) = 4 ^ 4 ∧
    Nat.card (codeSub f2 g2 l) = 2 ^ 8 ∧
    (∀ c ∈ codeSub f2 g2 l, c ≠ 0 → 6 ≤ leeWeight c) ∧
    (∃ c ∈ codeSub f2 g2 l, leeWeight c = 6) ∧
    Nat.card (grayPair '' (codeSub f2 g2 l : Set ((Fin 1 → ZMod 4) × (Fin 7 → ZMod 4)))) = 2 ^ 8 ∧
    enumSum f2 g2 l =
      Polynomial.X ^ 16 +
      Polynomial.C 112 * Polynomial.X ^ 2 * Polynomial.C (Polynomial.X ^ 6) +
      Polynomial.C 30 * Polynomial.X ^ 8 * Polynomial.C (Polynomial.X ^ 8) +
      Polynomial.C 112 * Polynomial.X ^ 2 * Polynomial.C (Polynomial.X ^ 10) +
      Polynomial.C (Polynomial.X ^ 16)

end Audit.A2504s10
