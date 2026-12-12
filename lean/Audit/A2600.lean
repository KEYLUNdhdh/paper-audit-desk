import Mathlib

set_option autoImplicit false

namespace Audit.A2600

def cycShift {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

def cycConv {R : Type} [Semiring R] {n : ℕ} (a b : Fin n → R) : Fin n → R :=
  fun i => ∑ j : Fin n, a j * b ⟨(i.val + n - j.val) % n, Nat.mod_lt _ i.pos⟩

def gen421 (p : ℕ) (w : ZMod p) : Fin (3 * p) → ZMod p :=
  let f1 : Fin (3 * p) → ZMod p := fun i => if i.val = 0 then -1 else if i.val = 1 then 1 else 0
  let fw : Fin (3 * p) → ZMod p := fun i => if i.val = 0 then -w else if i.val = 1 then 1 else 0
  let fw2 : Fin (3 * p) → ZMod p := fun i => if i.val = 0 then -(w ^ 2) else if i.val = 1 then 1 else 0
  let a := cycConv f1 f1
  let b := cycConv a a
  let d := cycConv b fw
  let e := cycConv d fw
  cycConv e fw2

def pairWeight {n : ℕ} {p : ℕ} (c : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => c i ≠ 0 ∨ c (cycShift i) ≠ 0)).card

def code421 (p : ℕ) (w : ZMod p) : Set (Fin (3 * p) → ZMod p) :=
  {c | ∃ q : Fin (3 * p) → ZMod p, ∀ i : Fin (3 * p), c i = cycConv q (gen421 p w) i}

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
    ∀ (w : ZMod p), w ^ 3 = 1 → w ≠ 1 →
      (∀ c : Fin (3 * p) → ZMod p, c ∈ code421 p w → (∃ i : Fin (3 * p), c i ≠ 0) →
        9 ≤ pairWeight c) ∧
      (∃ c : Fin (3 * p) → ZMod p, c ∈ code421 p w ∧ (∃ i : Fin (3 * p), c i ≠ 0) ∧
        pairWeight c = 9)

def cvec : Fin 21 → ZMod 7 :=
  ![1, 3, 6, 6, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def qvec : Fin 21 → ZMod 7 :=
  ![3, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem cvec_mem : cvec ∈ code421 7 (2 : ZMod 7) :=
  ⟨qvec, by decide⟩

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
theorem cvec_wt : pairWeight cvec = 8 := by
  decide

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hw3 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have hw1 : (2 : ZMod 7) ≠ 1 := by decide
  have hnz : ∃ i : Fin 21, cvec i ≠ 0 := ⟨⟨0, by decide⟩, by decide⟩
  have hle := (h 7 (by decide) (by decide) (2 : ZMod 7) hw3 hw1).1 cvec cvec_mem hnz
  have hcard : pairWeight cvec = 8 := cvec_wt
  omega

end Audit.A2600
