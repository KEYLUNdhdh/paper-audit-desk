import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s10

abbrev GF4 := GaloisField 2 4

noncomputable def emb (x : ZMod 2) : GF4 :=
  (x.val : GF4)

noncomputable def phiVec {n : ℕ} (ω : GF4) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → GF4 :=
  fun i => emb (v.1 i) * ω + emb (v.2 i) * ω ^ 2

def wtPair {n : ℕ} (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter (fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0)).card

def symp {n : ℕ} (v w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ZMod 2 :=
  ∑ i : Fin n, (v.1 i * w.2 i + w.1 i * v.2 i)

def IsSimplex (m : ℕ) (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) S = m ∧
  ∀ u ∈ S, u ≠ 0 →
    (Finset.univ.filter (fun i => u i ≠ 0)).card = 2 ^ (m - 1)

noncomputable def genVec {m : ℕ} (ω : GF4)
    (f : (Fin (2 ^ m - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 ^ m - 1) → ZMod 2))
    (u : Fin (2 ^ m - 1) → ZMod 2) : Fin (2 ^ m) → GF4 :=
  fun i =>
    if h : i.val < 2 ^ m - 1 then
      emb (u ⟨i.val, h⟩) + ω * emb ((f u) ⟨i.val, h⟩)
    else
      0

noncomputable def Gcode {m : ℕ} (ω : GF4)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2))
    (f : (Fin (2 ^ m - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 ^ m - 1) → ZMod 2)) :
    AddSubgroup (Fin (2 ^ m) → GF4) :=
  AddSubgroup.closure
    ({fun _ => 1, fun _ => ω} ∪ {w | ∃ u ∈ S, w = genVec ω f u})

def YieldsQuantum {n : ℕ} (ω : GF4) (C : AddSubgroup (Fin n → GF4)) (k d : ℕ) : Prop :=
  ∃ S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
    (∀ v, v ∈ S ↔ phiVec ω v ∈ C) ∧
    Module.finrank (ZMod 2) S = n - k ∧
    (∀ v ∈ S, ∀ w ∈ S, symp v w = 0) ∧
    (∀ v, (∀ w ∈ S, symp v w = 0) → v ∉ S → d ≤ wtPair v)

def claim_1 : Prop :=
  ∀ (m : ℕ) (ω : GF4)
    (S : Submodule (ZMod 2) (Fin (2 ^ m - 1) → ZMod 2))
    (f : (Fin (2 ^ m - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 ^ m - 1) → ZMod 2)),
    ω ^ 2 = ω + 1 → ω ≠ 0 → ω ≠ 1 →
    IsSimplex m S →
    (∀ u ∈ S, f u ∈ S) →
    (∀ u ∈ S, u ≠ 0 → f u ≠ u) →
    YieldsQuantum ω (Gcode ω S f) (2 ^ m - m - 2) 3

end Audit.A3807s10
