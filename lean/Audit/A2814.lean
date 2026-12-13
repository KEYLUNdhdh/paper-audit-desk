import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Audit.A2814

open Finset Matrix

abbrev BitF := ZMod 2
abbrev Bits (m : ℕ) := Fin m → BitF
abbrev MatB (m : ℕ) := Matrix (Fin m) (Fin m) BitF

def quad {K : Type} [Field K] (c x : K) := x^2 + x + c

def setting {m : ℕ} {K : Type} [Field K] [Algebra BitF K]
    (a : K) (E : K ≃ₗ[BitF] Bits m) : Prop :=
  (∀ y : K, y ≠ 0 → ∃ k : ℕ, a^k = y) ∧ a ≠ 0 ∧
  ∀ j : Fin m, E (a^j.val) = Pi.single j 1

def digitVec (m i : ℕ) : Bits m := fun j => if i.testBit j.val then 1 else 0

def rm (m r i : ℕ) : Prop :=
  ∀ k < m, r.testBit k = true → i.testBit k = true

theorem bitCases (b : BitF) : b = 0 ∨ b = 1 := by
  revert b
  decide

theorem unpackBits {m : ℕ} {K : Type} [Field K] [Algebra BitF K]
    {a : K} {E : K ≃ₗ[BitF] Bits m} (h : setting a E) (v : Bits m) :
    E.symm v = ∑ j : Fin m, if v j = 1 then a^j.val else 0 := by
  apply E.injective
  rw [E.apply_symm_apply, map_sum]
  ext i
  rw [Finset.sum_apply (M := fun _ : Fin m => BitF) i, sum_eq_single i]
  · rcases bitCases (v i) with e|e <;> simp [e, h.2.2]
  · intro j _ he
    split <;> simp [h.2.2, Ne.symm he]
  · simp

open scoped Classical in
def claim_1 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [CharP K 2]
  [Algebra BitF K] (a : K) (E : K ≃ₗ[BitF] Bits m), setting a E →
  ∀ (l : ℕ), (∃ t : ℕ, l = 2^t) → ∀ i < 2^m,
  (E.symm (digitVec m i))^l = ∑ j : Fin m,
    if rm m (2^j.val) i then a^(j.val*l) else 0

theorem prove_claim_1 : claim_1 := by
  intro m hm K _ _ _ a E h l hl i hi
  obtain ⟨t,rfl⟩ := hl
  rw [unpackBits h, ← iterateFrobenius_def, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have w : rm m (2^j.val) i ↔ i.testBit j.val = true := by
    constructor
    · intro e
      exact e _ j.isLt (by simp)
    · intro e k _ hk
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hk
      exact hk ▸ e
  by_cases e : i.testBit j.val = true
  · simp [w,e,digitVec,iterateFrobenius_def,pow_mul]
  · simp [w,e,digitVec]

def mat {m : ℕ} {K : Type} [Field K] [Algebra BitF K]
    (a : K) (E : K ≃ₗ[BitF] Bits m) : MatB m :=
  Matrix.of fun i j => E (a^j.val + a^(2*j.val)) i

theorem act {m : ℕ} {K : Type} [Field K] [CharP K 2] [Algebra BitF K]
    {a : K} {E : K ≃ₗ[BitF] Bits m} (h : setting a E) (v : Bits m) :
    mat a E *ᵥ v = E ((E.symm v)^2 + E.symm v) := by
  rw [unpackBits h, ← frobenius_def, map_sum, ← sum_add_distrib, map_sum]
  ext i
  rw [Finset.sum_apply (M := fun _ : Fin m => BitF) i]
  unfold Matrix.mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  rcases bitCases (v j) with e|e
  · simp [e]
  · simp [e,mat,frobenius_def, add_comm]
    rw [mul_comm 2 j.val, pow_mul]

def claim_2 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [CharP K 2]
  [Algebra BitF K] (a : K) (E : K ≃ₗ[BitF] Bits m), setting a E →
  ∀ (c : K) (v : Bits m), quad c (E.symm v) = 0 ↔ E c = mat a E *ᵥ v

theorem prove_claim_2 : claim_2 := by
  intro m hm K _ _ _ a E h c v
  rw [quad, CharTwo.add_eq_zero, act h, E.injective.eq_iff, eq_comm]

def claim_7 : Prop := ∀ (K : Type) [Field K] [CharP K 2] (a b d y : K),
  a ≠ 0 → b ≠ 0 → (a*y^2+b*y+d = 0 ↔ quad (a*d/b^2) (a*y/b) = 0)

theorem prove_claim_7 : claim_7 := by
  intro K _ _ a b d y ha hb
  have w : quad (a*d/b^2) (a*y/b) = a*(a*y^2+b*y+d)/b^2 := by
    unfold quad
    field_simp
  rw [w, div_eq_zero_iff]
  simp [ha,hb]

def claim_8 : Prop := ∀ (K : Type) [Field K] [CharP K 2] (c x : K), quad c x = 0 →
  x ≠ x+1 ∧ x+(x+1) = 1 ∧ ∀ y : K, quad c y = 0 ↔ y = x ∨ y = x+1

theorem prove_claim_8 : claim_8 := by
  intro K _ _ c x hx
  have e := CharTwo.add_eq_zero.mp hx
  refine ⟨by simp, by rw [← add_assoc, CharTwo.add_self_eq_zero,zero_add], ?_⟩
  intro y
  have t : quad c y = (y+x)*(y+(x+1)) := by
    rw [quad, ← e]
    linear_combination -y * CharTwo.add_self_eq_zero x
  rw [t, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]

def pad {n : ℕ} (l : Fin (n+1)) (v : Bits n) : Bits (n+1) :=
  Fin.insertNth (α := fun _ => BitF) l 0 v

def dropRow {n : ℕ} (l : Fin (n+1)) (v : Bits (n+1)) : Bits n :=
  fun j => v (l.succAbove j)

def liftBits {n : ℕ} (t : BitF) (v : Bits n) : Bits (n+1) :=
  Fin.cons (α := fun _ => BitF) t v

def tailBits {n : ℕ} (v : Bits (n+1)) : Bits n := fun j => v j.succ

theorem pad_iff {n : ℕ} {l : Fin (n+1)} {s : Bits (n+1)} {v : Bits n} :
    s = pad l v ↔ s l = 0 ∧ v = dropRow l s := by
  rw [eq_comm, pad, Fin.insertNth_eq_iff, show (0 = s l) ↔ s l = 0 from eq_comm]
  rfl

theorem tailLift {n : ℕ} (v : Bits n) (b : BitF) : tailBits (liftBits b v) = v := by
  funext j
  simp [tailBits,liftBits]

def pairOK {n : ℕ} (B P : MatB (n+1)) (l : Fin (n+1)) : Prop :=
  Function.Injective P.mulVec ∧ ∀ v : Bits (n+1), P *ᵥ (B *ᵥ v) = pad l (tailBits v)

theorem transformed {n : ℕ} {K : Type} [Field K] [CharP K 2] [Algebra BitF K]
    {a : K} {E : K ≃ₗ[BitF] Bits (n+1)} (h : setting a E)
    {P : MatB (n+1)} {l : Fin (n+1)} (hp : pairOK (mat a E) P l) (c : K) (v : Bits (n+1)) :
    quad c (E.symm v) = 0 ↔ P *ᵥ E c = pad l (tailBits v) := by
  rw [prove_claim_2 _ (Nat.succ_pos _) _ a E h, ← hp.2, hp.1.eq_iff]

def claim_3 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits (n+1)) (P : MatB (n+1)) (l : Fin (n+1)),
  setting a E → pairOK (mat a E) P l → ∀ c : K,
  (∃ x, quad c x = 0) ↔ (P *ᵥ E c) l = 0

theorem prove_claim_3 : claim_3 := by
  intro n K _ _ _ a E P l h hp c
  constructor
  · rintro ⟨x,hx⟩
    have w := (transformed h hp c (E x)).mp (by simpa using hx)
    exact (pad_iff.mp w).1
  · intro e
    refine ⟨E.symm (liftBits 0 (dropRow l (P *ᵥ E c))),?_⟩
    rw [transformed h hp, tailLift]
    exact pad_iff.mpr ⟨e,rfl⟩

def claim_4 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits (n+1)) (P : MatB (n+1)) (l : Fin (n+1)),
  setting a E → pairOK (mat a E) P l → ∀ (c : K) (v : Bits n),
  P *ᵥ E c = pad l v →
    quad c (E.symm (liftBits 0 v)) = 0 ∧ quad c (E.symm (liftBits 0 v)+1) = 0

theorem prove_claim_4 : claim_4 := by
  intro n K _ _ _ a E P l h hp c v e
  have w : quad c (E.symm (liftBits 0 v)) = 0 := by
    rw [transformed h hp,tailLift,e]
  exact ⟨w, ((prove_claim_8 K _ _ w).2.2 _).mpr (.inr rfl)⟩

theorem kernelForm {n : ℕ} {K : Type} [Field K] [CharP K 2] [Algebra BitF K]
    {a : K} {E : K ≃ₗ[BitF] Bits (n+1)} (h : setting a E) (v : Bits (n+1)) :
    mat a E *ᵥ v = 0 ↔ v = 0 ∨ v = Pi.single 0 1 := by
  have one : E 1 = Pi.single 0 1 := by simpa using h.2.2 0
  have w := (prove_claim_8 K 0 0 (by simp [quad])).2.2 (E.symm v)
  rw [← map_zero E, eq_comm, ← prove_claim_2 _ (Nat.succ_pos n) K a E h 0 v, w]
  rw [zero_add,E.symm_apply_eq,E.symm_apply_eq,map_zero,one]

theorem blankRow {n : ℕ} (B : MatB (n+1)) (kerB : ∀ v, B *ᵥ v = 0 ↔
    v = 0 ∨ v = Pi.single 0 1) : ∃ P : MatB (n+1), pairOK B P 0 := by
  have en : (Pi.single 0 1 : Bits (n+1)) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  have nz := (kerB _).mpr (.inr rfl)
  have ns : ¬ Function.Surjective B.mulVec := fun hs =>
    en (Finite.injective_iff_surjective.mpr hs (nz.trans B.mulVec_zero.symm))
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨z,hz⟩ := ns
  let A : Bits (n+1) →ₗ[BitF] Bits (n+1) :=
    { toFun := fun v => B *ᵥ v + v 0 • z
      map_add' := by intro x y; simp only [mulVec_add,Pi.add_apply,add_smul]; abel
      map_smul' := by intro c x; simp [mulVec_smul,smul_add,mul_smul] }
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change B *ᵥ v + v 0 • z = 0 at hv
    rcases bitCases (v 0) with e|e
    · rw [e,zero_smul,add_zero,kerB] at hv
      rcases hv with r|r
      · exact r
      · simp [r] at e
    · rw [e,one_smul] at hv
      apply (hz v ?_).elim
      funext i
      exact CharTwo.add_eq_zero.mp (congrFun hv i)
  let L := LinearEquiv.ofInjectiveEndo A inj
  refine ⟨LinearMap.toMatrix' L.symm.toLinearMap,?_,?_⟩
  · intro x y eq
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at eq
    exact L.symm.injective eq
  · intro v
    rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, L.symm_apply_eq]
    change B *ᵥ v = B *ᵥ pad 0 (tailBits v) + pad 0 (tailBits v) 0 • z
    have eq : pad 0 (tailBits v) = v + v 0 • (Pi.single 0 1 : Bits (n+1)) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [pad, CharTwo.add_self_eq_zero]
      | succ j => simp [pad, Fin.insertNth_zero',tailBits]
    have ez : pad 0 (tailBits v) 0 = 0 := by simp [pad]
    rw [ez,zero_smul,add_zero,eq,mulVec_add,mulVec_smul,nz,smul_zero,add_zero]

def claim_9 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits (n+1)), setting a E →
  (∀ i, mat a E i 0 = 0) ∧ (mat a E).rank = n ∧
  ∃ (P : MatB (n+1)) (l : Fin (n+1)), pairOK (mat a E) P l

theorem prove_claim_9 : claim_9 := by
  intro n K _ _ _ a E h
  refine ⟨fun i => ?_,?_,?_⟩
  · simp [mat,CharTwo.add_self_eq_zero]
  · let e : Bits (n+1) := Pi.single 0 1
    have en : e ≠ 0 := by
      intro he
      have := congrFun he 0
      simp [e] at this
    have eq : (mat a E).mulVecLin.ker = Submodule.span BitF {e} := by
      ext v
      rw [LinearMap.mem_ker,mulVecLin_apply,kernelForm h,Submodule.mem_span_singleton]
      constructor
      · rintro (rfl|rfl)
        · exact ⟨0,zero_smul _ _⟩
        · exact ⟨1,one_smul _ _⟩
      · rintro ⟨b,rfl⟩
        rcases bitCases b with rfl|rfl <;> simp [e]
    have w := (mat a E).mulVecLin.finrank_range_add_finrank_ker
    rw [eq,finrank_span_singleton en,Module.finrank_pi,Fintype.card_fin] at w
    exact Nat.add_right_cancel w
  · obtain ⟨P,hp⟩ := blankRow _ (kernelForm h)
    exact ⟨P,0,hp⟩

inductive Net (m : ℕ) where
  | low : Net m
  | wire (j : Fin m) : Net m
  | gate (a b : Net m) : Net m

def gates {m : ℕ} : Net m → ℕ
  | .low | .wire _ => 0
  | .gate x y => gates x + gates y + 1

def delay {m : ℕ} : Net m → ℕ
  | .low | .wire _ => 0
  | .gate x y => max (delay x) (delay y) + 1

def runNet {m : ℕ} (v : Bits m) : Net m → BitF
  | .low => 0
  | .wire j => v j
  | .gate x y => runNet v x + runNet v y

theorem balanced {m : ℕ} (d : ℕ) (s : Finset (Fin m)) (bound : s.card ≤ 2^d) :
    ∃ t : Net m, gates t ≤ s.card-1 ∧ delay t ≤ d ∧
      ∀ v : Bits m, runNet v t = ∑ i ∈ s, v i := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at bound
    by_cases hs : s.card = 0
    · rw [card_eq_zero.mp hs]
      exact ⟨.low,by simp [gates,delay,runNet]⟩
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
      exact ⟨.wire i,by simp [gates,delay,runNet]⟩
  | succ d ih =>
    by_cases h : s.card ≤ 2^d
    · obtain ⟨t,ht,hd,he⟩ := ih s h
      exact ⟨t,ht,hd.trans (Nat.le_succ _),he⟩
    obtain ⟨r,hr,e⟩ := exists_subset_card_eq (le_of_not_ge h)
    rw [pow_succ] at bound
    have ep : 0 < 2^d := Nat.pow_pos (by decide)
    have ec := card_sdiff_of_subset hr
    obtain ⟨x,hx,dx,ex⟩ := ih (s \ r) (by omega)
    obtain ⟨y,hy,dy,ey⟩ := ih r e.le
    refine ⟨.gate x y,?_,?_,fun v => ?_⟩
    · rw [gates]; omega
    · rw [delay]; exact Nat.succ_le_succ (max_le dx dy)
    · rw [runNet, ex, ey, sum_sdiff hr]

theorem circuitRow {m : ℕ} (P : MatB m) (i : Fin m) :
    ∃ t : Net m, gates t ≤ m-1 ∧ delay t ≤ Nat.clog 2 m ∧
      ∀ v : Bits m, runNet v t = (P *ᵥ v) i := by
  let s := univ.filter (fun j => P i j = 1)
  have hs : s.card ≤ m := (card_le_univ _).trans (by simp)
  obtain ⟨t,ht,hd,he⟩ := balanced (Nat.clog 2 m) s (hs.trans (Nat.le_pow_clog (by decide) _))
  refine ⟨t,by omega,hd,fun v => ?_⟩
  rw [he]
  unfold s Matrix.mulVec dotProduct
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases bitCases (P i j) with e|e <;> simp [e]

def claim_5 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits (n+1)) (P : MatB (n+1)) (l : Fin (n+1)),
  setting a E → pairOK (mat a E) P l →
  ∃ t : Net (n+1), gates t ≤ n ∧ delay t ≤ Nat.clog 2 (n+1) ∧
    ∀ c : K, (∃ x, quad c x = 0) ↔ runNet (E c) t = 0

theorem prove_claim_5 : claim_5 := by
  intro n K _ _ _ a E P l h hp
  obtain ⟨t,ht,hd,he⟩ := circuitRow P l
  exact ⟨t,ht,hd,fun c => by rw [he,prove_claim_3 n K a E P l h hp]⟩

def claim_6 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits (n+1)) (P : MatB (n+1)) (l : Fin (n+1)),
  setting a E → pairOK (mat a E) P l →
  ∃ t : Fin n → Net (n+1), (∑ j, gates (t j)) ≤ n^2 ∧
    (∀ j, delay (t j) ≤ Nat.clog 2 (n+1)) ∧
    ∀ c : K, (∃ x, quad c x = 0) →
      let v : Bits n := fun j => runNet (E c) (t j)
      let x := E.symm (liftBits 0 v)
      let y := E.symm (liftBits 1 v)
      x ≠ y ∧ quad c x = 0 ∧ quad c y = 0

theorem prove_claim_6 : claim_6 := by
  intro n K _ _ _ a E P l h hp
  choose t ht hd he using fun j : Fin n => circuitRow P (l.succAbove j)
  refine ⟨t,?_,hd,?_⟩
  · calc
      _ ≤ ∑ _j : Fin n, n := sum_le_sum fun j _ => ht j
      _ = n^2 := by simp [sq]
  intro c hc
  let v : Bits n := fun j => runNet (E c) (t j)
  have w : P *ᵥ E c = pad l v :=
    pad_iff.mpr ⟨(prove_claim_3 n K a E P l h hp c).mp hc, funext fun j => he j _⟩
  have ok (b : BitF) : quad c (E.symm (liftBits b v)) = 0 := by
    rw [transformed h hp,tailLift,w]
  refine ⟨?_, ok 0, ok 1⟩
  intro e
  have z := congrFun (E.symm.injective e) 0
  simp [liftBits] at z

def grid (m : ℕ) (rows : List ℕ) : MatB m := Matrix.of fun i j =>
  if (rows[i.val]?.getD 0).testBit j.val then 1 else 0

def diagTail (n : ℕ) : MatB (n+1) :=
  Matrix.of fun i j => if i = 0 then 0 else if j = i then 1 else 0

theorem checkPair {n : ℕ} {B P : MatB (n+1)} (Q : MatB (n+1)) (inv : Q*P = 1)
    (eq : P*B = diagTail n) : pairOK B P 0 := by
  constructor
  · intro x y e
    have w := congrArg (fun v => Q *ᵥ v) e
    simpa only [mulVec_mulVec,inv,one_mulVec] using w
  · intro v
    rw [mulVec_mulVec,eq,pad,Fin.insertNth_zero']
    funext i
    cases i using Fin.cases with
    | zero => simp [mulVec,dotProduct,diagTail]
    | succ j => simp [mulVec,dotProduct,diagTail,tailBits]

def exampleResult {n : ℕ} {K : Type} [Field K] [Algebra BitF K]
    (a : K) (E : K ≃ₗ[BitF] Bits (n+1)) (P : MatB (n+1)) : Prop :=
  pairOK (mat a E) P 0 ∧ ∀ c : K,
  ((∃ x, quad c x = 0) ↔ (P *ᵥ E c) 0 = 0) ∧
  ∀ v : Bits n, P *ᵥ E c = pad 0 v ↔
    quad c (E.symm (liftBits 0 v)) = 0 ∧ quad c (E.symm (liftBits 0 v)+1) = 0

theorem getExample {n : ℕ} {K : Type} [Field K] [CharP K 2] [Algebra BitF K]
    {a : K} {E : K ≃ₗ[BitF] Bits (n+1)} (h : setting a E)
    {P : MatB (n+1)} (hp : pairOK (mat a E) P 0) : exampleResult a E P := by
  refine ⟨hp,fun c => ⟨prove_claim_3 n K a E P 0 h hp c,fun v => ⟨prove_claim_4 n K a E P 0 h hp c v,?_⟩⟩⟩
  intro w
  simpa only [tailLift] using (transformed h hp c _).mp w.1

def claim_10 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits 3), setting a E →
  a^3 = a^1 + 1 →
  exampleResult (n := 2) a E (grid 3 [1,4,6])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prove_claim_10 : claim_10 := by
  intro K _ _ _ a E h hp
  have b0 : E (a^0) = Pi.single (0 : Fin 3) 1 := h.2.2 ⟨0,by decide⟩
  have b1 : E (a^1) = Pi.single (1 : Fin 3) 1 := h.2.2 ⟨1,by decide⟩
  have b2 : E (a^2) = Pi.single (2 : Fin 3) 1 := h.2.2 ⟨2,by decide⟩
  have b3 : E (a^3) = E (a^1) + E (a^0) := by
    rw [show a^3 = a^1 + a^0 by grind]
    simp only [map_add]
  have b4 : E (a^4) = E (a^2) + E (a^1) := by
    rw [show a^4 = a^2 + a^1 by grind]
    simp only [map_add]
  have em : mat a E = grid 3 [0,6,2] := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · change E (a^0 + a^0) i = _
      rw [map_add,b0]
      revert i
      decide +kernel
    · change E (a^1 + a^2) i = _
      rw [map_add,b2,b1]
      revert i
      decide +kernel
    · change E (a^2 + a^4) i = _
      rw [map_add,b4,b2,b1]
      revert i
      decide +kernel
  have ok : pairOK (n := 2) (mat a E) (grid 3 [1,4,6]) 0 := by
    rw [em]
    apply checkPair (grid 3 [1,6,2]) <;> decide +kernel
  exact getExample h ok


def claim_11 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits 4), setting a E →
  a^4 = a^1 + 1 →
  exampleResult (n := 3) a E (grid 4 [8,3,1,6])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prove_claim_11 : claim_11 := by
  intro K _ _ _ a E h hp
  have b0 : E (a^0) = Pi.single (0 : Fin 4) 1 := h.2.2 ⟨0,by decide⟩
  have b1 : E (a^1) = Pi.single (1 : Fin 4) 1 := h.2.2 ⟨1,by decide⟩
  have b2 : E (a^2) = Pi.single (2 : Fin 4) 1 := h.2.2 ⟨2,by decide⟩
  have b3 : E (a^3) = Pi.single (3 : Fin 4) 1 := h.2.2 ⟨3,by decide⟩
  have b4 : E (a^4) = E (a^1) + E (a^0) := by
    rw [show a^4 = a^1 + a^0 by grind]
    simp only [map_add]
  have b5 : E (a^5) = E (a^2) + E (a^1) := by
    rw [show a^5 = a^2 + a^1 by grind]
    simp only [map_add]
  have b6 : E (a^6) = E (a^3) + E (a^2) := by
    rw [show a^6 = a^3 + a^2 by grind]
    simp only [map_add]
  have em : mat a E = grid 4 [4,6,14,0] := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · change E (a^0 + a^0) i = _
      rw [map_add,b0]
      revert i
      decide +kernel
    · change E (a^1 + a^2) i = _
      rw [map_add,b2,b1]
      revert i
      decide +kernel
    · change E (a^2 + a^4) i = _
      rw [map_add,b4,b2,b1,b0]
      revert i
      decide +kernel
    · change E (a^3 + a^6) i = _
      rw [map_add,b6,b3,b2]
      revert i
      decide +kernel
  have ok : pairOK (n := 3) (mat a E) (grid 4 [8,3,1,6]) 0 := by
    rw [em]
    apply checkPair (grid 4 [4,6,14,1]) <;> decide +kernel
  exact getExample h ok


def claim_12 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits 5), setting a E →
  a^5 = a^2 + 1 →
  exampleResult (n := 4) a E (grid 5 [9,20,24,22,8])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prove_claim_12 : claim_12 := by
  intro K _ _ _ a E h hp
  have b0 : E (a^0) = Pi.single (0 : Fin 5) 1 := h.2.2 ⟨0,by decide⟩
  have b1 : E (a^1) = Pi.single (1 : Fin 5) 1 := h.2.2 ⟨1,by decide⟩
  have b2 : E (a^2) = Pi.single (2 : Fin 5) 1 := h.2.2 ⟨2,by decide⟩
  have b3 : E (a^3) = Pi.single (3 : Fin 5) 1 := h.2.2 ⟨3,by decide⟩
  have b4 : E (a^4) = Pi.single (4 : Fin 5) 1 := h.2.2 ⟨4,by decide⟩
  have b5 : E (a^5) = E (a^2) + E (a^0) := by
    rw [show a^5 = a^2 + a^0 by grind]
    simp only [map_add]
  have b6 : E (a^6) = E (a^3) + E (a^1) := by
    rw [show a^6 = a^3 + a^1 by grind]
    simp only [map_add]
  have b7 : E (a^7) = E (a^4) + E (a^2) := by
    rw [show a^7 = a^4 + a^2 by grind]
    simp only [map_add]
  have b8 : E (a^8) = E (a^5) + E (a^3) := by
    rw [show a^8 = a^5 + a^3 by grind]
    simp only [map_add]
  have em : mat a E = grid 5 [16,10,22,16,20] := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · change E (a^0 + a^0) i = _
      rw [map_add,b0]
      revert i
      decide +kernel
    · change E (a^1 + a^2) i = _
      rw [map_add,b2,b1]
      revert i
      decide +kernel
    · change E (a^2 + a^4) i = _
      rw [map_add,b4,b2]
      revert i
      decide +kernel
    · change E (a^3 + a^6) i = _
      rw [map_add,b6,b3,b1]
      revert i
      decide +kernel
    · change E (a^4 + a^8) i = _
      rw [map_add,b8,b5,b4,b3,b2,b0]
      revert i
      decide +kernel
  have ok : pairOK (n := 4) (mat a E) (grid 5 [9,20,24,22,8]) 0 := by
    rw [em]
    apply checkPair (grid 5 [17,10,22,16,20]) <;> decide +kernel
  exact getExample h ok


def claim_13 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits 6), setting a E →
  a^6 = a^1 + 1 →
  exampleResult (n := 5) a E (grid 6 [32,3,14,1,9,23])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prove_claim_13 : claim_13 := by
  intro K _ _ _ a E h hp
  have b0 : E (a^0) = Pi.single (0 : Fin 6) 1 := h.2.2 ⟨0,by decide⟩
  have b1 : E (a^1) = Pi.single (1 : Fin 6) 1 := h.2.2 ⟨1,by decide⟩
  have b2 : E (a^2) = Pi.single (2 : Fin 6) 1 := h.2.2 ⟨2,by decide⟩
  have b3 : E (a^3) = Pi.single (3 : Fin 6) 1 := h.2.2 ⟨3,by decide⟩
  have b4 : E (a^4) = Pi.single (4 : Fin 6) 1 := h.2.2 ⟨4,by decide⟩
  have b5 : E (a^5) = Pi.single (5 : Fin 6) 1 := h.2.2 ⟨5,by decide⟩
  have b6 : E (a^6) = E (a^1) + E (a^0) := by
    rw [show a^6 = a^1 + a^0 by grind]
    simp only [map_add]
  have b7 : E (a^7) = E (a^2) + E (a^1) := by
    rw [show a^7 = a^2 + a^1 by grind]
    simp only [map_add]
  have b8 : E (a^8) = E (a^3) + E (a^2) := by
    rw [show a^8 = a^3 + a^2 by grind]
    simp only [map_add]
  have b9 : E (a^9) = E (a^4) + E (a^3) := by
    rw [show a^9 = a^4 + a^3 by grind]
    simp only [map_add]
  have b10 : E (a^10) = E (a^5) + E (a^4) := by
    rw [show a^10 = a^5 + a^4 by grind]
    simp only [map_add]
  have em : mat a E = grid 6 [8,10,22,24,52,0] := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · change E (a^0 + a^0) i = _
      rw [map_add,b0]
      revert i
      decide +kernel
    · change E (a^1 + a^2) i = _
      rw [map_add,b2,b1]
      revert i
      decide +kernel
    · change E (a^2 + a^4) i = _
      rw [map_add,b4,b2]
      revert i
      decide +kernel
    · change E (a^3 + a^6) i = _
      rw [map_add,b6,b3,b1,b0]
      revert i
      decide +kernel
    · change E (a^4 + a^8) i = _
      rw [map_add,b8,b4,b3,b2]
      revert i
      decide +kernel
    · change E (a^5 + a^10) i = _
      rw [map_add,b10,b5,b4]
      revert i
      decide +kernel
  have ok : pairOK (n := 5) (mat a E) (grid 6 [32,3,14,1,9,23]) 0 := by
    rw [em]
    apply checkPair (grid 6 [8,10,22,24,52,1]) <;> decide +kernel
  exact getExample h ok


def claim_14 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits 7), setting a E →
  a^7 = a^3 + 1 →
  mat a E = grid 7 [0,82,6,40,68,96,104] ∧
  exampleResult (n := 6) a E (grid 7 [1,92,88,96,22,104,72]) ∧
  ∀ c : K, (∃ x, quad c x = 0) ↔ E c 0 = 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prove_claim_14 : claim_14 := by
  intro K _ _ _ a E h hp
  have b0 : E (a^0) = Pi.single (0 : Fin 7) 1 := h.2.2 ⟨0,by decide⟩
  have b1 : E (a^1) = Pi.single (1 : Fin 7) 1 := h.2.2 ⟨1,by decide⟩
  have b2 : E (a^2) = Pi.single (2 : Fin 7) 1 := h.2.2 ⟨2,by decide⟩
  have b3 : E (a^3) = Pi.single (3 : Fin 7) 1 := h.2.2 ⟨3,by decide⟩
  have b4 : E (a^4) = Pi.single (4 : Fin 7) 1 := h.2.2 ⟨4,by decide⟩
  have b5 : E (a^5) = Pi.single (5 : Fin 7) 1 := h.2.2 ⟨5,by decide⟩
  have b6 : E (a^6) = Pi.single (6 : Fin 7) 1 := h.2.2 ⟨6,by decide⟩
  have b7 : E (a^7) = E (a^3) + E (a^0) := by
    rw [show a^7 = a^3 + a^0 by grind]
    simp only [map_add]
  have b8 : E (a^8) = E (a^4) + E (a^1) := by
    rw [show a^8 = a^4 + a^1 by grind]
    simp only [map_add]
  have b9 : E (a^9) = E (a^5) + E (a^2) := by
    rw [show a^9 = a^5 + a^2 by grind]
    simp only [map_add]
  have b10 : E (a^10) = E (a^6) + E (a^3) := by
    rw [show a^10 = a^6 + a^3 by grind]
    simp only [map_add]
  have b11 : E (a^11) = E (a^7) + E (a^4) := by
    rw [show a^11 = a^7 + a^4 by grind]
    simp only [map_add]
  have b12 : E (a^12) = E (a^8) + E (a^5) := by
    rw [show a^12 = a^8 + a^5 by grind]
    simp only [map_add]
  have em : mat a E = grid 7 [0,82,6,40,68,96,104] := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · change E (a^0 + a^0) i = _
      rw [map_add,b0]
      revert i
      decide +kernel
    · change E (a^1 + a^2) i = _
      rw [map_add,b2,b1]
      revert i
      decide +kernel
    · change E (a^2 + a^4) i = _
      rw [map_add,b4,b2]
      revert i
      decide +kernel
    · change E (a^3 + a^6) i = _
      rw [map_add,b6,b3]
      revert i
      decide +kernel
    · change E (a^4 + a^8) i = _
      rw [map_add,b8,b4,b1]
      revert i
      decide +kernel
    · change E (a^5 + a^10) i = _
      rw [map_add,b10,b6,b5,b3]
      revert i
      decide +kernel
    · change E (a^6 + a^12) i = _
      rw [map_add,b12,b8,b6,b5,b4,b1]
      revert i
      decide +kernel
  have ok : pairOK (n := 6) (mat a E) (grid 7 [1,92,88,96,22,104,72]) 0 := by
    rw [em]
    apply checkPair (grid 7 [1,82,6,40,68,96,104]) <;> decide +kernel
  refine ⟨em,getExample h ok,?_⟩
  intro c
  rw [prove_claim_3 6 K a E _ 0 h ok]
  have row : (grid 7 [1,92,88,96,22,104,72]) 0 = Pi.single 0 1 := by decide +kernel
  simp [mulVec,dotProduct,row,Pi.single_apply]


def claim_15 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (a : K) (E : K ≃ₗ[BitF] Bits 8), setting a E →
  a^8 = a^4 + a^3 + a^2 + 1 →
  exampleResult (n := 7) a E (grid 8 [32,21,89,30,129,94,151,23])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem prove_claim_15 : claim_15 := by
  intro K _ _ _ a E h hp
  have b0 : E (a^0) = Pi.single (0 : Fin 8) 1 := h.2.2 ⟨0,by decide⟩
  have b1 : E (a^1) = Pi.single (1 : Fin 8) 1 := h.2.2 ⟨1,by decide⟩
  have b2 : E (a^2) = Pi.single (2 : Fin 8) 1 := h.2.2 ⟨2,by decide⟩
  have b3 : E (a^3) = Pi.single (3 : Fin 8) 1 := h.2.2 ⟨3,by decide⟩
  have b4 : E (a^4) = Pi.single (4 : Fin 8) 1 := h.2.2 ⟨4,by decide⟩
  have b5 : E (a^5) = Pi.single (5 : Fin 8) 1 := h.2.2 ⟨5,by decide⟩
  have b6 : E (a^6) = Pi.single (6 : Fin 8) 1 := h.2.2 ⟨6,by decide⟩
  have b7 : E (a^7) = Pi.single (7 : Fin 8) 1 := h.2.2 ⟨7,by decide⟩
  have b8 : E (a^8) = E (a^4) + E (a^3) + E (a^2) + E (a^0) := by
    rw [show a^8 = a^4 + a^3 + a^2 + a^0 by grind]
    simp only [map_add]
  have b9 : E (a^9) = E (a^5) + E (a^4) + E (a^3) + E (a^1) := by
    rw [show a^9 = a^5 + a^4 + a^3 + a^1 by grind]
    simp only [map_add]
  have b10 : E (a^10) = E (a^6) + E (a^5) + E (a^4) + E (a^2) := by
    rw [show a^10 = a^6 + a^5 + a^4 + a^2 by grind]
    simp only [map_add]
  have b11 : E (a^11) = E (a^7) + E (a^6) + E (a^5) + E (a^3) := by
    rw [show a^11 = a^7 + a^6 + a^5 + a^3 by grind]
    simp only [map_add]
  have b12 : E (a^12) = E (a^8) + E (a^7) + E (a^6) + E (a^4) := by
    rw [show a^12 = a^8 + a^7 + a^6 + a^4 by grind]
    simp only [map_add]
  have b13 : E (a^13) = E (a^9) + E (a^8) + E (a^7) + E (a^5) := by
    rw [show a^13 = a^9 + a^8 + a^7 + a^5 by grind]
    simp only [map_add]
  have b14 : E (a^14) = E (a^10) + E (a^9) + E (a^8) + E (a^6) := by
    rw [show a^14 = a^10 + a^9 + a^8 + a^6 by grind]
    simp only [map_add]
  have em : mat a E = grid 8 [208,130,118,88,164,0,40,192] := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · change E (a^0 + a^0) i = _
      rw [map_add,b0]
      revert i
      decide +kernel
    · change E (a^1 + a^2) i = _
      rw [map_add,b2,b1]
      revert i
      decide +kernel
    · change E (a^2 + a^4) i = _
      rw [map_add,b4,b2]
      revert i
      decide +kernel
    · change E (a^3 + a^6) i = _
      rw [map_add,b6,b3]
      revert i
      decide +kernel
    · change E (a^4 + a^8) i = _
      rw [map_add,b8,b4,b3,b2,b0]
      revert i
      decide +kernel
    · change E (a^5 + a^10) i = _
      rw [map_add,b10,b6,b5,b4,b2]
      revert i
      decide +kernel
    · change E (a^6 + a^12) i = _
      rw [map_add,b12,b8,b7,b6,b4,b3,b2,b0]
      revert i
      decide +kernel
    · change E (a^7 + a^14) i = _
      rw [map_add,b14,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0]
      revert i
      decide +kernel
  have ok : pairOK (n := 7) (mat a E) (grid 8 [32,21,89,30,129,94,151,23]) 0 := by
    rw [em]
    apply checkPair (grid 8 [208,130,118,88,164,1,40,192]) <;> decide +kernel
  exact getExample h ok

set_option maxHeartbeats 1500000 in
theorem prim3 {K : Type} [Field K] [CharP K 2] (a : K) (h : a^3 = a^1 + 1) :
    orderOf a = 7 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · change a^7 = 1
    grind
  intro p hp hd
  have u : ∀ q : Fin 8, Nat.Prime q.val → q.val ∣ 7 → q.val = 7 := by decide +kernel
  have v : p = 7 := u ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases v with rfl
  · change a^1 ≠ 1; grind

set_option maxHeartbeats 1500000 in
theorem prim4 {K : Type} [Field K] [CharP K 2] (a : K) (h : a^4 = a^1 + 1) :
    orderOf a = 15 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · change a^15 = 1
    grind
  intro p hp hd
  have u : ∀ q : Fin 16, Nat.Prime q.val → q.val ∣ 15 → q.val = 3 ∨ q.val = 5 := by decide +kernel
  have v : p = 3 ∨ p = 5 := u ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases v with rfl|rfl
  · change a^5 ≠ 1; grind
  · change a^3 ≠ 1; grind

set_option maxHeartbeats 1500000 in
theorem prim5 {K : Type} [Field K] [CharP K 2] (a : K) (h : a^5 = a^2 + 1) :
    orderOf a = 31 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · change a^31 = 1
    grind
  intro p hp hd
  have u : ∀ q : Fin 32, Nat.Prime q.val → q.val ∣ 31 → q.val = 31 := by decide +kernel
  have v : p = 31 := u ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases v with rfl
  · change a^1 ≠ 1; grind

set_option maxHeartbeats 1500000 in
theorem prim6 {K : Type} [Field K] [CharP K 2] (a : K) (h : a^6 = a^1 + 1) :
    orderOf a = 63 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · change a^63 = 1
    grind
  intro p hp hd
  have u : ∀ q : Fin 64, Nat.Prime q.val → q.val ∣ 63 → q.val = 3 ∨ q.val = 7 := by decide +kernel
  have v : p = 3 ∨ p = 7 := u ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases v with rfl|rfl
  · change a^21 ≠ 1; grind
  · change a^9 ≠ 1; grind

set_option maxHeartbeats 1500000 in
theorem prim7 {K : Type} [Field K] [CharP K 2] (a : K) (h : a^7 = a^3 + 1) :
    orderOf a = 127 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · change a^127 = 1
    grind
  intro p hp hd
  have u : ∀ q : Fin 128, Nat.Prime q.val → q.val ∣ 127 → q.val = 127 := by decide +kernel
  have v : p = 127 := u ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases v with rfl
  · change a^1 ≠ 1; grind

set_option maxHeartbeats 1500000 in
theorem prim8 {K : Type} [Field K] [CharP K 2] (a : K) (h : a^8 = a^4 + a^3 + a^2 + 1) :
    orderOf a = 255 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · change a^255 = 1
    grind
  intro p hp hd
  have u : ∀ q : Fin 256, Nat.Prime q.val → q.val ∣ 255 → q.val = 3 ∨ q.val = 5 ∨ q.val = 17 := by decide +kernel
  have v : p = 3 ∨ p = 5 ∨ p = 17 := u ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hp hd
  rcases v with rfl|rfl|rfl
  · change a^85 ≠ 1; grind
  · change a^51 ≠ 1; grind
  · change a^15 ≠ 1; grind

def claim_16 : Prop := ∀ (K : Type) [Field K] [CharP K 2] (a : K),
  (a^3 = a^1 + 1 → orderOf a = 2^3-1) ∧
  (a^4 = a^1 + 1 → orderOf a = 2^4-1) ∧
  (a^5 = a^2 + 1 → orderOf a = 2^5-1) ∧
  (a^6 = a^1 + 1 → orderOf a = 2^6-1) ∧
  (a^7 = a^3 + 1 → orderOf a = 2^7-1) ∧
  (a^8 = a^4 + a^3 + a^2 + 1 → orderOf a = 2^8-1)

theorem prove_claim_16 : claim_16 := by
  intro K _ _ a
  exact ⟨prim3 a, prim4 a, prim5 a, prim6 a, prim7 a, prim8 a⟩

def claim_17 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Fintype K]
  [CharP K 2], Fintype.card K = 2^m → ∀ a d : K, a ≠ 0 → ∃! y, a*y^2+d = 0

theorem prove_claim_17 : claim_17 := by
  intro m hm K _ _ _ hk a d ha
  have ep : (2 : ℕ)^(m-1)*2 = 2^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have eq (y : K) : a*y^2+d = 0 ↔ y^2 = d/a := by
    rw [CharTwo.add_eq_zero,eq_div_iff ha,mul_comm a]
  have r : ((d/a)^(2^(m-1)))^2 = d/a := by
    rw [← pow_mul,ep,← hk,FiniteField.pow_card]
  refine ⟨_, (eq _).mpr r,fun y hy => ?_⟩
  exact frobenius_inj K 2 (((eq y).mp hy).trans r.symm)

def trB {K : Type} [Field K] (m : ℕ) (u : K) := ∑ j ∈ range m, u^(2^j)

theorem traceStep {K : Type} [Field K] [CharP K 2] (j : ℕ) (u : K) :
    (trB j u)^2 + u = trB (j+1) u := by
  unfold trB
  rw [sum_range_succ', ← frobenius_def 2, map_sum]
  simp only [frobenius_def,← pow_mul,← pow_succ,pow_zero,pow_one]

theorem traceSq {K : Type} [Field K] [CharP K 2] {m : ℕ} (c : K)
    (h : c^(2^m) = c) : (trB m c)^2 = trB m c := by
  have w := traceStep m c
  unfold trB at *
  rw [sum_range_succ,h] at w
  exact add_right_cancel w

def givenRoot {K : Type} [Field K] (m : ℕ) (c u : K) :=
  ∑ j ∈ Ico 1 m, c^(2^j) * trB j u

theorem traceRoot {K : Type} [Field K] [CharP K 2] {m : ℕ} (hm : 0 < m)
    (c u : K) (hc : c^(2^m) = c) (ht : trB m c = 0) (hu : trB m u = 1) :
    quad c (givenRoot m c u) = 0 := by
  let f (j : ℕ) := c^(2^j)*trB j u
  have z : f 0 = 0 := by simp [f,trB]
  have last : f m = c := by simp [f,hc,hu]
  have b : givenRoot m c u = ∑ j ∈ range m, f j := by
    rw [← sum_range_add_sum_Ico f hm]
    simp [givenRoot,f,trB]
  have t (j : ℕ) : (f j)^2 = f (j+1) + u * c^(2^(j+1)) := by
    unfold f
    rw [← traceStep, mul_pow, ← pow_mul, ← pow_succ]
    linear_combination -(c^(2^(j+1))) * CharTwo.add_self_eq_zero u
  have r : (∑ i ∈ range m, f (i+1)) = givenRoot m c u + c := by
    have w := sum_range_sub f m
    rw [sum_sub_distrib,last,z,sub_zero,sub_eq_iff_eq_add,← b,add_comm c] at w
    exact w
  have s : (∑ j ∈ range m, c^(2^(j+1))) = 0 := by
    have w := sum_range_sub (fun j => c^(2^j)) m
    rw [sum_sub_distrib,hc,pow_zero,pow_one,sub_self,sub_eq_zero] at w
    exact w.trans ht
  have sqr : (givenRoot m c u)^2 = givenRoot m c u + c := by
    conv => lhs; rw [b,← frobenius_def 2,map_sum]
    simp only [frobenius_def,t,sum_add_distrib,← mul_sum,r,s,mul_zero,add_zero]
  rw [quad,sqr,add_assoc,CharTwo.add_self_eq_zero]

theorem traceNecessary {K : Type} [Field K] [CharP K 2] {m : ℕ} (c x : K)
    (hx : x^(2^m) = x) (hr : quad c x = 0) : trB m c = 0 := by
  have e := CharTwo.add_eq_zero.mp hr
  rw [← e]
  have r : trB m (x^2+x) = (trB m x)^2 + trB m x := by
    unfold trB
    rw [← frobenius_def 2 (∑ j ∈ range m, x^(2^j)),map_sum]
    simp only [add_pow_char_pow (x^2) x 2, sum_add_distrib, frobenius_def]
    simp_rw [← pow_mul,mul_comm 2 (2^_)]
  rw [r,traceSq _ hx,CharTwo.add_self_eq_zero]

def claim_18 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Fintype K]
  [CharP K 2], Fintype.card K = 2^m → ∀ c u : K,
  (∃ x, quad c x = 0) → trB m u = 1 → quad c (givenRoot m c u) = 0

theorem prove_claim_18 : claim_18 := by
  rintro m hm K _ _ _ hk c u ⟨x,hx⟩ hu
  have f (y : K) : y^(2^m) = y := by rw [← hk,FiniteField.pow_card]
  exact traceRoot hm c u (f c) (traceNecessary c x (f x) hx) hu

def claim_19 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Fintype K]
  [CharP K 2] [Algebra BitF K], Fintype.card K = 2^m → ∀ c : K,
  (∃ x, quad c x = 0) ↔ trB m c = 0

theorem prove_claim_19 : claim_19 := by
  intro m hm K _ _ _ _ hk c
  have f (y : K) : y^(2^m) = y := by rw [← hk,FiniteField.pow_card]
  constructor
  · rintro ⟨x,hx⟩
    exact traceNecessary c x (f x) hx
  · intro ht
    have hd : Module.finrank BitF K = m := by
      have w := Module.card_eq_pow_finrank (K := BitF) (V := K)
      rw [hk, ZMod.card] at w
      exact Nat.pow_right_injective (a := 2) (by decide) w.symm
    obtain ⟨u,hu⟩ := Algebra.trace_surjective BitF K 1
    have w := FiniteField.algebraMap_trace_eq_sum_pow BitF K u
    rw [hu,map_one,hd,Nat.card_eq_fintype_card,ZMod.card] at w
    exact ⟨_, traceRoot hm c u (f c) ht w.symm⟩

def evens {K : Type} [Field K] (k : ℕ) (c : K) :=
  ∑ i ∈ range (k+1), c^(2^(2*i))

def odds {K : Type} [Field K] (k : ℕ) (c : K) :=
  ∑ i ∈ range k, c^(2^(2*i+1))

def claim_20 : Prop := ∀ (k : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2],
  Fintype.card K = 2^(2*k+1) → ∀ c : K, (∃ x, quad c x = 0) →
  evens k c = odds k c ∧ quad c (evens k c) = 0

theorem prove_claim_20 : claim_20 := by
  rintro k K _ _ _ hk c ⟨x,hx⟩
  have f (y : K) : y^(2^(2*k+1)) = y := by rw [← hk,FiniteField.pow_card]
  have t := traceNecessary c x (f x) hx
  have splitSum (r : ℕ) : trB (2*r+1) c = evens r c + odds r c := by
    induction r with
    | zero => simp [trB,evens,odds]
    | succ r ih =>
      unfold trB evens odds at *
      rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ (fun i => c^(2^(2*i))) (r+1),
        sum_range_succ (fun i => c^(2^(2*i+1))) r, show 2*(r+1) = 2*r+1+1 by omega]
      abel
  rw [splitSum,CharTwo.add_eq_zero] at t
  refine ⟨t,?_⟩
  have es : (evens k c)^2 = odds k c + c := by
    unfold evens odds
    rw [← frobenius_def,map_sum]
    simp only [frobenius_def,← pow_mul,← pow_succ]
    rw [sum_range_succ, f]
  rw [quad,es,← t,add_assoc,CharTwo.add_self_eq_zero]

theorem rmBlocks (m r i : ℕ) (hr : r < 2^m) (hi : i < 2^m) (b c : Bool) :
    rm (m+1) (if b then 2^m+r else r) (if c then 2^m+i else i) ↔
      rm m r i ∧ (b = true → c = true) := by
  have low (x k : ℕ) (u : Bool) (hk : k < m) :
      (if u then 2^m+x else x).testBit k = x.testBit k := by
    cases u <;> simp [Nat.testBit_two_pow_add_gt hk]
  have high (x : ℕ) (u : Bool) (hx : x < 2^m) :
      (if u then 2^m+x else x).testBit m = u := by
    cases u <;> simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hx]
  constructor
  · intro h
    constructor
    · intro k hk w
      rw [← low r k b hk] at w
      simpa only [low i k c hk] using h k (by omega) w
    · intro w
      rw [← high r b hr] at w
      simpa only [high i c hi] using h m (by omega) w
  · rintro ⟨h,g⟩ k hk
    by_cases e : k = m
    · subst k; rw [high r b hr,high i c hi]; exact g
    have t : k < m := by omega
    rw [low _ _ _ t,low _ _ _ t]
    exact h _ t

structure Work (K : Type) where
  val : K
  exp : ℕ
  add : ℕ
  mul : ℕ

variable {F : Type} [Field F]

def leaf (x : F) : Work F := ⟨x,0,0,0⟩
def plusW (x y : Work F) : Work F :=
  ⟨x.val+y.val,x.exp+y.exp,x.add+y.add+1,x.mul+y.mul⟩
def timesW (x y : Work F) : Work F :=
  ⟨x.val*y.val,x.exp+y.exp,x.add+y.add,x.mul+y.mul+1⟩
def powerW (x : F) (j : ℕ) : Work F := ⟨x^(2^j),if j = 0 then 0 else 1,0,0⟩
def totalW (s : Finset ℕ) (f : ℕ → Work F) : Work F :=
  ⟨∑ i ∈ s, (f i).val, ∑ i ∈ s, (f i).exp,
    (∑ i ∈ s, (f i).add) + (s.card-1), ∑ i ∈ s, (f i).mul⟩

def evalW (c x : F) := plusW (plusW (timesW (leaf x) (leaf x)) (leaf x)) (leaf c)

def claim_21 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Fintype K]
  [CharP K 2], Fintype.card K = 2^m → ∀ c : K,
    (∀ x, (evalW c x).val = quad c x) ∧
    (∑ x : K, (evalW c x).add) = 2^(m+1) ∧ (∑ x : K, (evalW c x).mul) = 2^m

theorem prove_claim_21 : claim_21 := by
  intro m hm K _ _ _ hk c
  simp [evalW,plusW,timesW,leaf,quad,hk,pow_succ]

def claim_22 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Fintype K]
  [CharP K 2], Fintype.card K = 2^m → ∀ c : K,
  let w := totalW (range m) (powerW c)
  w.val = trB m c ∧ w.exp = m-1 ∧ w.add = m-1 ∧ w.mul = 0

theorem prove_claim_22 : claim_22 := by
  intro m hm K _ _ _ hk c
  cases m with
  | zero => omega
  | succ n =>
    simp [totalW,powerW,trB,sum_range_succ']

def claim_23 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharP K 2] [Algebra BitF K]
  (E : K ≃ₗ[BitF] Bits (n+1)), ∃ t : Fin (n+1) → Net (n+1 + (n+1)),
    (∑ j, gates (t j)) = n+1 ∧ (n^2 ≤ n*(n+1)) ∧
    ∀ x y : K, ∀ j, runNet (Fin.append (E x) (E y)) (t j) = E (x+y) j

theorem prove_claim_23 : claim_23 := by
  intro n K _ _ _ E
  refine ⟨fun j => .gate (.wire (Fin.castAdd (n+1) j)) (.wire (Fin.natAdd (n+1) j)),
    by simp [gates],by rw [sq]; exact Nat.mul_le_mul_left n (Nat.le_succ _),?_⟩
  intro x y j
  simp only [runNet,Fin.append_left,Fin.append_right,map_add,Pi.add_apply]

def chenW (k : ℕ) (c : F) := totalW (range k) fun i => powerW c (2*i+1)
def cherlyW (m : ℕ) (c u : F) :=
  totalW (Ico 1 m) fun j => timesW (powerW c j) (leaf (trB j u))

theorem chenWork (k : ℕ) (c : F) : (chenW k c).val = odds k c ∧
    (chenW k c).exp = k ∧ (chenW k c).add = k-1 ∧ (chenW k c).mul = 0 := by
  simp [chenW,totalW,powerW,odds]

theorem cherlyWork (m : ℕ) (c u : F) : (cherlyW m c u).val = givenRoot m c u ∧
    (cherlyW m c u).exp = m-1 ∧ (cherlyW m c u).add = m-2 ∧ (cherlyW m c u).mul = m-1 := by
  have e : (∑ j ∈ Ico 1 m, if j = 0 then (0 : ℕ) else 1) = m-1 := by
    trans ∑ _j ∈ Ico 1 m, (1 : ℕ)
    · exact sum_congr rfl fun j hj => ite_eq_right (by have := (mem_Ico.mp hj).1; omega)
    · simp
  simp [cherlyW,totalW,powerW,timesW,leaf,givenRoot,e,Nat.sub_sub]

def claim_24 : Prop := ∀ (k : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2],
  Fintype.card K = 2^(2*k+1) → ∀ c : K, (∃ x, quad c x = 0) →
  let m : ℤ := 2*(k : ℤ)+1
  2*((chenW k c).exp : ℤ) = m-1 ∧ 2*((chenW k c).add : ℤ) = m-3

theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  have e := (h 0 BitF (by simp [BitF]) 0 ⟨0,by simp [quad]⟩).2
  norm_num [chenW,totalW] at e

def claim_25 : Prop := ∀ (m : ℕ), 0 < m → ∀ (K : Type) [Field K] [Fintype K]
  [CharP K 2], Fintype.card K = 2^m → ∀ c u : K,
  (∃ x, quad c x = 0) → trB m u = 1 →
  (cherlyW m c u).exp = m-1 ∧ ((cherlyW m c u).add : ℤ) = (m : ℤ)-2 ∧
  (cherlyW m c u).mul = m-1

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  have e := (h 1 (by decide) BitF (by simp [BitF]) 0 1 ⟨0,by simp [quad]⟩
    (by simp [trB])).2.1
  norm_num [cherlyW,totalW] at e

end Audit.A2814
