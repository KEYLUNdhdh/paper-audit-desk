import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489

/-!
Formalization of:
Tom Packebusch and Stephan Mertens,
Low Autocorrelation Binary Sequences (arXiv:1512.02475v2).
-/

-- ============================================================================
-- Part 1: Core Definitions
-- ============================================================================

def spinVal (b : Bool) : ℤ := if b then 1 else -1

def corr {N : ℕ} (s : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (N - k), spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + k, by omega⟩)

def energy {N : ℕ} (s : Fin N → Bool) : ℤ :=
  ∑ k ∈ Finset.Ico 1 N, (corr s k) ^ 2

noncomputable def meritFactor {N : ℕ} (s : Fin N → Bool) : ℝ :=
  (N : ℝ) ^ 2 / (2 * (energy s : ℝ))

def bk (N k : ℕ) : ℤ := (((N - k) % 2 : ℕ) : ℤ)

def IsBarker {N : ℕ} (s : Fin N → Bool) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < N → |corr s k| = bk N k

def IsSkewSymmetric {n : ℕ} (s : Fin (2 * n - 1) → Bool) : Prop :=
  ∀ (l : ℕ) (_ : 1 ≤ l) (_ : l ≤ n - 1),
    spinVal (s ⟨n - 1 + l, by omega⟩) = (-1 : ℤ) ^ l * spinVal (s ⟨n - 1 - l, by omega⟩)

def isFixed (N m : ℕ) (i : Fin N) : Bool :=
  decide (i.1 < m ∨ N - m ≤ i.1)

def agreesOnBoundary (N m : ℕ) (b s : Fin N → Bool) : Prop :=
  ∀ i : Fin N, isFixed N m i = true → s i = b i

def agreesFinset (N m : ℕ) (b : Fin N → Bool) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun s => ∀ i : Fin N, isFixed N m i = true → s i = b i)

private lemma mem_agreesFinset_self (N m : ℕ) (b : Fin N → Bool) :
    b ∈ agreesFinset N m b := by
  simp [agreesFinset]

def minEnergy (N m : ℕ) (b : Fin N → Bool) : ℤ :=
  (agreesFinset N m b).inf' ⟨b, mem_agreesFinset_self N m b⟩ energy

def minAbsCorr (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  (agreesFinset N m b).inf' ⟨b, mem_agreesFinset_self N m b⟩ (fun s => |corr s k|)

def minSqCorr (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  (agreesFinset N m b).inf' ⟨b, mem_agreesFinset_self N m b⟩ (fun s => (corr s k) ^ 2)

def relaxedMinEnergy (N m : ℕ) (b : Fin N → Bool) : ℤ :=
  ∑ k ∈ Finset.Ico 1 N, minSqCorr N m b k

def fixedCorr (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (N - k),
    if isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩ then
      spinVal (b ⟨i.1, by omega⟩) * spinVal (b ⟨i.1 + k, by omega⟩)
    else 0

def freeCorr (N m : ℕ) (s : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (N - k),
    if !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩) then
      spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + k, by omega⟩)
    else 0

def freeProdCount (N m k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (N - k) =>
    !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)).card

def freeSpinCount (N m k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N =>
    !isFixed N m i && decide (i.1 + k < N ∨ k ≤ i.1)).card

def mertensFHat (N m k : ℕ) : ℤ :=
  if N - m ≤ k then 0
  else if N ≤ 2 * k then 2 * ((N : ℤ) - (m : ℤ) - (k : ℤ))
  else (N : ℤ) - 2 * (m : ℤ)

def prestwichF (N m k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) - 2 * max ((m : ℤ) - (k : ℤ)) 0 - max ((k : ℤ) - (N : ℤ) + 2 * (m : ℤ)) 0

def symMod4 (x : ℤ) : ℤ :=
  let r := x % 4
  if r = 3 then -1 else r

def granularity (m k : ℕ) : ℕ :=
  if k ≤ m then 4 else 2

def symModG (x : ℤ) (g : ℕ) : ℤ :=
  if g = 4 then symMod4 x else x % 2

-- Chain sum of n products on n + 1 spins
def chainSum {n : ℕ} (t : Fin (n + 1) → Bool) : ℤ :=
  ∑ r : Fin n, spinVal (t r.castSucc) * spinVal (t r.succ)

-- Free subchain bounds for residue class j : Fin k
def chainLen (N k j : ℕ) : ℕ := (N - 1 - j) / k

def chainFreeIndices (N m k j : ℕ) : Finset ℕ :=
  (Finset.range (chainLen N k j + 1)).filter (fun q => m ≤ j + q * k ∧ j + q * k < N - m)

def chainUExtremes (N m : ℕ) (b : Fin N → Bool) (k j : ℕ) : ℤ × ℤ :=
  let L := chainLen N k j
  let Q := chainFreeIndices N m k j
  if hL : L = 0 then (0, 0)
  else if hQ : Q.Nonempty then
    let qmin := Q.min' hQ
    let qmax := Q.max' hQ
    let a := if qmin = 0 then 0 else qmin - 1
    let c := if qmax = L then L else qmax + 1
    let n : ℤ := (c : ℤ) - (a : ℤ)
    if ha : 0 < qmin ∧ qmax < L then
      if hbd : j + a * k < N ∧ j + c * k < N then
        let sa := b ⟨j + a * k, hbd.1⟩
        let sb := b ⟨j + c * k, hbd.2⟩
        let umin := if (sa = sb) ↔ Even (c - a) then -n else -(n - 2)
        let umax := if sa = sb then n else n - 2
        (umin, umax)
      else (0, 0)
    else (-n, n)
  else (0, 0)

def ukMin (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ j : Fin k, (chainUExtremes N m b k j.1).1

def ukMax (N m : ℕ) (b : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ j : Fin k, (chainUExtremes N m b k j.1).2

-- Symmetry operators R, C, A on Fin N -> Bool
def opR {N : ℕ} (s : Fin N → Bool) : Fin N → Bool :=
  fun i => s ⟨N - 1 - i.1, by omega⟩

def opC {N : ℕ} (s : Fin N → Bool) : Fin N → Bool :=
  fun i => !s i

def opA {N : ℕ} (s : Fin N → Bool) : Fin N → Bool :=
  fun i => if i.1 % 2 = 0 then !s i else s i

def permR (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  { toFun := opR
    invFun := opR
    left_inv := fun s => by funext i; dsimp [opR]; congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun s => by funext i; dsimp [opR]; congr 1; apply Fin.ext; dsimp only; omega }

def permC (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  { toFun := opC
    invFun := opC
    left_inv := fun s => by funext i; simp [opC]
    right_inv := fun s => by funext i; simp [opC] }

def permA (N : ℕ) : Equiv.Perm (Fin N → Bool) :=
  { toFun := opA
    invFun := opA
    left_inv := fun s => by funext i; dsimp [opA]; split_ifs <;> simp
    right_inv := fun s => by funext i; dsimp [opA]; split_ifs <;> simp }

def symGroup (N : ℕ) : Subgroup (Equiv.Perm (Fin N → Bool)) :=
  Subgroup.closure ({permR N, permC N, permA N} : Set (Equiv.Perm (Fin N → Bool)))

noncomputable def numSymClasses (N : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (symGroup N) (Fin N → Bool)))

-- Boundary spin configurations: (L, R) where L i = s_i and R i = s_{N - 1 - i}
abbrev BoundaryCfg (m : ℕ) := (Fin m → Bool) × (Fin m → Bool)

def bOpR {m : ℕ} (p : BoundaryCfg m) : BoundaryCfg m := (p.2, p.1)

def bOpC {m : ℕ} (p : BoundaryCfg m) : BoundaryCfg m := (fun i => !p.1 i, fun i => !p.2 i)

def bOpA (N : ℕ) {m : ℕ} (p : BoundaryCfg m) : BoundaryCfg m :=
  (fun i => if i.1 % 2 = 0 then !p.1 i else p.1 i,
   fun i => if (N - 1 - i.1) % 2 = 0 then !p.2 i else p.2 i)

def bPermR (m : ℕ) : Equiv.Perm (BoundaryCfg m) :=
  { toFun := bOpR
    invFun := bOpR
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨_, _⟩ => rfl }

def bPermC (m : ℕ) : Equiv.Perm (BoundaryCfg m) :=
  { toFun := bOpC
    invFun := bOpC
    left_inv := fun ⟨L, R⟩ => Prod.ext (funext fun i => by simp [bOpC]) (funext fun i => by simp [bOpC])
    right_inv := fun ⟨L, R⟩ => Prod.ext (funext fun i => by simp [bOpC]) (funext fun i => by simp [bOpC]) }

def bPermA (N m : ℕ) : Equiv.Perm (BoundaryCfg m) :=
  { toFun := bOpA N
    invFun := bOpA N
    left_inv := fun ⟨L, R⟩ => Prod.ext
      (funext fun i => by dsimp [bOpA]; split_ifs <;> simp)
      (funext fun i => by dsimp [bOpA]; split_ifs <;> simp)
    right_inv := fun ⟨L, R⟩ => Prod.ext
      (funext fun i => by dsimp [bOpA]; split_ifs <;> simp)
      (funext fun i => by dsimp [bOpA]; split_ifs <;> simp) }

def bSymGroup (N m : ℕ) : Subgroup (Equiv.Perm (BoundaryCfg m)) :=
  Subgroup.closure ({bPermR m, bPermC m, bPermA N m} : Set (Equiv.Perm (BoundaryCfg m)))

noncomputable def numBoundaryClasses (N m : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (bSymGroup N m) (BoundaryCfg m)))

-- Run-length encoding decoder for Table 1 (N = 14)
def rleToListAux : List ℕ → Bool → List Bool
  | [], _ => []
  | r :: rs, b => List.replicate r b ++ rleToListAux rs (!b)

def rleToSeq {N : ℕ} (runs : List ℕ) (h : (rleToListAux runs true).length = N) : Fin N → Bool :=
  fun i => (rleToListAux runs true).get ⟨i.1, by rw [h]; exact i.2⟩

def table1N14Reps : List (Fin 14 → Bool) :=
  [ rleToSeq [4, 1, 1, 1, 2, 2, 2, 1] rfl,
    rleToSeq [6, 2, 2, 1, 1, 1, 1] rfl,
    rleToSeq [5, 2, 2, 2, 1, 1, 1] rfl,
    rleToSeq [3, 3, 1, 1, 1, 2, 1, 2] rfl,
    rleToSeq [4, 1, 1, 1, 1, 2, 2, 2] rfl,
    rleToSeq [4, 2, 2, 1, 1, 1, 1, 2] rfl,
    rleToSeq [5, 2, 2, 1, 1, 1, 2] rfl,
    rleToSeq [5, 3, 1, 1, 1, 2, 1] rfl ]

-- ============================================================================
-- Part 2: All 27 Formalized Claims
-- ============================================================================

/-- Eq. (4) (eq:bk): |C_k| >= b_k = (N - k) mod 2 -/
def claim_1 : Prop :=
  ∀ (N : ℕ) (s : Fin N → Bool) (k : ℕ), 1 ≤ N → k < N →
    bk N k ≤ |corr s k|

/-- Eq. (5) (eq:merit-barker): Merit factor of a Barker sequence -/
def claim_2 : Prop :=
  ∀ (N : ℕ) (s : Fin N → Bool), 2 ≤ N → IsBarker s →
    meritFactor s = if Even N then (N : ℝ) else (N : ℝ) ^ 2 / ((N : ℝ) - 1)

/-- Eq. (7) (eq:skew-symmetry): Skewsymmetric odd-length sequences have C_k = 0 for odd k -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (s : Fin (2 * n - 1) → Bool), 1 ≤ n → IsSkewSymmetric s →
    ∀ k : ℕ, 1 ≤ k → k < 2 * n - 1 → Odd k → corr s k = 0

/-- Eq. (9) (eq:relaxation): Independent relaxation lower bound E_min^* <= E_min -/
def claim_4 : Prop :=
  ∀ (N m : ℕ) (b : Fin N → Bool), 1 ≤ N → 2 * m ≤ N →
    relaxedMinEnergy N m b = ∑ k ∈ Finset.Ico 1 N, (minAbsCorr N m b k) ^ 2 ∧
    relaxedMinEnergy N m b ≤ minEnergy N m b

/-- Eq. (11) (eq:spin-fk): Count of free spins appearing in C_k -/
def claim_5 : Prop :=
  ∀ (N m k : ℕ), 1 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N →
    (freeSpinCount N m k : ℤ) = mertensFHat N m k

/-- Eq. (10) (eq:C-bound-mertens), as printed -/
def claim_6 : Prop :=
  ∀ (N m k : ℕ) (b s_star : Fin N → Bool),
    1 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N →
    agreesOnBoundary N m b s_star →
    max (bk N k) (|corr s_star k| - 2 * mertensFHat N m k) ≤ minAbsCorr N m b k

/-- Eq. (12) (eq:C-bound-prestwich): Prestwich product bound -/
def claim_7 : Prop :=
  ∀ (N m k : ℕ) (b : Fin N → Bool),
    1 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N →
    (N - m ≤ k → ∀ s, agreesOnBoundary N m b s → fixedCorr N m b k = corr s k) ∧
    max (bk N k) (|fixedCorr N m b k| - (freeProdCount N m k : ℤ)) ≤ minAbsCorr N m b k

/-- Eq. (13) (eq:product-fk): Closed-form free product count for k <= N - m -/
def claim_8 : Prop :=
  ∀ (N m k : ℕ), 1 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N → k ≤ N - m →
    (freeProdCount N m k : ℤ) = prestwichF N m k

/-- Eq. (14) (eq:cancellations) and Prestwich parity improvement -/
def claim_9 : Prop :=
  (∀ sa si sb : Bool,
    spinVal sa * spinVal si + spinVal si * spinVal sb =
      spinVal si * (spinVal sa + spinVal sb) ∧
    (sa ≠ sb → spinVal sa * spinVal si + spinVal si * spinVal sb = 0) ∧
    (sa = sb →
      spinVal sa * spinVal si + spinVal si * spinVal sb = 2 ∨
      spinVal sa * spinVal si + spinVal si * spinVal sb = -2)) ∧
  (∀ (ck : ℤ) (b : ℕ) (reinf : Fin b → Bool),
    let fk' : ℤ := 2 * (b : ℤ)
    let Ck : ℤ := ck + ∑ r : Fin b, (if reinf r then (2 : ℤ) else -2)
    Even ck → ck % 4 ≠ fk' % 4 → 2 ≤ |Ck|)

/-- Eq. (15) (eq:willms): (N - C_{N-k}) = C_k (mod 4) -/
def claim_10 : Prop :=
  ∀ (N : ℕ) (s : Fin N → Bool) (k : ℕ), 2 ≤ N → 1 ≤ k → k < N →
    ((N : ℤ) - corr s (N - k)) ≡ corr s k [ZMOD 4]

/-- Eq. (16) (eq:C-bound-wiggenbrock): Wiggenbrock mod-4 bound -/
def claim_11 : Prop :=
  ∀ (N m k : ℕ) (b s : Fin N → Bool),
    2 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N - m →
    agreesOnBoundary N m b s →
    (k ≤ m → |symMod4 ((N : ℤ) - corr b (N - k))| ≤ |corr s k|) ∧
    (m < k → bk N k ≤ |corr s k|)

/-- Eq. (17) (eq:C-bound-combined): Combined Prestwich + Wiggenbrock bound -/
def claim_12 : Prop :=
  ∀ (N m k : ℕ) (b s : Fin N → Bool),
    2 ≤ N → 2 * m ≤ N → 1 ≤ k → k < N - m →
    agreesOnBoundary N m b s →
    (k ≤ m →
      max |symMod4 ((N : ℤ) - corr b (N - k))| (|fixedCorr N m b k| - (freeProdCount N m k : ℤ)) ≤
        |corr s k|) ∧
    (m < k →
      max (bk N k) (|fixedCorr N m b k| - (freeProdCount N m k : ℤ)) ≤ |corr s k|)

/-- Eq. (22) (eq:Ck-chains): Chain decomposition of C_k -/
def claim_13 : Prop :=
  ∀ (N : ℕ) (s : Fin N → Bool) (k : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ k) (_ : k < N),
    corr s k =
      ∑ j : Fin k, ∑ q : Fin ((N - 1 - j.1) / k),
        spinVal (s ⟨j.1 + q.1 * k, by
          have hq := q.2
          have hj := j.2
          have hmul : (q.1 + 1) * k ≤ ((N - 1 - j.1) / k) * k := Nat.mul_le_mul_right k hq
          have hdiv := Nat.div_mul_le_self (N - 1 - j.1) k
          have : q.1 * k + k = (q.1 + 1) * k := by ring
          omega⟩) *
        spinVal (s ⟨j.1 + (q.1 + 1) * k, by
          have hq := q.2
          have hj := j.2
          have hmul : (q.1 + 1) * k ≤ ((N - 1 - j.1) / k) * k := Nat.mul_le_mul_right k hq
          have hdiv := Nat.div_mul_le_self (N - 1 - j.1) k
          omega⟩)

/-- Section 3.1.5 (C_3, N=12 example), as printed -/
def claim_14 : Prop :=
  ∀ s : Fin 12 → Bool,
    let p : Fin 12 → Fin 12 → ℤ := fun a b => spinVal (s a) * spinVal (s b)
    let printedMid : ℤ :=
      p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3
    let chainRhs : ℤ :=
      (p 0 3 + p 3 6 + p 6 9) + (p 1 4 + p 4 7 + p 7 10) + (p 2 5 + p 5 8 + p 8 11)
    corr s 3 = printedMid ∧ printedMid = chainRhs

/-- Eq. (24) (eq:u-values-free): Achievable values of a free chain with at least one free endpoint -/
def claim_15 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    (∀ (sa : Bool) (v : ℤ),
      (∃ t : Fin (n + 1) → Bool, t 0 = sa ∧ chainSum t = v) ↔
        (-(n : ℤ) ≤ v ∧ v ≤ (n : ℤ) ∧ (2 : ℤ) ∣ (v + (n : ℤ)))) ∧
    (∀ (sb : Bool) (v : ℤ),
      (∃ t : Fin (n + 1) → Bool, t ⟨n, Nat.lt_succ_self n⟩ = sb ∧ chainSum t = v) ↔
        (-(n : ℤ) ≤ v ∧ v ≤ (n : ℤ) ∧ (2 : ℤ) ∣ (v + (n : ℤ)))) ∧
    (∀ (v : ℤ),
      (∃ t : Fin (n + 1) → Bool, chainSum t = v) ↔
        (-(n : ℤ) ≤ v ∧ v ≤ (n : ℤ) ∧ (2 : ℤ) ∣ (v + (n : ℤ))))

/-- Eq. (25) (eq:u-values-fixed): Achievable values of a free chain with both endpoints fixed -/
def claim_16 : Prop :=
  ∀ (n : ℕ) (sa sb : Bool) (v : ℤ), 2 ≤ n →
    let umin : ℤ := if (sa = sb) ↔ Even n then -(n : ℤ) else -((n : ℤ) - 2)
    let umax : ℤ := if sa = sb then (n : ℤ) else (n : ℤ) - 2
    (∃ t : Fin (n + 1) → Bool,
        t 0 = sa ∧ t ⟨n, Nat.lt_succ_self n⟩ = sb ∧ chainSum t = v) ↔
      (umin ≤ v ∧ v ≤ umax ∧ (4 : ℤ) ∣ (v - umin))

/-- Eq. (19)-(20) (eq:granularity, eq:u-values): Granularity g_k and exact range of u_k -/
def claim_17 : Prop :=
  ∀ (N m k : ℕ) (b : Fin N → Bool) (v : ℤ),
    1 ≤ N → 2 * m < N → 1 ≤ k → k < N - m →
    let g : ℤ := (granularity m k : ℤ)
    let Umin := ukMin N m b k
    let Umax := ukMax N m b k
    (∃ s : Fin N → Bool, agreesOnBoundary N m b s ∧ freeCorr N m s k = v) ↔
      (Umin ≤ v ∧ v ≤ Umax ∧ g ∣ (v - Umin))

/-- Eq. (21) (eq:min-Ck), as printed (missing minus sign on second branch) -/
def claim_18 : Prop :=
  ∀ (N m k : ℕ) (b : Fin N → Bool),
    1 ≤ N → 2 * m < N → 1 ≤ k → k < N - m →
    let ck := fixedCorr N m b k
    let Umin := ukMin N m b k
    let Umax := ukMax N m b k
    let g := granularity m k
    minAbsCorr N m b k =
      if -ck ≤ Umin then ck + Umin
      else if Umax ≤ -ck then ck + Umax
      else |symModG (-ck - Umin) g|

/-- Section 3.2: Energy and autocorrelation behavior under R, C, A -/
def claim_19 : Prop :=
  ∀ (N : ℕ) (s : Fin N → Bool), 1 ≤ N →
    (∀ k : ℕ, k < N → corr (opC s) k = corr s k) ∧
    (∀ k : ℕ, k < N → corr (opR s) k = corr s k) ∧
    (∀ k : ℕ, k < N → corr (opA s) k = if Even k then corr s k else -corr s k) ∧
    energy (opC s) = energy s ∧ energy (opR s) = energy s ∧ energy (opA s) = energy s

/-- Appendix A: Group structure of G_e (order 8, iso to D_4) and G_o (order 8, abelian, g^2 = I) -/
def claim_20 : Prop :=
  (∀ N : ℕ, 2 ≤ N → Even N →
    Nat.card (symGroup N) = 8 ∧
    (∃ g h : symGroup N, g * h ≠ h * g) ∧
    Nonempty (symGroup N ≃* DihedralGroup 4)) ∧
  (∀ N : ℕ, 3 ≤ N → Odd N →
    Nat.card (symGroup N) = 8 ∧
    (∀ g h : symGroup N, g * h = h * g) ∧
    (∀ g : symGroup N, g * g = 1))

/-- Eq. (A.3) (eq:sym-classes-even-N): Number of symmetry classes for even N >= 2 -/
def claim_21 : Prop :=
  ∀ N : ℕ, 2 ≤ N → Even N →
    (numSymClasses N : ℝ) = (2 : ℝ) ^ ((N : ℤ) - 3) + (2 : ℝ) ^ (((N / 2 : ℕ) : ℤ) - 2)

/-- Eq. (A.4) (eq:sym-classes-odd-N): Number of symmetry classes for odd N >= 3 -/
def claim_22 : Prop :=
  ∀ N : ℕ, 3 ≤ N → Odd N →
    (numSymClasses N : ℝ) = (2 : ℝ) ^ ((N : ℤ) - 3) + (2 : ℝ) ^ ((((N - 1) / 2 : ℕ) : ℤ) - 1)

/-- Eq. (A.5) (eq:sym-classes-N), as printed -/
def claim_23 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (numSymClasses N : ℝ) =
      (2 : ℝ) ^ ((N : ℝ) - 3) + (2 : ℝ) ^ (((N : ℝ) - 1) / 2 - 2 + ((N % 2 : ℕ) : ℝ))

/-- Eq. (A.6) (eq:m-classes-even-N): Boundary symmetry classes for even N -/
def claim_24 : Prop :=
  ∀ N m : ℕ, 2 ≤ N → Even N → 1 ≤ m → 2 * m ≤ N →
    (numBoundaryClasses N m : ℝ) = (2 : ℝ) ^ ((2 * m : ℤ) - 3) + (2 : ℝ) ^ ((m : ℤ) - 2)

/-- Eq. (A.7) (eq:m-classes-odd-N), as printed (fails at m = 1) -/
def claim_25 : Prop :=
  ∀ N m : ℕ, 3 ≤ N → Odd N → 1 ≤ m → 2 * m ≤ N →
    (numBoundaryClasses N m : ℝ) = (2 : ℝ) ^ ((2 * m : ℤ) - 3) + (2 : ℝ) ^ ((m : ℤ) - 1)

/-- Eq. (26) (eq:m-classes), as printed (fails for odd N, m = 1) -/
def claim_26 : Prop :=
  ∀ N m : ℕ, 2 ≤ N → 1 ≤ m → 2 * m ≤ N →
    (numBoundaryClasses N m : ℝ) =
      (2 : ℝ) ^ ((2 * m : ℤ) - 3) + (2 : ℝ) ^ ((m : ℤ) - 2 + ((N % 2 : ℕ) : ℤ))

/-- Table 1 (tab:labs-1, N = 14 completeness modulo symmetries), as printed -/
def claim_27 : Prop :=
  (∀ s : Fin 14 → Bool, 19 ≤ energy s) ∧
  (∀ s : Fin 14 → Bool, (∀ t : Fin 14 → Bool, energy s ≤ energy t) →
    ∃ r ∈ table1N14Reps, ∃ g : symGroup 14, g.1 r = s)

-- ============================================================================
-- Part 3: Proofs of Claims 1-14
-- ============================================================================

private lemma spinVal_sq (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> rfl

private lemma spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> rfl

private lemma spinVal_abs (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

private lemma spinVal_mod_two (b : Bool) : spinVal b ≡ 1 [ZMOD 2] := by
  cases b <;> decide

theorem prove_claim_1 : claim_1 := by
  intro N s k _ _
  have hmod : corr s k ≡ ((N - k : ℕ) : ℤ) [ZMOD 2] := by
    unfold corr
    have h1 : ∀ i : Fin (N - k),
        spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + k, by omega⟩) ≡ (1 : ℤ) [ZMOD 2] := by
      intro i
      simpa using (spinVal_mod_two _).mul (spinVal_mod_two _)
    have hsum := Int.ModEq.sum (s := (Finset.univ : Finset (Fin (N - k)))) fun i _ => h1 i
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum
  unfold bk
  have hmod' : corr s k % 2 = (((N - k) % 2 : ℕ) : ℤ) := by
    have := Int.ModEq.eq hmod
    simpa [Int.natCast_emod] using this
  have hcases : (N - k) % 2 = 0 ∨ (N - k) % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]; simp
  · rw [h1] at hmod' ⊢
    have hne : corr s k ≠ 0 := by omega
    have : 1 ≤ |corr s k| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    exact_mod_cast this

private lemma sum_mod_two_Ico (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, (((N - k) % 2 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) := by
  have hbij : ∑ k ∈ Finset.Ico 1 N, (((N - k) % 2 : ℕ) : ℤ) =
      ∑ j ∈ Finset.Ico 1 N, ((j % 2 : ℕ) : ℤ) := by
    refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨N - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl
  rw [hbij]
  clear hbij
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih]
      norm_cast
      omega

theorem prove_claim_2 : claim_2 := by
  intro N s hN hB
  have hE : energy s = ((N / 2 : ℕ) : ℤ) := by
    unfold energy
    have hterm : ∀ k ∈ Finset.Ico 1 N, (corr s k) ^ 2 = (((N - k) % 2 : ℕ) : ℤ) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have habs := hB k hk.1 hk.2
      have hsq : (corr s k) ^ 2 = |corr s k| ^ 2 := (sq_abs _).symm
      rw [hsq, habs, bk]
      have : (N - k) % 2 = 0 ∨ (N - k) % 2 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_congr rfl hterm, sum_mod_two_Ico]
  unfold meritFactor
  rw [hE]
  split_ifs with hev
  · rcases hev with ⟨t, rfl⟩
    have ht : 1 ≤ t := by omega
    have hdiv : (t + t) / 2 = t := by omega
    rw [hdiv]
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    push_cast
    field_simp [ht0]
    ring
  · have hodd : Odd N := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨t, rfl⟩
    have ht : 1 ≤ t := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [hdiv]
    push_cast
    congr 1
    ring

private lemma skew_reflect {n : ℕ} (hn : 1 ≤ n) {s : Fin (2 * n - 1) → Bool}
    (hsk : IsSkewSymmetric s) (x : Fin (2 * n - 1)) :
    spinVal (s ⟨2 * n - 2 - x.1, by omega⟩) =
      (if (x.1 + (n - 1)) % 2 = 0 then (1 : ℤ) else -1) * spinVal (s x) := by
  by_cases hx : n - 1 ≤ x.1
  · by_cases heq : x.1 = n - 1
    · have hx1 : (⟨2 * n - 2 - x.1, by omega⟩ : Fin (2 * n - 1)) = x := Fin.ext (by dsimp; omega)
      have hpar : (x.1 + (n - 1)) % 2 = 0 := by omega
      rw [hx1, if_pos hpar, one_mul]
    · let l := x.1 - (n - 1)
      have hl1 : 1 ≤ l := by omega
      have hl2 : l ≤ n - 1 := by omega
      have h1 := hsk l hl1 hl2
      have ha : (⟨n - 1 + l, by omega⟩ : Fin (2 * n - 1)) = x := Fin.ext (by dsimp [l]; omega)
      have hb : (⟨n - 1 - l, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * n - 2 - x.1, by omega⟩ :=
        Fin.ext (by dsimp [l]; omega)
      rw [ha, hb] at h1
      have hpar : (x.1 + (n - 1)) % 2 = l % 2 := by dsimp [l]; omega
      rw [hpar, h1]
      have hpow : (-1 : ℤ) ^ l = if l % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, if_pos (by omega), show m + m = 2 * m by ring, pow_mul]; norm_num
        · rw [hm, if_neg (by omega), pow_add, pow_mul]; norm_num
      rw [hpow]; split_ifs <;> ring
  · let l := (n - 1) - x.1
    have hl1 : 1 ≤ l := by omega
    have hl2 : l ≤ n - 1 := by omega
    have h1 := hsk l hl1 hl2
    have ha : (⟨n - 1 + l, by omega⟩ : Fin (2 * n - 1)) = ⟨2 * n - 2 - x.1, by omega⟩ :=
      Fin.ext (by dsimp [l]; omega)
    have hb : (⟨n - 1 - l, by omega⟩ : Fin (2 * n - 1)) = x := Fin.ext (by dsimp [l]; omega)
    rw [ha, hb] at h1
    have hpar : (x.1 + (n - 1)) % 2 = l % 2 := by dsimp [l]; omega
    rw [hpar, h1]
    have hpow : (-1 : ℤ) ^ l = if l % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, if_pos (by omega), show m + m = 2 * m by ring, pow_mul]; norm_num
      · rw [hm, if_neg (by omega), pow_add, pow_mul]; norm_num
    rw [hpow]

theorem prove_claim_3 : claim_3 := by
  intro n s hn hsk k hk1 hkn hodd
  have hneg : corr s k = -corr s k := by
    unfold corr
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => (⟨(2 * n - 1 - k) - 1 - i.1, by omega⟩ : Fin (2 * n - 1 - k)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨(2 * n - 1 - k) - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro i _
      dsimp only
      have h1 := skew_reflect hn hsk ⟨i.1 + k, by omega⟩
      have h2 := skew_reflect hn hsk ⟨i.1, by omega⟩
      have hi1 : (⟨2 * n - 2 - (i.1 + k), by omega⟩ : Fin (2 * n - 1)) =
          ⟨2 * n - 1 - k - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi2 : (⟨2 * n - 2 - i.1, by omega⟩ : Fin (2 * n - 1)) =
          ⟨2 * n - 1 - k - 1 - i.1 + k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hi1, ← hi2, h1, h2]
      rcases hodd with ⟨m, hm⟩
      have hpar : (i.1 + k + (n - 1)) % 2 ≠ (i.1 + (n - 1)) % 2 := by omega
      have h01 : (i.1 + (n - 1)) % 2 = 0 ∨ (i.1 + (n - 1)) % 2 = 1 := by omega
      have h02 : (i.1 + k + (n - 1)) % 2 = 0 ∨ (i.1 + k + (n - 1)) % 2 = 1 := by omega
      rcases h01 with ha | ha <;> rcases h02 with hb | hb
      · omega
      · simp [ha, hb]; ring
      · simp [ha, hb]; ring
      · omega
  omega

theorem prove_claim_4 : claim_4 := by
  intro N m b hN hm
  have hsq : ∀ k, minSqCorr N m b k = (minAbsCorr N m b k) ^ 2 := by
    intro k
    unfold minSqCorr minAbsCorr
    apply le_antisymm
    · obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' ⟨b, mem_agreesFinset_self N m b⟩ (fun s => |corr s k|)
      rw [hmin, sq_abs]
      exact Finset.inf'_le (fun t => (corr t k) ^ 2) hs
    · refine Finset.le_inf' _ _ fun s hs => ?_
      have hle : (agreesFinset N m b).inf' ⟨b, mem_agreesFinset_self N m b⟩ (fun t => |corr t k|) ≤ |corr s k| :=
        Finset.inf'_le _ hs
      have hnn : 0 ≤ (agreesFinset N m b).inf' ⟨b, mem_agreesFinset_self N m b⟩ (fun t => |corr t k|) :=
        Finset.le_inf' _ _ fun t _ => abs_nonneg _
      rw [← sq_abs (corr s k)]
      nlinarith
  refine ⟨Finset.sum_congr rfl fun k _ => hsq k, ?_⟩
  unfold relaxedMinEnergy minEnergy
  refine Finset.le_inf' _ _ fun s hs => ?_
  unfold energy
  exact Finset.sum_le_sum fun k _ => Finset.inf'_le (fun t => (corr t k) ^ 2) hs

private lemma card_fin_filter_Ico (N a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter (fun i : Fin N => a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun i : Fin N => a ≤ i.1 ∧ i.1 < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    · intro i1 _ i2 _ h; exact Fin.ext h
    · intro x hx; rw [Finset.mem_Ico] at hx
      exact ⟨⟨x, by omega⟩, by simp [hx.1, hx.2], rfl⟩
  rw [hbij, Nat.card_Ico]

theorem prove_claim_5 : claim_5 := by
  intro N m k hN hm hk1 hkN
  unfold freeSpinCount mertensFHat
  have hfilt : (Finset.univ.filter fun i : Fin N =>
        !isFixed N m i && decide (i.1 + k < N ∨ k ≤ i.1)) =
      Finset.univ.filter fun i : Fin N =>
        (m ≤ i.1 ∧ i.1 < N - m) ∧ (i.1 + k < N ∨ k ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFixed,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [hfilt]
  split_ifs with h1 h2
  · have hemp : (Finset.univ.filter fun i : Fin N =>
        (m ≤ i.1 ∧ i.1 < N - m) ∧ (i.1 + k < N ∨ k ≤ i.1)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty]; rfl
  · have hunion : (Finset.univ.filter fun i : Fin N =>
        (m ≤ i.1 ∧ i.1 < N - m) ∧ (i.1 + k < N ∨ k ≤ i.1)) =
      (Finset.univ.filter fun i : Fin N => m ≤ i.1 ∧ i.1 < N - k) ∪
      (Finset.univ.filter fun i : Fin N => k ≤ i.1 ∧ i.1 < N - m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin N => m ≤ i.1 ∧ i.1 < N - k)
        (Finset.univ.filter fun i : Fin N => k ≤ i.1 ∧ i.1 < N - m) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      card_fin_filter_Ico N m (N - k) (by omega), card_fin_filter_Ico N k (N - m) (by omega)]
    omega
  · have heq : (Finset.univ.filter fun i : Fin N =>
        (m ≤ i.1 ∧ i.1 < N - m) ∧ (i.1 + k < N ∨ k ≤ i.1)) =
      Finset.univ.filter fun i : Fin N => m ≤ i.1 ∧ i.1 < N - m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, card_fin_filter_Ico N m (N - m) (by omega)]
    omega

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  let b : Fin 5 → Bool := fun _ => true
  have h1 := h 5 2 1 b b (by omega) (by omega) (by omega) (by omega) (fun _ _ => rfl)
  let s : Fin 5 → Bool := fun i => decide (i.1 ≠ 2)
  have hs : s ∈ agreesFinset 5 2 b := by decide
  have hmin : minAbsCorr 5 2 b 1 ≤ |corr s 1| := Finset.inf'_le (fun t => |corr t 1|) hs
  have hcs : |corr s 1| = 0 := by decide
  have hrhs : max (bk 5 1) (|corr b 1| - 2 * mertensFHat 5 2 1) = 2 := by decide
  omega

private lemma corr_eq_fixed_add_free (N m k : ℕ) (b s : Fin N → Bool)
    (hag : agreesOnBoundary N m b s) :
    corr s k = fixedCorr N m b k + freeCorr N m s k := by
  unfold corr fixedCorr freeCorr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hf : (isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩) = true
  · rw [hf]; simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero]
    have h1 := (Bool.and_eq_true _ _).mp hf
    rw [hag _ h1.1, hag _ h1.2]
  · have hf' : (isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩) = false :=
      Bool.eq_false_iff.mpr hf
    simp [hf']

private lemma abs_freeCorr_le (N m k : ℕ) (s : Fin N → Bool) :
    |freeCorr N m s k| ≤ (freeProdCount N m k : ℤ) := by
  unfold freeCorr freeProdCount
  calc |∑ i : Fin (N - k),
        if !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩) then
          spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + k, by omega⟩)
        else 0|
      ≤ ∑ i : Fin (N - k),
        |if !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩) then
          spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + k, by omega⟩)
        else 0| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (N - k),
        if !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [abs_mul, spinVal_abs, spinVal_abs, mul_one]
      · simp
    _ = ((Finset.univ.filter fun i : Fin (N - k) =>
          !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)).card : ℤ) := by
      simp [Finset.sum_boole]

theorem prove_claim_7 : claim_7 := by
  intro N m k b hN hm hk1 hkN
  constructor
  · intro hkm s hag
    rw [corr_eq_fixed_add_free N m k b s hag]
    have hzero : freeCorr N m s k = 0 := by
      unfold freeCorr
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : isFixed N m ⟨i.1, by omega⟩ = true := by simp [isFixed]; omega
      have h2 : isFixed N m ⟨i.1 + k, by omega⟩ = true := by simp [isFixed]; omega
      simp [h1, h2]
    omega
  · unfold minAbsCorr
    refine Finset.le_inf' _ _ fun s hs => ?_
    have hag : agreesOnBoundary N m b s := (Finset.mem_filter.mp hs).2
    refine max_le (prove_claim_1 N s k hN hkN) ?_
    have hsplit := corr_eq_fixed_add_free N m k b s hag
    have hfree := abs_freeCorr_le N m k s
    have htri : |fixedCorr N m b k| ≤ |corr s k| + |freeCorr N m s k| := by
      calc |fixedCorr N m b k| = |corr s k - freeCorr N m s k| := by congr 1; omega
        _ ≤ |corr s k| + |freeCorr N m s k| := abs_sub _ _
    omega

theorem prove_claim_8 : claim_8 := by
  intro N m k hN h2m hk1 hkN hkm
  unfold freeProdCount prestwichF
  have hcard_add :
      ((Finset.univ : Finset (Fin (N - k))).filter fun i : Fin (N - k) =>
        !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)).card +
      ((Finset.univ : Finset (Fin (N - k))).filter fun i : Fin (N - k) =>
        ¬ !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)).card =
      N - k := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          ((Finset.univ : Finset (Fin (N - k))).filter fun i : Fin (N - k) =>
            !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)) ∪
          ((Finset.univ : Finset (Fin (N - k))).filter fun i : Fin (N - k) =>
            ¬ !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
  have hcompl :
      ((Finset.univ : Finset (Fin (N - k))).filter fun i : Fin (N - k) =>
        ¬ !(isFixed N m ⟨i.1, by omega⟩ && isFixed N m ⟨i.1 + k, by omega⟩)).card =
      ((Finset.range (N - k)).filter fun i =>
        (i < m ∨ N - m ≤ i) ∧ (i + k < m ∨ N - m ≤ i + k)).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.and_eq_false_iff, not_or, Bool.not_eq_false, isFixed, decide_eq_true_eq] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨i.2, hi.1, hi.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.and_eq_false_iff, not_or, Bool.not_eq_false, isFixed, decide_eq_true_eq]
      exact ⟨hi.2.1, hi.2.2⟩
  let A : Finset ℕ := Finset.Ico 0 (m - k)
  let B : Finset ℕ := Finset.Ico (N - m) (N - k)
  let C : Finset ℕ := Finset.Ico (N - m - k) m
  have hpart :
      ((Finset.range (N - k)).filter fun i =>
        (i < m ∨ N - m ≤ i) ∧ (i + k < m ∨ N - m ≤ i + k)) = (A ∪ B) ∪ C := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico, A, B, C]
    omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [Finset.mem_Ico, A, B] at hiA hiB
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro i hiAB hiC
    simp only [Finset.mem_union, Finset.mem_Ico, A, B, C] at hiAB hiC
    omega
  have hfixed_card :
      ((Finset.range (N - k)).filter fun i =>
        (i < m ∨ N - m ≤ i) ∧ (i + k < m ∨ N - m ≤ i + k)).card =
      (m - k) + ((N - k) - (N - m)) + (m - (N - m - k)) := by
    rw [hpart, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    simp [A, B, C]
  omega

theorem prove_claim_9 : claim_9 := by
  constructor
  · intro sa si sb
    refine ⟨by ring, ?_, ?_⟩
    · intro hne; cases sa <;> cases sb <;> cases si <;> simp_all [spinVal]
    · intro heq; subst heq; cases sa <;> cases si <;> simp [spinVal]
  · intro ck b reinf fk' Ck hck hmod
    have hsum_mod : (∑ r : Fin b, (if reinf r then (2 : ℤ) else -2)) ≡ (2 * (b : ℤ)) [ZMOD 4] := by
      have h1 : ∀ r : Fin b, (if reinf r then (2 : ℤ) else -2) ≡ (2 : ℤ) [ZMOD 4] := by
        intro r; cases reinf r <;> decide
      have h2 := Int.ModEq.sum (s := (Finset.univ : Finset (Fin b))) fun r _ => h1 r
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using h2
    have hCk_mod : Ck ≡ ck + fk' [ZMOD 4] := Int.ModEq.add_left ck hsum_mod
    have hCk_rem : Ck % 4 = (ck + fk') % 4 := Int.ModEq.eq hCk_mod
    rcases hck with ⟨t, rfl⟩
    have hfk_eq : fk' = 2 * (b : ℤ) := rfl
    rw [hfk_eq] at hmod hCk_rem
    have hrem2 : Ck % 4 = 2 := by omega
    have : 2 ≤ |Ck| := by
      rcases lt_or_ge Ck 0 with hlt | hge
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_nonneg hge]; omega
    exact this

private lemma corr_all_true (N k : ℕ) :
    corr (fun _ : Fin N => true) k = ((N - k : ℕ) : ℤ) := by
  unfold corr
  simp [spinVal, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma corr_flip_add_compl {N : ℕ} (s : Fin N → Bool) (p : Fin N) (k : ℕ)
    (hk1 : 1 ≤ k) (hkN : k < N) :
    let s' : Fin N → Bool := Function.update s p (!s p)
    (corr s' k + corr s' (N - k)) ≡ (corr s k + corr s (N - k)) [ZMOD 4] := by
  intro s'
  have hdiff : ∀ (m : ℕ), 1 ≤ m → m < N →
      corr s' m - corr s m =
        (if h1 : p.1 + m < N then -2 * (spinVal (s p) * spinVal (s ⟨p.1 + m, h1⟩)) else 0) +
        (if h2 : m ≤ p.1 then -2 * (spinVal (s ⟨p.1 - m, by omega⟩) * spinVal (s p)) else 0) := by
    intro m hm1 hmN
    unfold corr
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (N - m),
        spinVal (s' ⟨i.1, by omega⟩) * spinVal (s' ⟨i.1 + m, by omega⟩) -
        spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + m, by omega⟩) =
        (if i.1 = p.1 then -2 * (spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + m, by omega⟩)) else 0) +
        (if i.1 + m = p.1 then -2 * (spinVal (s ⟨i.1, by omega⟩) * spinVal (s ⟨i.1 + m, by omega⟩)) else 0) := by
      intro i
      have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + m, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      by_cases h1 : i.1 = p.1
      · have h2 : i.1 + m ≠ p.1 := by omega
        have heq1 : (⟨i.1, by omega⟩ : Fin N) = p := Fin.ext h1
        have hne2 : (⟨i.1 + m, by omega⟩ : Fin N) ≠ p := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [if_pos h1, if_neg h2, add_zero]
        dsimp only [s']
        rw [heq1, Function.update_self, Function.update_of_ne hne2, spinVal_not]
        ring
      · by_cases h2 : i.1 + m = p.1
        · have heq2 : (⟨i.1 + m, by omega⟩ : Fin N) = p := Fin.ext h2
          have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ p := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [if_neg h1, if_pos h2, zero_add]
          dsimp only [s']
          rw [heq2, Function.update_self, Function.update_of_ne hne1, spinVal_not]
          ring
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ p := fun h => h1 (congrArg Fin.val h)
          have hne2 : (⟨i.1 + m, by omega⟩ : Fin N) ≠ p := fun h => h2 (congrArg Fin.val h)
          rw [if_neg h1, if_neg h2, add_zero]
          dsimp only [s']
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2, sub_self]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
    congr 1
    · by_cases hp : p.1 + m < N
      · rw [dif_pos hp, Finset.sum_eq_single (⟨p.1, by omega⟩ : Fin (N - m))]
        · simp only [↓reduceIte]
        · intro i _ hi; rw [if_neg]; intro h; exact hi (Fin.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hp]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; omega
    · by_cases hp : m ≤ p.1
      · rw [dif_pos hp, Finset.sum_eq_single (⟨p.1 - m, by omega⟩ : Fin (N - m))]
        · have hsub : p.1 - m + m = p.1 := Nat.sub_add_cancel hp
          have hfe : (⟨p.1 - m + m, by omega⟩ : Fin N) = p := Fin.ext hsub
          simp only [hsub, ↓reduceIte, hfe]
        · intro i _ hi; rw [if_neg]; intro h; exact hi (Fin.ext (by dsimp; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hp]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; omega
  have hd1 := hdiff k hk1 hkN
  have hd2 := hdiff (N - k) (by omega) (by omega)
  have hsum : (corr s' k + corr s' (N - k)) - (corr s k + corr s (N - k)) =
      (if h1 : p.1 + k < N then -2 * (spinVal (s p) * spinVal (s ⟨p.1 + k, h1⟩))
       else -2 * (spinVal (s ⟨p.1 - (N - k), by omega⟩) * spinVal (s p))) +
      (if h2 : k ≤ p.1 then -2 * (spinVal (s ⟨p.1 - k, by omega⟩) * spinVal (s p))
       else -2 * (spinVal (s p) * spinVal (s ⟨p.1 + (N - k), by omega⟩))) := by
    have ha : (p.1 + k < N) ↔ ¬ (N - k ≤ p.1) := by omega
    have hb : (k ≤ p.1) ↔ ¬ (p.1 + (N - k) < N) := by omega
    by_cases h1 : p.1 + k < N <;> by_cases h2 : k ≤ p.1
    · have h3 : ¬ (p.1 + (N - k) < N) := hb.mp h2
      have h4 : ¬ (N - k ≤ p.1) := ha.mp h1
      simp only [h1, h2, h3, h4, ↓reduceDIte] at hd1 hd2 ⊢; linarith
    · have h3 : p.1 + (N - k) < N := by omega
      have h4 : ¬ (N - k ≤ p.1) := ha.mp h1
      simp only [h1, h2, h3, h4, ↓reduceDIte] at hd1 hd2 ⊢; linarith
    · have h3 : ¬ (p.1 + (N - k) < N) := hb.mp h2
      have h4 : N - k ≤ p.1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte] at hd1 hd2 ⊢; linarith
    · have h3 : p.1 + (N - k) < N := by omega
      have h4 : N - k ≤ p.1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte] at hd1 hd2 ⊢; linarith
  have hterm_mod : ∀ a b : Bool, (-2 * (spinVal a * spinVal b) : ℤ) ≡ 2 [ZMOD 4] := by
    intro a b; cases a <;> cases b <;> decide
  have h4 : ((corr s' k + corr s' (N - k)) - (corr s k + corr s (N - k))) ≡ 0 [ZMOD 4] := by
    rw [hsum]
    have hA : (if h1 : p.1 + k < N then -2 * (spinVal (s p) * spinVal (s ⟨p.1 + k, h1⟩))
        else -2 * (spinVal (s ⟨p.1 - (N - k), by omega⟩) * spinVal (s p))) ≡ 2 [ZMOD 4] := by
      split_ifs <;> exact hterm_mod _ _
    have hB : (if h2 : k ≤ p.1 then -2 * (spinVal (s ⟨p.1 - k, by omega⟩) * spinVal (s p))
        else -2 * (spinVal (s p) * spinVal (s ⟨p.1 + (N - k), by omega⟩))) ≡ 2 [ZMOD 4] := by
      split_ifs <;> exact hterm_mod _ _
    exact (hA.add hB).trans (by decide : (2 + 2 : ℤ) ≡ 0 [ZMOD 4])
  rcases Int.modEq_iff_dvd.mp h4 with ⟨q, hq⟩
  exact Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩

theorem prove_claim_10 : claim_10 := by
  intro N s k hN hk1 hkN
  have hmain : ∀ (cnt : ℕ) (s : Fin N → Bool),
      (Finset.univ.filter fun i : Fin N => s i = false).card = cnt →
      corr s k + corr s (N - k) ≡ (N : ℤ) [ZMOD 4] := by
    intro cnt
    induction cnt with
    | zero =>
      intro s hs
      have hall : s = fun _ => true := by
        funext i
        by_contra h
        have hfl : s i = false := Bool.eq_false_iff.mpr h
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N => s j = false) := by simp [hfl]
        have := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [hall, corr_all_true, corr_all_true]
      have : ((N - k : ℕ) : ℤ) + ((N - (N - k) : ℕ) : ℤ) = (N : ℤ) := by omega
      rw [this]
    | succ c ih =>
      intro s hs
      have hpos : 0 < (Finset.univ.filter fun i : Fin N => s i = false).card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hp_fl : s p = false := (Finset.mem_filter.mp hp).2
      let s' := Function.update s p (!s p)
      have hcard : (Finset.univ.filter fun i : Fin N => s' i = false).card = c := by
        have heq : Finset.univ.filter (fun i : Fin N => s' i = false) =
            (Finset.univ.filter (fun i : Fin N => s i = false)).erase p := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s']
          by_cases hip : i = p
          · subst hip; simp [hp_fl]
          · simp [Function.update_of_ne hip, hip]
        rw [heq, Finset.card_erase_of_mem hp, hs]
        omega
      exact (corr_flip_add_compl s p k hk1 hkN).symm.trans (ih s' hcard)
  have hsum := hmain _ s rfl
  have hsub := hsum.sub_right (corr s (N - k))
  simpa [add_sub_cancel_right] using hsub.symm

private lemma abs_symMod4_le_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD 4]) :
    |symMod4 x| ≤ |y| := by
  have hr : x % 4 = y % 4 := Int.ModEq.eq h
  unfold symMod4
  dsimp only
  rw [hr]
  have h1 : 0 ≤ y % 4 ∧ y % 4 < 4 := ⟨Int.emod_nonneg y (by norm_num), Int.emod_lt_of_pos y (by norm_num)⟩
  split_ifs with h3
  · have hy : y % 4 = 3 := h3
    rcases lt_or_ge y 0 with hlt | hge
    · rw [abs_of_neg hlt]; norm_num; omega
    · rw [abs_of_nonneg hge]; norm_num; omega
  · rcases lt_or_ge y 0 with hlt | hge
    · rw [abs_of_neg hlt, abs_of_nonneg h1.1]; omega
    · rw [abs_of_nonneg hge, abs_of_nonneg h1.1]; omega

theorem prove_claim_11 : claim_11 := by
  intro N m k b s hN hm hk1 hkm hag
  constructor
  · intro hkm'
    have heq : corr b (N - k) = corr s (N - k) := by
      have h1 := (prove_claim_7 N m (N - k) b (by omega) hm (by omega) (by omega)).1 (by omega) s hag
      have h2 := (prove_claim_7 N m (N - k) b (by omega) hm (by omega) (by omega)).1 (by omega) b (fun _ _ => rfl)
      omega
    rw [heq]
    exact abs_symMod4_le_of_modEq (prove_claim_10 N s k hN hk1 (by omega))
  · intro _
    exact prove_claim_1 N s k (by omega) (by omega)

theorem prove_claim_12 : claim_12 := by
  intro N m k b s hN hm hk1 hkm hag
  have hs_mem : s ∈ agreesFinset N m b := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hag⟩
  have hprest : |fixedCorr N m b k| - (freeProdCount N m k : ℤ) ≤ |corr s k| := by
    have h1 := (prove_claim_7 N m k b (by omega) hm hk1 (by omega)).2
    have h2 : minAbsCorr N m b k ≤ |corr s k| := Finset.inf'_le (fun t => |corr t k|) hs_mem
    exact le_trans (le_max_right _ _) (le_trans h1 h2)
  have hwig := prove_claim_11 N m k b s hN hm hk1 hkm hag
  exact ⟨fun h1 => max_le (hwig.1 h1) hprest, fun h2 => max_le (hwig.2 h2) hprest⟩

theorem prove_claim_13 : claim_13 := by
  intro N s k hN hk1 hkN
  unfold corr
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun i _ => (⟨⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩,
      ⟨i.1 / k, by
        have hlt := i.2
        have hdm := Nat.div_add_mod i.1 k
        have hmod := Nat.mod_lt i.1 (by omega : 0 < k)
        exact Nat.lt_of_mul_lt_mul_left (a := k) (by
          calc k * (i.1 / k) = i.1 - i.1 % k := by omega
            _ < N - k - i.1 % k := by omega
            _ ≤ N - 1 - i.1 % k - (k - 1) := by omega
            _ ≤ k * ((N - 1 - i.1 % k) / k) := by
              have := Nat.div_add_mod (N - 1 - i.1 % k) k
              have := Nat.mod_lt (N - 1 - i.1 % k) (by omega : 0 < k)
              omega)⟩⟩ : Σ j : Fin k, Fin ((N - 1 - j.1) / k)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h
    have h1 : a.1 % k = b.1 % k := by
      have := congrArg (fun p : Σ j : Fin k, Fin ((N - 1 - j.1) / k) => p.1.1) h
      exact this
    have h2 : a.1 / k = b.1 / k := by
      have := congrArg (fun p : Σ j : Fin k, Fin ((N - 1 - j.1) / k) => p.2.1) h
      exact this
    have ha := Nat.div_add_mod a.1 k
    have hb := Nat.div_add_mod b.1 k
    exact Fin.ext (by rw [← ha, ← hb, h1, h2])
  · rintro ⟨j, q⟩ _
    have hq := q.2
    have hmul : (q.1 + 1) * k ≤ ((N - 1 - j.1) / k) * k := Nat.mul_le_mul_right k hq
    have hdiv := Nat.div_mul_le_self (N - 1 - j.1) k
    have hlt : j.1 + q.1 * k < N - k := by
      have : q.1 * k + k = (q.1 + 1) * k := by ring
      omega
    refine ⟨⟨j.1 + q.1 * k, hlt⟩, Finset.mem_univ _, ?_⟩
    have hj := j.2
    have hmod : (j.1 + q.1 * k) % k = j.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hdv : (j.1 + q.1 * k) / k = q.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hj, zero_add]
    exact Sigma.ext (Fin.ext hmod) ((Fin.heq_ext_iff (congrArg (fun x => (N - 1 - x) / k) hmod)).mpr hdv)
  · intro i _
    dsimp only
    have hdm := Nat.div_add_mod i.1 k
    have h1 : i.1 % k + i.1 / k * k = i.1 := by rw [mul_comm]; omega
    have h2 : i.1 % k + (i.1 / k + 1) * k = i.1 + k := by
      have : (i.1 / k + 1) * k = i.1 / k * k + k := by ring
      omega
    have hf1 : (⟨i.1 % k + i.1 / k * k, by
        have hq := Nat.lt_of_mul_lt_mul_left (a := k) (by
          have hlt := i.2; have hmod := Nat.mod_lt i.1 (by omega : 0 < k)
          calc k * (i.1 / k) = i.1 - i.1 % k := by omega
            _ < N - k - i.1 % k := by omega
            _ ≤ N - 1 - i.1 % k - (k - 1) := by omega
            _ ≤ k * ((N - 1 - i.1 % k) / k) := by
              have := Nat.div_add_mod (N - 1 - i.1 % k) k
              have := Nat.mod_lt (N - 1 - i.1 % k) (by omega : 0 < k)
              omega)
        have hmul : (i.1 / k + 1) * k ≤ ((N - 1 - i.1 % k) / k) * k := Nat.mul_le_mul_right k hq
        have hdiv := Nat.div_mul_le_self (N - 1 - i.1 % k) k
        have : i.1 / k * k + k = (i.1 / k + 1) * k := by ring
        omega⟩ : Fin N) = ⟨i.1, by omega⟩ := Fin.ext h1
    have hf2 : (⟨i.1 % k + (i.1 / k + 1) * k, by
        have hq := Nat.lt_of_mul_lt_mul_left (a := k) (by
          have hlt := i.2; have hmod := Nat.mod_lt i.1 (by omega : 0 < k)
          calc k * (i.1 / k) = i.1 - i.1 % k := by omega
            _ < N - k - i.1 % k := by omega
            _ ≤ N - 1 - i.1 % k - (k - 1) := by omega
            _ ≤ k * ((N - 1 - i.1 % k) / k) := by
              have := Nat.div_add_mod (N - 1 - i.1 % k) k
              have := Nat.mod_lt (N - 1 - i.1 % k) (by omega : 0 < k)
              omega)
        have hmul : (i.1 / k + 1) * k ≤ ((N - 1 - i.1 % k) / k) * k := Nat.mul_le_mul_right k hq
        have hdiv := Nat.div_mul_le_self (N - 1 - i.1 % k) k
        omega⟩ : Fin N) = ⟨i.1 + k, by omega⟩ := Fin.ext h2
    simp only [hf1, hf2]

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have h1 := (h (fun i => decide (i.1 ≠ 3))).1
  have hne : corr (fun i : Fin 12 => decide (i.1 ≠ 3)) 3 ≠
      (let p : Fin 12 → Fin 12 → ℤ := fun a b =>
        spinVal (decide (a.1 ≠ 3)) * spinVal (decide (b.1 ≠ 3))
       p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3 + p 0 3) := by decide
  exact hne h1

-- ============================================================================
-- Part 4: Proofs of Claims 15-18 (Chains, Granularity, and Tight Bound)
-- ============================================================================

private lemma spinVal_mul_eq_beq (a b : Bool) :
    spinVal a * spinVal b = spinVal (a == b) := by
  cases a <;> cases b <;> rfl

private lemma chainSum_eq_sub_two_mul {n : ℕ} (t : Fin (n + 1) → Bool) :
    chainSum t = (n : ℤ) - 2 * ((Finset.univ.filter fun r : Fin n =>
      (t r.castSucc == t r.succ) = false).card : ℤ) := by
  unfold chainSum
  have h1 : ∀ r : Fin n, spinVal (t r.castSucc) * spinVal (t r.succ) =
      1 - (if (t r.castSucc == t r.succ) = false then (2 : ℤ) else 0) := by
    intro r; rw [spinVal_mul_eq_beq]; cases (t r.castSucc == t r.succ) <;> simp [spinVal]
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← Finset.sum_filter]
  ring

private lemma chain_parity_eq {n : ℕ} (t : Fin (n + 1) → Bool) :
    ((Finset.univ.filter fun r : Fin n => (t r.castSucc == t r.succ) = false).card % 2 = 0) ↔
      t 0 = t ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero => simp
  | succ m ih =>
    let t' : Fin (m + 1) → Bool := fun i => t i.succ
    have hcard : (Finset.univ.filter fun r : Fin (m + 1) => (t r.castSucc == t r.succ) = false).card =
        (if (t 0 == t' 0) = false then 1 else 0) +
        (Finset.univ.filter fun r : Fin m => (t' r.castSucc == t' r.succ) = false).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    rw [hcard]
    have hih := ih t'
    have hlast : t' ⟨m, Nat.lt_succ_self m⟩ = t ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    rw [hlast] at hih
    cases h0 : t 0 <;> cases h1 : t' 0 <;> cases h2 : t ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ <;>
      simp [h0, h1, h2] at hih ⊢ <;> omega

private def mkChain (n c : ℕ) (sa : Bool) : Fin (n + 1) → Bool :=
  fun i => if i.1 < c then (if i.1 % 2 = 0 then sa else !sa) else (if c % 2 = 0 then sa else !sa)

private lemma mkChain_zero (n c : ℕ) (sa : Bool) : mkChain n c sa 0 = sa := by
  unfold mkChain
  split_ifs <;> simp_all

private lemma mkChain_last (n c : ℕ) (sa : Bool) (hc : c ≤ n) :
    mkChain n c sa ⟨n, Nat.lt_succ_self n⟩ = if c % 2 = 0 then sa else !sa := by
  unfold mkChain
  dsimp only
  rw [if_neg (by omega)]

private lemma chainSum_mkChain (n c : ℕ) (sa : Bool) (hc : c ≤ n) :
    chainSum (mkChain n c sa) = (n : ℤ) - 2 * (c : ℤ) := by
  rw [chainSum_eq_sub_two_mul]
  have hfilt : (Finset.univ.filter fun r : Fin n =>
        (mkChain n c sa r.castSucc == mkChain n c sa r.succ) = false) =
      Finset.univ.filter fun r : Fin n => r.1 < c := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkChain, Fin.val_castSucc, Fin.val_succ]
    by_cases hr : r.1 < c
    · by_cases hr2 : r.1 + 1 < c
      · simp only [hr, hr2, ↓reduceIte]
        have hpar : r.1 % 2 = 0 ∨ r.1 % 2 = 1 := by omega
        rcases hpar with hp | hp
        · have hp1 : (r.1 + 1) % 2 ≠ 0 := by omega
          cases sa <;> simp [hp, hp1]
        · have hp0 : r.1 % 2 ≠ 0 := by omega
          have hp1 : (r.1 + 1) % 2 = 0 := by omega
          cases sa <;> simp [hp0, hp1]
      · have hrc : c = r.1 + 1 := by omega
        simp only [hr, hr2, ↓reduceIte, hrc]
        have hpar : r.1 % 2 = 0 ∨ r.1 % 2 = 1 := by omega
        rcases hpar with hp | hp
        · have hp1 : (r.1 + 1) % 2 ≠ 0 := by omega
          cases sa <;> simp [hp, hp1]
        · have hp0 : r.1 % 2 ≠ 0 := by omega
          have hp1 : (r.1 + 1) % 2 = 0 := by omega
          cases sa <;> simp [hp0, hp1]
    · have h2 : ¬ (r.1 + 1 < c) := by omega
      simp [hr, h2]
  rw [hfilt]
  have hcard : (Finset.univ.filter fun r : Fin n => r.1 < c).card = c := by
    have h1 := card_fin_filter_Ico n 0 c hc
    simpa using h1
  rw [hcard]

theorem prove_claim_15 : claim_15 := by
  intro n hn
  have hfwd : ∀ t : Fin (n + 1) → Bool,
      -(n : ℤ) ≤ chainSum t ∧ chainSum t ≤ (n : ℤ) ∧ (2 : ℤ) ∣ (chainSum t + (n : ℤ)) := by
    intro t
    rw [chainSum_eq_sub_two_mul]
    set c := (Finset.univ.filter fun r : Fin n => (t r.castSucc == t r.succ) = false).card
    have hc : c ≤ n := by
      calc c ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    refine ⟨by omega, by omega, ⟨(n : ℤ) - (c : ℤ), by ring⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro sa v
    constructor
    · rintro ⟨t, _, rfl⟩; exact hfwd t
    · rintro ⟨hlo, hhi, ⟨d, hd⟩⟩
      let c : ℕ := ((n : ℤ) - d).toNat
      have hc_eq : (c : ℤ) = (n : ℤ) - d := by omega
      have hc_le : c ≤ n := by omega
      refine ⟨mkChain n c sa, mkChain_zero n c sa, ?_⟩
      rw [chainSum_mkChain n c sa hc_le, hc_eq]; omega
  · intro sb v
    constructor
    · rintro ⟨t, _, rfl⟩; exact hfwd t
    · rintro ⟨hlo, hhi, ⟨d, hd⟩⟩
      let c : ℕ := ((n : ℤ) - d).toNat
      have hc_eq : (c : ℤ) = (n : ℤ) - d := by omega
      have hc_le : c ≤ n := by omega
      let sa : Bool := if c % 2 = 0 then sb else !sb
      refine ⟨mkChain n c sa, ?_, ?_⟩
      · rw [mkChain_last n c sa hc_le]
        dsimp [sa]; split_ifs <;> simp
      · rw [chainSum_mkChain n c sa hc_le, hc_eq]; omega
  · intro v
    constructor
    · rintro ⟨t, rfl⟩; exact hfwd t
    · rintro ⟨hlo, hhi, ⟨d, hd⟩⟩
      let c : ℕ := ((n : ℤ) - d).toNat
      have hc_eq : (c : ℤ) = (n : ℤ) - d := by omega
      have hc_le : c ≤ n := by omega
      refine ⟨mkChain n c true, ?_⟩
      rw [chainSum_mkChain n c true hc_le, hc_eq]; omega

theorem prove_claim_16 : claim_16 := by
  intro n sa sb v hn
  dsimp only
  constructor
  · rintro ⟨t, h0, hlast, rfl⟩
    rw [chainSum_eq_sub_two_mul]
    set c := (Finset.univ.filter fun r : Fin n => (t r.castSucc == t r.succ) = false).card
    have hc : c ≤ n := by
      calc c ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    have hpar : c % 2 = 0 ↔ sa = sb := by
      simpa [c, h0, hlast] using chain_parity_eq t
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even n := ⟨m, hm⟩
      by_cases hab : sa = sb
      · have hce : c % 2 = 0 := hpar.mpr hab
        have hc2 : 2 * (c / 2) = c := by omega
        have hiff : (sa = sb) ↔ Even n := ⟨fun _ => hev, fun _ => hab⟩
        rw [if_pos hiff, if_pos hab]
        refine ⟨by omega, by omega, ⟨(m : ℤ) - ((c / 2 : ℕ) : ℤ), by omega⟩⟩
      · have hco : c % 2 = 1 := by
          have : c % 2 ≠ 0 := fun h => hab (hpar.mp h)
          omega
        have hc2 : 2 * (c / 2) + 1 = c := by omega
        have hiff : ¬((sa = sb) ↔ Even n) := fun h => hab (h.mpr hev)
        rw [if_neg hiff, if_neg hab]
        refine ⟨by omega, by omega, ⟨(m : ℤ) - 1 - ((c / 2 : ℕ) : ℤ), by omega⟩⟩
    · have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      by_cases hab : sa = sb
      · have hce : c % 2 = 0 := hpar.mpr hab
        have hc2 : 2 * (c / 2) = c := by omega
        have hiff : ¬((sa = sb) ↔ Even n) := fun h => hnev (h.mp hab)
        rw [if_neg hiff, if_pos hab]
        refine ⟨by omega, by omega, ⟨(m : ℤ) - ((c / 2 : ℕ) : ℤ), by omega⟩⟩
      · have hco : c % 2 = 1 := by
          have : c % 2 ≠ 0 := fun h => hab (hpar.mp h)
          omega
        have hc2 : 2 * (c / 2) + 1 = c := by omega
        have hiff : (sa = sb) ↔ Even n := ⟨fun h => absurd h hab, fun h => absurd h hnev⟩
        rw [if_pos hiff, if_neg hab]
        refine ⟨by omega, by omega, ⟨(m : ℤ) - ((c / 2 : ℕ) : ℤ), by omega⟩⟩
  · rintro ⟨hlo, hhi, ⟨d, hd⟩⟩
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even n := ⟨m, hm⟩
      by_cases hab : sa = sb
      · have hiff : (sa = sb) ↔ Even n := ⟨fun _ => hev, fun _ => hab⟩
        rw [if_pos hiff] at hlo hd
        rw [if_pos hab] at hhi
        let c : ℕ := ((n : ℤ) - 2 * d).toNat
        have hc_eq : (c : ℤ) = (n : ℤ) - 2 * d := by omega
        have hc_le : c ≤ n := by omega
        have hce : c % 2 = 0 := by omega
        refine ⟨mkChain n c sa, mkChain_zero n c sa, ?_, ?_⟩
        · rw [mkChain_last n c sa hc_le, if_pos hce, hab]
        · rw [chainSum_mkChain n c sa hc_le, hc_eq]; omega
      · have hiff : ¬((sa = sb) ↔ Even n) := fun h => hab (h.mpr hev)
        rw [if_neg hiff] at hlo hd
        rw [if_neg hab] at hhi
        let c : ℕ := ((n : ℤ) - 1 - 2 * d).toNat
        have hc_eq : (c : ℤ) = (n : ℤ) - 1 - 2 * d := by omega
        have hc_le : c ≤ n := by omega
        have hco : c % 2 ≠ 0 := by omega
        refine ⟨mkChain n c sa, mkChain_zero n c sa, ?_, ?_⟩
        · rw [mkChain_last n c sa hc_le, if_neg hco]
          cases sa <;> cases sb <;> simp_all
        · rw [chainSum_mkChain n c sa hc_le, hc_eq]; omega
    · have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      by_cases hab : sa = sb
      · have hiff : ¬((sa = sb) ↔ Even n) := fun h => hnev (h.mp hab)
        rw [if_neg hiff] at hlo hd
        rw [if_pos hab] at hhi
        let c : ℕ := ((n : ℤ) - 1 - 2 * d).toNat
        have hc_eq : (c : ℤ) = (n : ℤ) - 1 - 2 * d := by omega
        have hc_le : c ≤ n := by omega
        have hce : c % 2 = 0 := by omega
        refine ⟨mkChain n c sa, mkChain_zero n c sa, ?_, ?_⟩
        · rw [mkChain_last n c sa hc_le, if_pos hce, hab]
        · rw [chainSum_mkChain n c sa hc_le, hc_eq]; omega
      · have hiff : (sa = sb) ↔ Even n := ⟨fun h => absurd h hab, fun h => absurd h hnev⟩
        rw [if_pos hiff] at hlo hd
        rw [if_neg hab] at hhi
        let c : ℕ := ((n : ℤ) - 2 * d).toNat
        have hc_eq : (c : ℤ) = (n : ℤ) - 2 * d := by omega
        have hc_le : c ≤ n := by omega
        have hco : c % 2 ≠ 0 := by omega
        refine ⟨mkChain n c sa, mkChain_zero n c sa, ?_, ?_⟩
        · rw [mkChain_last n c sa hc_le, if_neg hco]
          cases sa <;> cases sb <;> simp_all
        · rw [chainSum_mkChain n c sa hc_le, hc_eq]; omega

private lemma chain_idx_lt {N k j q : ℕ} (hk : 1 ≤ k) (hj : j < k) (hkN : k < N)
    (hq : q ≤ chainLen N k j) : j + q * k < N := by
  unfold chainLen at hq
  have hmul : q * k ≤ ((N - 1 - j) / k) * k := Nat.mul_le_mul_right k hq
  have hdiv := Nat.div_mul_le_self (N - 1 - j) k
  omega

private def chainFreeCorr (N m : ℕ) (s : Fin N → Bool) (k : ℕ) (hk : 1 ≤ k) (hkN : k < N)
    (j : Fin k) : ℤ :=
  ∑ q : Fin (chainLen N k j.1),
    if !(isFixed N m ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩ &&
         isFixed N m ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩)
    then
      spinVal (s ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩) *
      spinVal (s ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩)
    else 0

private lemma freeCorr_eq_sum_chainFreeCorr (N m k : ℕ) (s : Fin N → Bool)
    (hk : 1 ≤ k) (hkN : k < N) :
    freeCorr N m s k = ∑ j : Fin k, chainFreeCorr N m s k hk hkN j := by
  unfold freeCorr chainFreeCorr
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun i _ => (⟨⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩,
      ⟨i.1 / k, by
        unfold chainLen
        have hlt := i.2
        have hdm := Nat.div_add_mod i.1 k
        have hmod := Nat.mod_lt i.1 (by omega : 0 < k)
        exact Nat.lt_of_mul_lt_mul_left (a := k) (by
          calc k * (i.1 / k) = i.1 - i.1 % k := by omega
            _ < N - k - i.1 % k := by omega
            _ ≤ N - 1 - i.1 % k - (k - 1) := by omega
            _ ≤ k * ((N - 1 - i.1 % k) / k) := by
              have := Nat.div_add_mod (N - 1 - i.1 % k) k
              have := Nat.mod_lt (N - 1 - i.1 % k) (by omega : 0 < k)
              omega)⟩⟩ : Σ j : Fin k, Fin (chainLen N k j.1)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h
    have h1 : a.1 % k = b.1 % k :=
      congrArg (fun p : Σ j : Fin k, Fin (chainLen N k j.1) => p.1.1) h
    have h2 : a.1 / k = b.1 / k :=
      congrArg (fun p : Σ j : Fin k, Fin (chainLen N k j.1) => p.2.1) h
    have ha := Nat.div_add_mod a.1 k
    have hb := Nat.div_add_mod b.1 k
    exact Fin.ext (by rw [← ha, ← hb, h1, h2])
  · rintro ⟨j, q⟩ _
    have hq := q.2; unfold chainLen at hq
    have hmul : (q.1 + 1) * k ≤ ((N - 1 - j.1) / k) * k := Nat.mul_le_mul_right k hq
    have hdiv := Nat.div_mul_le_self (N - 1 - j.1) k
    have hlt : j.1 + q.1 * k < N - k := by
      have : q.1 * k + k = (q.1 + 1) * k := by ring
      omega
    refine ⟨⟨j.1 + q.1 * k, hlt⟩, Finset.mem_univ _, ?_⟩
    have hj := j.2
    have hmod : (j.1 + q.1 * k) % k = j.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hdv : (j.1 + q.1 * k) / k = q.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hj, zero_add]
    exact Sigma.ext (Fin.ext hmod) ((Fin.heq_ext_iff (congrArg (fun x => chainLen N k x) hmod)).mpr hdv)
  · intro i _
    dsimp only
    have hdm := Nat.div_add_mod i.1 k
    have h1 : i.1 % k + i.1 / k * k = i.1 := by rw [mul_comm]; omega
    have h2 : i.1 % k + (i.1 / k + 1) * k = i.1 + k := by
      have : (i.1 / k + 1) * k = i.1 / k * k + k := by ring
      omega
    have hf1 : (⟨i.1 % k + i.1 / k * k, chain_idx_lt hk (Nat.mod_lt i.1 (by omega : 0 < k)) hkN
        (Nat.le_of_lt (by
          unfold chainLen
          have hlt := i.2
          have hmod := Nat.mod_lt i.1 (by omega : 0 < k)
          exact Nat.lt_of_mul_lt_mul_left (a := k) (by
            calc k * (i.1 / k) = i.1 - i.1 % k := by omega
              _ < N - k - i.1 % k := by omega
              _ ≤ N - 1 - i.1 % k - (k - 1) := by omega
              _ ≤ k * ((N - 1 - i.1 % k) / k) := by
                have := Nat.div_add_mod (N - 1 - i.1 % k) k
                have := Nat.mod_lt (N - 1 - i.1 % k) (by omega : 0 < k)
                omega)))⟩ : Fin N) = ⟨i.1, by omega⟩ := Fin.ext h1
    have hf2 : (⟨i.1 % k + (i.1 / k + 1) * k, chain_idx_lt hk (Nat.mod_lt i.1 (by omega : 0 < k)) hkN
        (by
          unfold chainLen
          have hlt := i.2
          have hmod := Nat.mod_lt i.1 (by omega : 0 < k)
          exact Nat.lt_of_mul_lt_mul_left (a := k) (by
            calc k * (i.1 / k) = i.1 - i.1 % k := by omega
              _ < N - k - i.1 % k := by omega
              _ ≤ N - 1 - i.1 % k - (k - 1) := by omega
              _ ≤ k * ((N - 1 - i.1 % k) / k) := by
                have := Nat.div_add_mod (N - 1 - i.1 % k) k
                have := Nat.mod_lt (N - 1 - i.1 % k) (by omega : 0 < k)
                omega))⟩ : Fin N) = ⟨i.1 + k, by omega⟩ := Fin.ext h2
    simp only [hf1, hf2]

private def chainStep (N m k j : ℕ) : ℤ :=
  let L := chainLen N k j
  let Q := chainFreeIndices N m k j
  if hL : L = 0 then 4
  else if hQ : Q.Nonempty then
    if 0 < Q.min' hQ ∧ Q.max' hQ < L then 4 else 2
  else 4

private lemma mem_chainFreeIndices_iff (N m k j q : ℕ) :
    q ∈ chainFreeIndices N m k j ↔ q ≤ chainLen N k j ∧ m ≤ j + q * k ∧ j + q * k < N - m := by
  simp only [chainFreeIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma chainFreeIndices_convex {N m k j q1 q2 q : ℕ}
    (h1 : q1 ∈ chainFreeIndices N m k j) (h2 : q2 ∈ chainFreeIndices N m k j)
    (hle1 : q1 ≤ q) (hle2 : q ≤ q2) :
    q ∈ chainFreeIndices N m k j := by
  rw [mem_chainFreeIndices_iff] at h1 h2 ⊢
  have hm1 : q1 * k ≤ q * k := Nat.mul_le_mul_right k hle1
  have hm2 : q * k ≤ q2 * k := Nat.mul_le_mul_right k hle2
  omega

private lemma chainFreeCorr_eq_chainSum {N m k : ℕ} (s : Fin N → Bool)
    (hk : 1 ≤ k) (hkN : k < N) (j : Fin k)
    (hL : chainLen N k j.1 ≠ 0) (hQ : (chainFreeIndices N m k j.1).Nonempty) :
    let L := chainLen N k j.1
    let Q := chainFreeIndices N m k j.1
    let qmin := Q.min' hQ
    let qmax := Q.max' hQ
    let a := if qmin = 0 then 0 else qmin - 1
    let c := if qmax = L then L else qmax + 1
    chainFreeCorr N m s k hk hkN j =
      chainSum (n := c - a) (fun r => s ⟨j.1 + (a + r.1) * k, by
        have hqmax : qmax ≤ L := (mem_chainFreeIndices_iff N m k j.1 qmax).mp (Finset.max'_mem Q hQ) |>.1
        have hqmin : qmin ≤ qmax := Finset.min'_le Q qmax (Finset.max'_mem Q hQ)
        have ha : a ≤ c := by dsimp only [a, c]; split_ifs <;> omega
        have hc : c ≤ L := by dsimp only [c]; split_ifs <;> omega
        exact chain_idx_lt hk j.2 hkN (by omega)⟩) := by
  dsimp only
  set L := chainLen N k j.1
  set Q := chainFreeIndices N m k j.1
  set qmin := Q.min' hQ
  set qmax := Q.max' hQ
  set a := if qmin = 0 then 0 else qmin - 1
  set c := if qmax = L then L else qmax + 1
  have hqmin_mem : qmin ∈ Q := Finset.min'_mem Q hQ
  have hqmax_mem : qmax ∈ Q := Finset.max'_mem Q hQ
  have hqmin_le_qmax : qmin ≤ qmax := Finset.min'_le Q qmax hqmax_mem
  have hqmax_le_L : qmax ≤ L := ((mem_chainFreeIndices_iff N m k j.1 qmax).mp hqmax_mem).1
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have ha_lt_c : a < c := by dsimp only [a, c]; split_ifs <;> omega
  have hc_le_L : c ≤ L := by dsimp only [c]; split_ifs <;> omega
  have hcond : ∀ q : Fin L,
      (!(isFixed N m ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩ &&
         isFixed N m ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩) = true) ↔
      (a ≤ q.1 ∧ q.1 < c) := by
    intro q
    have hq_free : (isFixed N m ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩ = false) ↔
        q.1 ∈ Q := by
      rw [mem_chainFreeIndices_iff]
      simp only [isFixed, decide_eq_false_iff_not]
      have hqL : q.1 ≤ L := Nat.le_of_lt q.2
      omega
    have hq1_free : (isFixed N m ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩ = false) ↔
        q.1 + 1 ∈ Q := by
      rw [mem_chainFreeIndices_iff]
      simp only [isFixed, decide_eq_false_iff_not]
      have hqL : q.1 + 1 ≤ L := q.2
      omega
    have hmem_iff : ∀ x, x ∈ Q ↔ qmin ≤ x ∧ x ≤ qmax := by
      intro x
      constructor
      · intro hx; exact ⟨Finset.min'_le Q x hx, Finset.le_max' Q x hx⟩
      · rintro ⟨h1, h2⟩; exact chainFreeIndices_convex hqmin_mem hqmax_mem h1 h2
    have hqL : q.1 < L := q.2
    cases h1 : isFixed N m ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩ <;>
    cases h2 : isFixed N m ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩
    · have hq1 := (hmem_iff q.1).mp (hq_free.mp h1)
      simp; dsimp only [a, c]; split_ifs <;> omega
    · have hq1 := (hmem_iff q.1).mp (hq_free.mp h1)
      simp; dsimp only [a, c]; split_ifs <;> omega
    · have hq2 := (hmem_iff (q.1 + 1)).mp (hq1_free.mp h2)
      simp; dsimp only [a, c]; split_ifs <;> omega
    · have hnq1 : ¬(qmin ≤ q.1 ∧ q.1 ≤ qmax) := fun hm => by
        have := hq_free.mpr ((hmem_iff q.1).mpr hm); rw [h1] at this; exact Bool.noConfusion this
      have hnq2 : ¬(qmin ≤ q.1 + 1 ∧ q.1 + 1 ≤ qmax) := fun hm => by
        have := hq1_free.mpr ((hmem_iff (q.1 + 1)).mpr hm); rw [h2] at this; exact Bool.noConfusion this
      simp; dsimp only [a, c]; split_ifs <;> omega
  unfold chainFreeCorr chainSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun q hq => ⟨q.1 - a, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have := (hcond q).mp hq
      change q.1 - a < c - a
      omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    have h1 := (hcond q1).mp hq1
    have h2 := (hcond q2).mp hq2
    have hv := congrArg Fin.val heq; dsimp only at hv
    exact Fin.ext (by omega)
  · intro r _
    have hr2 : r.1 < c - a := r.2
    have hr : a + r.1 < L := by omega
    refine ⟨⟨a + r.1, hr⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcond ⟨a + r.1, hr⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have h1 := (hcond q).mp hq
    have hqa : a + (q.1 - a) = q.1 := by omega
    have hqa1 : a + (q.1 - a + 1) = q.1 + 1 := by omega
    congr 1
    · congr 2; exact Fin.ext (by change j.1 + q.1 * k = j.1 + (a + (q.1 - a)) * k; rw [hqa])
    · congr 2; exact Fin.ext (by change j.1 + (q.1 + 1) * k = j.1 + (a + (q.1 - a + 1)) * k; rw [hqa1])

private lemma chainFreeCorr_zero_of_empty {N m k : ℕ} (s : Fin N → Bool)
    (hk : 1 ≤ k) (hkN : k < N) (j : Fin k)
    (hQ : ¬ (chainFreeIndices N m k j.1).Nonempty) :
    chainFreeCorr N m s k hk hkN j = 0 := by
  unfold chainFreeCorr
  apply Finset.sum_eq_zero
  intro q _
  have h1 : isFixed N m ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩ = true := by
    by_contra h
    have hf : isFixed N m ⟨j.1 + q.1 * k, chain_idx_lt hk j.2 hkN (Nat.le_of_lt q.2)⟩ = false :=
      Bool.eq_false_iff.mpr h
    simp only [isFixed, decide_eq_false_iff_not] at hf
    exact hQ ⟨q.1, (mem_chainFreeIndices_iff N m k j.1 q.1).mpr ⟨Nat.le_of_lt q.2, by omega, by omega⟩⟩
  have h2 : isFixed N m ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩ = true := by
    by_contra h
    have hf : isFixed N m ⟨j.1 + (q.1 + 1) * k, chain_idx_lt hk j.2 hkN q.2⟩ = false :=
      Bool.eq_false_iff.mpr h
    simp only [isFixed, decide_eq_false_iff_not] at hf
    exact hQ ⟨q.1 + 1, (mem_chainFreeIndices_iff N m k j.1 (q.1 + 1)).mpr ⟨q.2, by omega, by omega⟩⟩
  simp [h1, h2]

private lemma chainUExtremes_both {N m k j a c : ℕ} (b : Fin N → Bool)
    (hL : chainLen N k j ≠ 0) (hQ : (chainFreeIndices N m k j).Nonempty)
    (ha : a = if (chainFreeIndices N m k j).min' hQ = 0 then 0 else (chainFreeIndices N m k j).min' hQ - 1)
    (hc : c = if (chainFreeIndices N m k j).max' hQ = chainLen N k j then chainLen N k j else (chainFreeIndices N m k j).max' hQ + 1)
    (hboth : 0 < (chainFreeIndices N m k j).min' hQ ∧ (chainFreeIndices N m k j).max' hQ < chainLen N k j)
    (hbd : j + a * k < N ∧ j + c * k < N) :
    chainUExtremes N m b k j =
      (if (b ⟨j + a * k, hbd.1⟩ = b ⟨j + c * k, hbd.2⟩) ↔ Even (c - a) then -((c : ℤ) - (a : ℤ)) else -(((c : ℤ) - (a : ℤ)) - 2),
       if b ⟨j + a * k, hbd.1⟩ = b ⟨j + c * k, hbd.2⟩ then (c : ℤ) - (a : ℤ) else ((c : ℤ) - (a : ℤ)) - 2) := by
  subst ha; subst hc
  unfold chainUExtremes
  rw [dif_neg hL, dif_pos hQ, dif_pos hboth, dif_pos hbd]

private lemma chainUExtremes_free {N m k j a c : ℕ} (b : Fin N → Bool)
    (hL : chainLen N k j ≠ 0) (hQ : (chainFreeIndices N m k j).Nonempty)
    (ha : a = if (chainFreeIndices N m k j).min' hQ = 0 then 0 else (chainFreeIndices N m k j).min' hQ - 1)
    (hc : c = if (chainFreeIndices N m k j).max' hQ = chainLen N k j then chainLen N k j else (chainFreeIndices N m k j).max' hQ + 1)
    (hboth : ¬(0 < (chainFreeIndices N m k j).min' hQ ∧ (chainFreeIndices N m k j).max' hQ < chainLen N k j)) :
    chainUExtremes N m b k j = (-((c : ℤ) - (a : ℤ)), (c : ℤ) - (a : ℤ)) := by
  subst ha; subst hc
  unfold chainUExtremes
  rw [dif_neg hL, dif_pos hQ, dif_neg hboth]

private lemma chainStep_both {N m k j : ℕ}
    (hL : chainLen N k j ≠ 0) (hQ : (chainFreeIndices N m k j).Nonempty)
    (hboth : 0 < (chainFreeIndices N m k j).min' hQ ∧ (chainFreeIndices N m k j).max' hQ < chainLen N k j) :
    chainStep N m k j = 4 := by
  unfold chainStep
  rw [dif_neg hL, dif_pos hQ, if_pos hboth]

private lemma chainStep_free {N m k j : ℕ}
    (hL : chainLen N k j ≠ 0) (hQ : (chainFreeIndices N m k j).Nonempty)
    (hboth : ¬(0 < (chainFreeIndices N m k j).min' hQ ∧ (chainFreeIndices N m k j).max' hQ < chainLen N k j)) :
    chainStep N m k j = 2 := by
  unfold chainStep
  rw [dif_neg hL, dif_pos hQ, if_neg hboth]

private lemma chainFreeCorr_bounds {N m k : ℕ} {b s : Fin N → Bool}
    (hk : 1 ≤ k) (hkN : k < N) (hag : agreesOnBoundary N m b s) (j : Fin k) :
    (chainUExtremes N m b k j.1).1 ≤ chainFreeCorr N m s k hk hkN j ∧
    chainFreeCorr N m s k hk hkN j ≤ (chainUExtremes N m b k j.1).2 ∧
    chainStep N m k j.1 ∣ (chainFreeCorr N m s k hk hkN j - (chainUExtremes N m b k j.1).1) := by
  set L := chainLen N k j.1
  set Q := chainFreeIndices N m k j.1
  by_cases hL : L = 0
  · have h1 : chainUExtremes N m b k j.1 = (0, 0) := by unfold chainUExtremes; rw [dif_pos hL]
    have h2 : chainStep N m k j.1 = 4 := by unfold chainStep; rw [dif_pos hL]
    have hz : chainFreeCorr N m s k hk hkN j = 0 := by
      unfold chainFreeCorr; simp [L] at hL; simp [hL]
    rw [h1, h2, hz]; simp
  · by_cases hQ : Q.Nonempty
    · set qmin := Q.min' hQ
      set qmax := Q.max' hQ
      set a := if qmin = 0 then 0 else qmin - 1
      set c := if qmax = L then L else qmax + 1
      have hqmin_mem : qmin ∈ Q := Finset.min'_mem Q hQ
      have hqmax_mem : qmax ∈ Q := Finset.max'_mem Q hQ
      have hqmin_le_qmax : qmin ≤ qmax := Finset.min'_le Q qmax hqmax_mem
      have hqmax_le_L : qmax ≤ L := ((mem_chainFreeIndices_iff N m k j.1 qmax).mp hqmax_mem).1
      have hLpos : 1 ≤ L := by omega
      have ha_lt_c : a < c := by dsimp only [a, c]; split_ifs <;> omega
      have hc_le_L : c ≤ L := by dsimp only [c]; split_ifs <;> omega
      have hcs := chainFreeCorr_eq_chainSum (m := m) s hk hkN j hL hQ
      dsimp only at hcs
      rw [hcs]
      by_cases hboth : 0 < qmin ∧ qmax < L
      · have hbd : j.1 + a * k < N ∧ j.1 + c * k < N :=
          ⟨chain_idx_lt hk j.2 hkN (by omega), chain_idx_lt hk j.2 hkN hc_le_L⟩
        rw [chainUExtremes_both (a := a) (c := c) b hL hQ rfl rfl hboth hbd, chainStep_both hL hQ hboth]
        dsimp only
        have hn2 : 2 ≤ c - a := by dsimp only [a, c]; split_ifs <;> omega
        have hfix_a : isFixed N m ⟨j.1 + a * k, hbd.1⟩ = true := by
          by_contra h
          have hf := Bool.eq_false_iff.mpr h
          simp only [isFixed, decide_eq_false_iff_not] at hf
          have hmem : a ∈ Q := (mem_chainFreeIndices_iff N m k j.1 a).mpr ⟨by omega, by omega, by omega⟩
          have := Finset.min'_le Q a hmem
          dsimp only [a] at this; split_ifs at this <;> omega
        have hfix_c : isFixed N m ⟨j.1 + c * k, hbd.2⟩ = true := by
          by_contra h
          have hf := Bool.eq_false_iff.mpr h
          simp only [isFixed, decide_eq_false_iff_not] at hf
          have hmem : c ∈ Q := (mem_chainFreeIndices_iff N m k j.1 c).mpr ⟨hc_le_L, by omega, by omega⟩
          have := Finset.le_max' Q c hmem
          dsimp only [c] at this; split_ifs at this <;> omega
        let tsub : Fin (c - a + 1) → Bool :=
          fun r => s ⟨j.1 + (a + r.1) * k, chain_idx_lt hk j.2 hkN (by have := r.2; omega)⟩
        have h0 : tsub 0 = b ⟨j.1 + a * k, hbd.1⟩ := by
          dsimp only [tsub]
          have := hag ⟨j.1 + a * k, hbd.1⟩ hfix_a
          convert this using 2
          exact Fin.ext (by simp)
        have hlast : tsub ⟨c - a, Nat.lt_succ_self _⟩ = b ⟨j.1 + c * k, hbd.2⟩ := by
          dsimp only [tsub]
          have hca : a + (c - a) = c := by omega
          have := hag ⟨j.1 + c * k, hbd.2⟩ hfix_c
          convert this using 2
          exact Fin.ext (by dsimp; rw [hca])
        have h16 := (prove_claim_16 (c - a) (b ⟨j.1 + a * k, hbd.1⟩) (b ⟨j.1 + c * k, hbd.2⟩) (chainSum tsub) hn2).mp
          ⟨tsub, h0, hlast, rfl⟩
        have hcast : ((c - a : ℕ) : ℤ) = (c : ℤ) - (a : ℤ) := by omega
        simpa [hcast, tsub] using h16
      · rw [chainUExtremes_free (a := a) (c := c) b hL hQ rfl rfl hboth, chainStep_free hL hQ hboth]
        simp only []
        have hn1 : 1 ≤ c - a := by omega
        let tsub : Fin (c - a + 1) → Bool :=
          fun r => s ⟨j.1 + (a + r.1) * k, chain_idx_lt hk j.2 hkN (by have := r.2; omega)⟩
        have h15 := (prove_claim_15 (c - a) hn1).2.2 (chainSum tsub) |>.mp ⟨tsub, rfl⟩
        have hcast : ((c - a : ℕ) : ℤ) = (c : ℤ) - (a : ℤ) := by omega
        rw [hcast] at h15
        refine ⟨h15.1, h15.2.1, ?_⟩
        rw [sub_neg_eq_add]
        exact h15.2.2
    · have h1 : chainUExtremes N m b k j.1 = (0, 0) := by unfold chainUExtremes; rw [dif_neg hL, dif_neg hQ]
      have h2 : chainStep N m k j.1 = 4 := by unfold chainStep; rw [dif_neg hL, dif_neg hQ]
      rw [h1, h2, chainFreeCorr_zero_of_empty s hk hkN j hQ]
      simp

private lemma chainUExtremes_step_dvd {N m k : ℕ} (b : Fin N → Bool)
    (hk : 1 ≤ k) (hkN : k < N) (j : Fin k) :
    (chainUExtremes N m b k j.1).1 ≤ (chainUExtremes N m b k j.1).2 ∧
    chainStep N m k j.1 ∣ ((chainUExtremes N m b k j.1).2 - (chainUExtremes N m b k j.1).1) := by
  set L := chainLen N k j.1
  set Q := chainFreeIndices N m k j.1
  by_cases hL : L = 0
  · have h1 : chainUExtremes N m b k j.1 = (0, 0) := by unfold chainUExtremes; rw [dif_pos hL]
    have h2 : chainStep N m k j.1 = 4 := by unfold chainStep; rw [dif_pos hL]
    rw [h1, h2]; simp
  · by_cases hQ : Q.Nonempty
    · set qmin := Q.min' hQ
      set qmax := Q.max' hQ
      set a := if qmin = 0 then 0 else qmin - 1
      set c := if qmax = L then L else qmax + 1
      have hqmin_le_qmax : qmin ≤ qmax := Finset.min'_le Q qmax (Finset.max'_mem Q hQ)
      have hqmax_le_L : qmax ≤ L := ((mem_chainFreeIndices_iff N m k j.1 qmax).mp (Finset.max'_mem Q hQ)).1
      have hLpos : 1 ≤ L := by omega
      have ha_lt_c : a < c := by dsimp only [a, c]; split_ifs <;> omega
      have hc_le_L : c ≤ L := by dsimp only [c]; split_ifs <;> omega
      by_cases hboth : 0 < qmin ∧ qmax < L
      · have hbd : j.1 + a * k < N ∧ j.1 + c * k < N :=
          ⟨chain_idx_lt hk j.2 hkN (by omega), chain_idx_lt hk j.2 hkN hc_le_L⟩
        rw [chainUExtremes_both (a := a) (c := c) b hL hQ rfl rfl hboth hbd, chainStep_both hL hQ hboth]
        dsimp only
        have hn2 : 2 ≤ c - a := by dsimp only [a, c]; split_ifs <;> omega
        rcases Nat.even_or_odd (c - a) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hev : Even (c - a) := ⟨t, ht⟩
          by_cases heq : b ⟨j.1 + a * k, hbd.1⟩ = b ⟨j.1 + c * k, hbd.2⟩
          · have hiff : (b ⟨j.1 + a * k, hbd.1⟩ = b ⟨j.1 + c * k, hbd.2⟩) ↔ Even (c - a) :=
              ⟨fun _ => hev, fun _ => heq⟩
            rw [if_pos hiff, if_pos heq]
            exact ⟨by omega, ⟨(t : ℤ), by omega⟩⟩
          · have hiff : ¬((b ⟨j.1 + a * k, hbd.1⟩ = b ⟨j.1 + c * k, hbd.2⟩) ↔ Even (c - a)) :=
              fun h => heq (h.mpr hev)
            rw [if_neg hiff, if_neg heq]
            exact ⟨by omega, ⟨(t : ℤ) - 1, by omega⟩⟩
        · have hnev : ¬ Even (c - a) := Nat.not_even_iff_odd.mpr ⟨t, ht⟩
          by_cases heq : b ⟨j.1 + a * k, hbd.1⟩ = b ⟨j.1 + c * k, hbd.2⟩
          · have hiff : ¬((b ⟨j.1 + a * k, hbd.1⟩ = b ⟨j.1 + c * k, hbd.2⟩) ↔ Even (c - a)) :=
              fun h => hnev (h.mp heq)
            rw [if_neg hiff, if_pos heq]
            exact ⟨by omega, ⟨(t : ℤ), by omega⟩⟩
          · have hiff : (b ⟨j.1 + a * k, hbd.1⟩ = b ⟨j.1 + c * k, hbd.2⟩) ↔ Even (c - a) :=
              ⟨fun h => absurd h heq, fun h => absurd h hnev⟩
            rw [if_pos hiff, if_neg heq]
            exact ⟨by omega, ⟨(t : ℤ), by omega⟩⟩
      · rw [chainUExtremes_free (a := a) (c := c) b hL hQ rfl rfl hboth, chainStep_free hL hQ hboth]
        dsimp only
        exact ⟨by omega, ⟨(c : ℤ) - (a : ℤ), by ring⟩⟩
    · have h1 : chainUExtremes N m b k j.1 = (0, 0) := by unfold chainUExtremes; rw [dif_neg hL, dif_neg hQ]
      have h2 : chainStep N m k j.1 = 4 := by unfold chainStep; rw [dif_neg hL, dif_neg hQ]
      rw [h1, h2]; simp

private lemma minkowski_uniform {α : Type*} [DecidableEq α] (S : Finset α) (d : ℤ) (hd : 0 < d)
    (lo hi : α → ℤ) (hstep : ∀ j ∈ S, lo j ≤ hi j ∧ d ∣ (hi j - lo j)) (v : ℤ) :
    (∃ u : α → ℤ, (∀ j ∈ S, lo j ≤ u j ∧ u j ≤ hi j ∧ d ∣ (u j - lo j)) ∧ ∑ j ∈ S, u j = v) ↔
    (∑ j ∈ S, lo j ≤ v ∧ v ≤ ∑ j ∈ S, hi j ∧ d ∣ (v - ∑ j ∈ S, lo j)) := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty, true_and]
    constructor
    · rintro ⟨_, rfl⟩; simp
    · rintro ⟨h1, h2, _⟩; exact ⟨fun _ => 0, by omega⟩
  | @insert a s ha ih =>
    have hstep_a := hstep a (Finset.mem_insert_self a s)
    have hstep_s : ∀ j ∈ s, lo j ≤ hi j ∧ d ∣ (hi j - lo j) :=
      fun j hj => hstep j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    constructor
    · rintro ⟨u, hu, hsum⟩
      rw [Finset.sum_insert ha] at hsum
      have hua := hu a (Finset.mem_insert_self a s)
      have hus := (ih hstep_s (∑ j ∈ s, u j)).mp ⟨u, fun j hj => hu j (Finset.mem_insert_of_mem hj), rfl⟩
      refine ⟨by linarith, by linarith, ?_⟩
      have hsub : v - (lo a + ∑ j ∈ s, lo j) = (u a - lo a) + ((∑ j ∈ s, u j) - ∑ j ∈ s, lo j) := by linarith
      rw [hsub]
      exact dvd_add hua.2.2 hus.2.2
    · rintro ⟨hlo, hhi, hdvd⟩
      by_cases hcase : v - ∑ j ∈ s, lo j ≤ hi a
      · let ua : ℤ := v - ∑ j ∈ s, lo j
        have hua_lo : lo a ≤ ua := by dsimp only [ua]; linarith
        have hua_hi : ua ≤ hi a := hcase
        have hua_dvd : d ∣ (ua - lo a) := by
          have : ua - lo a = v - (lo a + ∑ j ∈ s, lo j) := by dsimp only [ua]; ring
          rw [this]; exact hdvd
        have hws := (ih hstep_s (∑ j ∈ s, lo j)).mpr
          ⟨le_refl _, Finset.sum_le_sum fun j hj => (hstep_s j hj).1, by simp⟩
        rcases hws with ⟨u, hu, hsum⟩
        refine ⟨Function.update u a ua, ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hjs
          · simp [hua_lo, hua_hi, hua_dvd]
          · have hne : j ≠ a := fun h => ha (h ▸ hjs)
            simp [Function.update_of_ne hne, hu j hjs]
        · rw [Finset.sum_insert ha, Function.update_self]
          have hcong : ∑ j ∈ s, Function.update u a ua j = ∑ j ∈ s, u j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (fun h => by subst h; exact ha hj) _ _
          rw [hcong, hsum]; dsimp only [ua]; ring
      · let ua : ℤ := hi a
        let w : ℤ := v - hi a
        have hw_lo : ∑ j ∈ s, lo j ≤ w := by dsimp only [w]; linarith
        have hw_hi : w ≤ ∑ j ∈ s, hi j := by dsimp only [w]; linarith
        have hw_dvd : d ∣ (w - ∑ j ∈ s, lo j) := by
          have : w - ∑ j ∈ s, lo j = (v - (lo a + ∑ j ∈ s, lo j)) - (hi a - lo a) := by dsimp only [w]; ring
          rw [this]
          exact dvd_sub hdvd hstep_a.2
        rcases (ih hstep_s w).mpr ⟨hw_lo, hw_hi, hw_dvd⟩ with ⟨u, hu, hsum⟩
        refine ⟨Function.update u a ua, ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hjs
          · simp [ua, hstep_a.1, hstep_a.2]
          · have hne : j ≠ a := fun h => by subst h; exact ha hjs
            simp [Function.update_of_ne hne, hu j hjs]
        · rw [Finset.sum_insert ha, Function.update_self]
          have hcong : ∑ j ∈ s, Function.update u a ua j = ∑ j ∈ s, u j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (fun h => by subst h; exact ha hj) _ _
          rw [hcong, hsum]; dsimp only [ua, w]; ring

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  let b : Fin 5 → Bool := fun i => decide (i.1 = 0 ∨ i.1 = 3)
  have h1 := h 5 2 1 b (by omega) (by omega) (by omega) (by omega)
  have hne : minAbsCorr 5 2 b 1 ≠
      (let ck := fixedCorr 5 2 b 1
       let Umin := ukMin 5 2 b 1
       let Umax := ukMax 5 2 b 1
       let g := granularity 2 1
       if -ck ≤ Umin then ck + Umin
       else if Umax ≤ -ck then ck + Umax
       else |symModG (-ck - Umin) g|) := by decide
  exact hne h1

-- ============================================================================
-- Part 5: Proofs of Claims 19-27 (Symmetries, Burnside Counting, Table 1)
-- ============================================================================

theorem prove_claim_19 : claim_19 := by
  intro N s hN
  have hC : ∀ k : ℕ, k < N → corr (opC s) k = corr s k := by
    intro k _; unfold corr opC
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spinVal_not, spinVal_not]; ring
  have hR : ∀ k : ℕ, k < N → corr (opR s) k = corr s k := by
    intro k hk; unfold corr opR
    refine Finset.sum_bij (fun i _ => (⟨N - k - 1 - i.1, by omega⟩ : Fin (N - k)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨N - k - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro i _
      dsimp only
      have h1 : (⟨N - 1 - i.1, by omega⟩ : Fin N) = ⟨N - k - 1 - i.1 + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨N - 1 - (i.1 + k), by omega⟩ : Fin N) = ⟨N - k - 1 - i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]; ring
  have hA : ∀ k : ℕ, k < N → corr (opA s) k = if Even k then corr s k else -corr s k := by
    intro k hk; unfold corr opA
    split_ifs with hev
    · refine Finset.sum_congr rfl fun i _ => ?_
      rcases hev with ⟨t, rfl⟩
      have hpar : (i.1 + (t + t)) % 2 = i.1 % 2 := by omega
      rw [hpar]
      split_ifs <;> simp [spinVal_not]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hodd := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨t, rfl⟩
      have hpar : (i.1 + (2 * t + 1)) % 2 = 0 ↔ i.1 % 2 ≠ 0 := by omega
      by_cases hi : i.1 % 2 = 0
      · have hi' : ¬ ((i.1 + (2 * t + 1)) % 2 = 0) := by omega
        simp [hi, hi', spinVal_not]
      · have hi' : (i.1 + (2 * t + 1)) % 2 = 0 := by omega
        simp [hi, hi', spinVal_not]
  refine ⟨hC, hR, hA, ?_, ?_, ?_⟩
  · unfold energy; refine Finset.sum_congr rfl fun k hk => by rw [hC k (Finset.mem_Ico.mp hk).2]
  · unfold energy; refine Finset.sum_congr rfl fun k hk => by rw [hR k (Finset.mem_Ico.mp hk).2]
  · unfold energy
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hA k (Finset.mem_Ico.mp hk).2]
    split_ifs <;> ring

private lemma permR_sq (N : ℕ) : permR N * permR N = 1 := by
  ext s i; simp [permR, opR]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma permC_sq (N : ℕ) : permC N * permC N = 1 := by
  ext s i; simp [permC, opC]

private lemma permA_sq (N : ℕ) : permA N * permA N = 1 := by
  ext s i; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, permA, opA, Equiv.coe_fn_mk]
  split_ifs <;> simp

private lemma permR_mul_permC (N : ℕ) : permR N * permC N = permC N * permR N := by
  ext s i; rfl

private lemma permC_mul_permA (N : ℕ) : permC N * permA N = permA N * permC N := by
  ext s i; simp only [Equiv.Perm.mul_apply, permC, permA, opC, opA, Equiv.coe_fn_mk]
  split_ifs <;> simp

private lemma permR_mul_permA_odd {N : ℕ} (hodd : Odd N) :
    permR N * permA N = permA N * permR N := by
  ext s i
  simp only [Equiv.Perm.mul_apply, permR, permA, opR, opA, Equiv.coe_fn_mk]
  rcases hodd with ⟨t, rfl⟩
  have hpar : (2 * t + 1 - 1 - i.1) % 2 = i.1 % 2 := by omega
  rw [hpar]

private lemma permR_mul_permA_even {N : ℕ} (heven : Even N) :
    permR N * permA N = permC N * permA N * permR N := by
  ext s i
  simp only [Equiv.Perm.mul_apply, permR, permA, permC, opR, opA, opC, Equiv.coe_fn_mk]
  rcases heven with ⟨t, rfl⟩
  by_cases hi : i.1 % 2 = 0
  · have hi' : (t + t - 1 - i.1) % 2 ≠ 0 := by omega
    simp [hi, hi']
  · have hi' : (t + t - 1 - i.1) % 2 = 0 := by omega
    simp [hi, hi']

private def powBool {G : Type*} [Monoid G] (x : G) (b : Bool) : G :=
  if b then x else 1

private lemma powBool_mul_self {G : Type*} [Monoid G] {x : G} (hx : x * x = 1) (a b : Bool) :
    powBool x a * powBool x b = powBool x (xor a b) := by
  cases a <;> cases b <;> simp [powBool, hx]

private lemma powBool_comm {G : Type*} [Monoid G] {x y : G} (h : x * y = y * x) (a b : Bool) :
    powBool x a * powBool y b = powBool y b * powBool x a := by
  cases a <;> cases b <;> simp [powBool, h]

private def symElem (N : ℕ) (b c a : Bool) : Equiv.Perm (Fin N → Bool) :=
  powBool (permC N) b * powBool (permA N) c * powBool (permR N) a

private lemma symElem_mul_odd {N : ℕ} (hodd : Odd N) (b1 c1 a1 b2 c2 a2 : Bool) :
    symElem N b1 c1 a1 * symElem N b2 c2 a2 =
      symElem N (xor b1 b2) (xor c1 c2) (xor a1 a2) := by
  unfold symElem
  have hRC := powBool_comm (permR_mul_permC N) a1 b2
  have hRA := powBool_comm (permR_mul_permA_odd hodd) a1 c2
  have hCA := powBool_comm (permC_mul_permA N).symm c1 b2
  calc
    (powBool (permC N) b1 * powBool (permA N) c1 * powBool (permR N) a1) *
        (powBool (permC N) b2 * powBool (permA N) c2 * powBool (permR N) a2)
      = powBool (permC N) b1 * powBool (permA N) c1 * (powBool (permR N) a1 * powBool (permC N) b2) *
          powBool (permA N) c2 * powBool (permR N) a2 := by simp only [mul_assoc]
    _ = powBool (permC N) b1 * (powBool (permA N) c1 * powBool (permC N) b2) *
          (powBool (permR N) a1 * powBool (permA N) c2) * powBool (permR N) a2 := by
        rw [hRC]; simp only [mul_assoc]
    _ = (powBool (permC N) b1 * powBool (permC N) b2) *
          (powBool (permA N) c1 * powBool (permA N) c2) *
          (powBool (permR N) a1 * powBool (permR N) a2) := by
        rw [hCA, hRA]; simp only [mul_assoc]
    _ = powBool (permC N) (xor b1 b2) * powBool (permA N) (xor c1 c2) *
          powBool (permR N) (xor a1 a2) := by
        rw [powBool_mul_self (permC_sq N), powBool_mul_self (permA_sq N),
            powBool_mul_self (permR_sq N)]

private lemma symElem_mul_even {N : ℕ} (heven : Even N) (b1 c1 a1 b2 c2 a2 : Bool) :
    symElem N b1 c1 a1 * symElem N b2 c2 a2 =
      symElem N (xor (xor b1 b2) (a1 && c2)) (xor c1 c2) (xor a1 a2) := by
  unfold symElem
  have hRC := powBool_comm (permR_mul_permC N) a1 b2
  have hCA := powBool_comm (permC_mul_permA N).symm c1 b2
  have hRA : powBool (permR N) a1 * powBool (permA N) c2 =
      powBool (permC N) (a1 && c2) * powBool (permA N) c2 * powBool (permR N) a1 := by
    cases a1 <;> cases c2 <;> simp [powBool, permR_mul_permA_even heven]
  have hCA2 := powBool_comm (permC_mul_permA N).symm c1 (a1 && c2)
  calc
    (powBool (permC N) b1 * powBool (permA N) c1 * powBool (permR N) a1) *
        (powBool (permC N) b2 * powBool (permA N) c2 * powBool (permR N) a2)
      = powBool (permC N) b1 * powBool (permA N) c1 * (powBool (permR N) a1 * powBool (permC N) b2) *
          powBool (permA N) c2 * powBool (permR N) a2 := by simp only [mul_assoc]
    _ = powBool (permC N) b1 * (powBool (permA N) c1 * powBool (permC N) b2) *
          (powBool (permR N) a1 * powBool (permA N) c2) * powBool (permR N) a2 := by
        rw [hRC]; simp only [mul_assoc]
    _ = (powBool (permC N) b1 * powBool (permC N) b2) *
          (powBool (permA N) c1 * powBool (permC N) (a1 && c2)) *
          powBool (permA N) c2 * (powBool (permR N) a1 * powBool (permR N) a2) := by
        rw [hCA, hRA]; simp only [mul_assoc]
    _ = (powBool (permC N) b1 * powBool (permC N) b2 * powBool (permC N) (a1 && c2)) *
          (powBool (permA N) c1 * powBool (permA N) c2) *
          (powBool (permR N) a1 * powBool (permR N) a2) := by
        rw [hCA2]; simp only [mul_assoc]
    _ = powBool (permC N) (xor (xor b1 b2) (a1 && c2)) * powBool (permA N) (xor c1 c2) *
          powBool (permR N) (xor a1 a2) := by
        rw [powBool_mul_self (permC_sq N), powBool_mul_self (permC_sq N),
            powBool_mul_self (permA_sq N), powBool_mul_self (permR_sq N)]

private lemma symElem_mem (N : ℕ) (b c a : Bool) : symElem N b c a ∈ symGroup N := by
  unfold symElem symGroup
  have hC : powBool (permC N) b ∈ Subgroup.closure ({permR N, permC N, permA N} : Set _) := by
    cases b
    · exact Subgroup.one_mem _
    · dsimp [powBool]; exact Subgroup.subset_closure (by simp)
  have hA : powBool (permA N) c ∈ Subgroup.closure ({permR N, permC N, permA N} : Set _) := by
    cases c
    · exact Subgroup.one_mem _
    · dsimp [powBool]; exact Subgroup.subset_closure (by simp)
  have hR : powBool (permR N) a ∈ Subgroup.closure ({permR N, permC N, permA N} : Set _) := by
    cases a
    · exact Subgroup.one_mem _
    · dsimp [powBool]; exact Subgroup.subset_closure (by simp)
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hC hA) hR

private lemma symGroup_mem_range (N : ℕ) (g : Equiv.Perm (Fin N → Bool)) (hg : g ∈ symGroup N) :
    ∃ b c a : Bool, g = symElem N b c a := by
  let H : Subgroup (Equiv.Perm (Fin N → Bool)) :=
    { carrier := {x | ∃ b c a : Bool, x = symElem N b c a}
      one_mem' := ⟨false, false, false, by simp [symElem, powBool]⟩
      mul_mem' := by
        rintro _ _ ⟨b1, c1, a1, rfl⟩ ⟨b2, c2, a2, rfl⟩
        rcases Nat.even_or_odd N with hev | hodd
        · exact ⟨_, _, _, symElem_mul_even hev b1 c1 a1 b2 c2 a2⟩
        · exact ⟨_, _, _, symElem_mul_odd hodd b1 c1 a1 b2 c2 a2⟩
      inv_mem' := by
        rintro _ ⟨b, c, a, rfl⟩
        rcases Nat.even_or_odd N with hev | hodd
        · refine ⟨xor b (a && c), c, a, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          rw [symElem_mul_even hev]
          cases b <;> cases c <;> cases a <;> simp [symElem, powBool]
        · refine ⟨b, c, a, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          rw [symElem_mul_odd hodd]
          cases b <;> cases c <;> cases a <;> simp [symElem, powBool] }
  have hle : symGroup N ≤ H := by
    unfold symGroup
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨false, false, true, by simp [symElem, powBool]⟩
    · exact ⟨true, false, false, by simp [symElem, powBool]⟩
    · exact ⟨false, true, false, by simp [symElem, powBool]⟩
  exact hle hg

private lemma symElem_apply (N : ℕ) (b c a : Bool) (s : Fin N → Bool) (i : Fin N) :
    symElem N b c a s i =
      let base := if a then s ⟨N - 1 - i.1, by omega⟩ else s i
      let afterA := if c ∧ i.1 % 2 = 0 then !base else base
      if b then !afterA else afterA := by
  unfold symElem
  cases b <;> cases c <;> cases a <;>
    simp [powBool, permC, permA, permR, opC, opA, opR]

private lemma symElem_inj {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (fun p : Bool × Bool × Bool => symElem N p.1 p.2.1 p.2.2) := by
  rintro ⟨b1, c1, a1⟩ ⟨b2, c2, a2⟩ heq
  have htrue1 : symElem N b1 c1 a1 (fun _ => true) ⟨1, by omega⟩ =
      symElem N b2 c2 a2 (fun _ => true) ⟨1, by omega⟩ :=
    congrFun (congrArg (fun g : Equiv.Perm _ => g (fun _ => true)) heq) ⟨1, by omega⟩
  rw [symElem_apply, symElem_apply] at htrue1
  have hb : b1 = b2 := by
    cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> simp_all
  subst hb
  have htrue0 : symElem N b1 c1 a1 (fun _ => true) ⟨0, by omega⟩ =
      symElem N b1 c2 a2 (fun _ => true) ⟨0, by omega⟩ :=
    congrFun (congrArg (fun g : Equiv.Perm _ => g (fun _ => true)) heq) ⟨0, by omega⟩
  rw [symElem_apply, symElem_apply] at htrue0
  have hc : c1 = c2 := by
    cases b1 <;> cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> simp_all
  subst hc
  let s0 : Fin N → Bool := fun i => decide (i.1 = 0)
  have hs0 : symElem N b1 c1 a1 s0 ⟨0, by omega⟩ = symElem N b1 c1 a2 s0 ⟨0, by omega⟩ :=
    congrFun (congrArg (fun g : Equiv.Perm _ => g s0) heq) ⟨0, by omega⟩
  rw [symElem_apply, symElem_apply] at hs0
  have hne0 : N - 1 ≠ 0 := by omega
  have ha : a1 = a2 := by
    cases b1 <;> cases c1 <;> cases a1 <;> cases a2 <;> simp [s0, hne0] at hs0 <;> rfl
  subst ha
  rfl

private noncomputable def symGroupEquiv (N : ℕ) (hN : 2 ≤ N) :
    (Bool × Bool × Bool) ≃ symGroup N :=
  Equiv.ofBijective
    (fun p => ⟨symElem N p.1 p.2.1 p.2.2, symElem_mem N p.1 p.2.1 p.2.2⟩)
    ⟨fun p q h => symElem_inj hN (congrArg Subtype.val h),
     fun ⟨g, hg⟩ => by
       rcases symGroup_mem_range N g hg with ⟨b, c, a, rfl⟩
       exact ⟨(b, c, a), rfl⟩⟩

private def evenTripleMul (p q : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor (xor p.1 q.1) (p.2.2 && q.2.1), xor p.2.1 q.2.1, xor p.2.2 q.2.2)

private def d4ToTriple : DihedralGroup 4 → Bool × Bool × Bool
  | DihedralGroup.r 0 => (false, false, false)
  | DihedralGroup.r 1 => (false, true, true)
  | DihedralGroup.r 2 => (true, false, false)
  | DihedralGroup.r 3 => (true, true, true)
  | DihedralGroup.sr 0 => (false, false, true)
  | DihedralGroup.sr 1 => (true, true, false)
  | DihedralGroup.sr 2 => (true, false, true)
  | DihedralGroup.sr 3 => (false, true, false)

private lemma d4ToTriple_mul (x y : DihedralGroup 4) :
    d4ToTriple (x * y) = evenTripleMul (d4ToTriple x) (d4ToTriple y) := by
  revert x y; decide

private lemma d4ToTriple_bij : Function.Bijective d4ToTriple := by
  constructor
  · decide
  · intro p
    have : ∀ q : Bool × Bool × Bool, ∃ x : DihedralGroup 4, d4ToTriple x = q := by decide
    exact this p

theorem prove_claim_20 : claim_20 := by
  constructor
  · intro N hN hev
    have hcard : Nat.card (symGroup N) = 8 := by
      rw [← Nat.card_congr (symGroupEquiv N hN)]
      simp [Nat.card_eq_fintype_card]
    have hnonab : ∃ g h : symGroup N, g * h ≠ h * g := by
      refine ⟨⟨permR N, Subgroup.subset_closure (by simp)⟩,
              ⟨permA N, Subgroup.subset_closure (by simp)⟩, ?_⟩
      intro heq
      have h1 : permR N * permA N = permA N * permR N := congrArg Subtype.val heq
      rw [permR_mul_permA_even hev] at h1
      have h2 : symElem N true true true = symElem N false true true := by
        simpa [symElem, powBool, mul_assoc] using h1
      have h3 := @symElem_inj N hN (true, true, true) (false, true, true) h2
      simp at h3
    have hiso : Nonempty (symGroup N ≃* DihedralGroup 4) := by
      let φ : DihedralGroup 4 ≃ symGroup N :=
        (Equiv.ofBijective d4ToTriple d4ToTriple_bij).trans (symGroupEquiv N hN)
      refine ⟨(MulEquiv.mk φ ?_).symm⟩
      intro x y
      apply Subtype.ext
      change symElem N (d4ToTriple (x * y)).1 (d4ToTriple (x * y)).2.1 (d4ToTriple (x * y)).2.2 =
        symElem N (d4ToTriple x).1 (d4ToTriple x).2.1 (d4ToTriple x).2.2 *
        symElem N (d4ToTriple y).1 (d4ToTriple y).2.1 (d4ToTriple y).2.2
      rw [d4ToTriple_mul, symElem_mul_even hev]
      rfl
    exact ⟨hcard, hnonab, hiso⟩
  · intro N hN hodd
    have hN2 : 2 ≤ N := by omega
    have hcard : Nat.card (symGroup N) = 8 := by
      rw [← Nat.card_congr (symGroupEquiv N hN2)]
      simp [Nat.card_eq_fintype_card]
    have hab : ∀ g h : symGroup N, g * h = h * g := by
      intro g h
      rcases symGroup_mem_range N g.1 g.2 with ⟨b1, c1, a1, hg⟩
      rcases symGroup_mem_range N h.1 h.2 with ⟨b2, c2, a2, hh⟩
      apply Subtype.ext
      change g.1 * h.1 = h.1 * g.1
      rw [hg, hh, symElem_mul_odd hodd, symElem_mul_odd hodd]
      cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl
    have hsq : ∀ g : symGroup N, g * g = 1 := by
      intro g
      rcases symGroup_mem_range N g.1 g.2 with ⟨b, c, a, hg⟩
      apply Subtype.ext
      change g.1 * g.1 = 1
      rw [hg, symElem_mul_odd hodd]
      cases b <;> cases c <;> cases a <;> simp [symElem, powBool]
    exact ⟨hcard, hab, hsq⟩

private lemma fixedBy_card_zero {N : ℕ} (b c a : Bool)
    (hno : ∀ s : Fin N → Bool, symElem N b c a s ≠ s) :
    Nat.card {s : Fin N → Bool // symElem N b c a s = s} = 0 := by
  haveI : IsEmpty {s : Fin N → Bool // symElem N b c a s = s} := ⟨fun ⟨s, hs⟩ => hno s hs⟩
  simp

private lemma fixedBy_card_refl_odd {k : ℕ} (b c : Bool)
    (hcenter : (if b then !(if c ∧ k % 2 = 0 then true else false) else (if c ∧ k % 2 = 0 then true else false)) = false) :
    Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) b c true s = s} = 2 ^ (k + 1) := by
  let flip : ℕ → Bool → Bool := fun idx x =>
    let y := if c ∧ idx % 2 = 0 then !x else x
    if b then !y else y
  have hflip_invol : ∀ idx x, flip idx (flip idx x) = x := by
    intro idx x; dsimp only [flip]; cases b <;> cases c <;> split_ifs <;> simp
  have hflip_symm : ∀ idx x, idx < 2 * k + 1 → flip (2 * k - idx) x = flip idx x := by
    intro idx x hlt
    have hpar : (2 * k - idx) % 2 = idx % 2 := by omega
    dsimp only [flip]; rw [hpar]
  have hflip_k : ∀ x, flip k x = x := by
    intro x; dsimp only [flip]
    cases b <;> cases c <;> by_cases hk : k % 2 = 0 <;> simp [hk] at hcenter ⊢
  let e : {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) b c true s = s} ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun ⟨s, _⟩ i => s ⟨i.1, by omega⟩
      invFun := fun f =>
        ⟨fun i => if hi : i.1 ≤ k then f ⟨i.1, by omega⟩
                  else flip i.1 (f ⟨2 * k - i.1, by omega⟩),
         by
           funext i
           rw [symElem_apply]
           change flip i.1 _ = _
           have hsub : 2 * k + 1 - 1 - i.1 = 2 * k - i.1 := by omega
           by_cases hi : i.1 < k
           · have hi1 : i.1 ≤ k := by omega
             have hi2' : ¬ (2 * k + 1 - 1 - i.1 ≤ k) := by omega
             simp only [hi1, hi2', ↓reduceDIte]
             have hfl : ∀ x, flip i.1 (flip (2 * k + 1 - 1 - i.1) x) = x := fun x => by
               rw [show 2 * k + 1 - 1 - i.1 = 2 * k - i.1 by omega, hflip_symm i.1 x (by omega), hflip_invol]
             change flip i.1 (flip (2 * k + 1 - 1 - i.1) _) = _
             rw [hfl]
             congr 1; exact Fin.ext (by dsimp; omega)
           · by_cases heq : i.1 = k
             · have hi1 : i.1 ≤ k := by omega
               have hi2 : 2 * k + 1 - 1 - i.1 ≤ k := by omega
               simp only [hi1, hi2, ↓reduceDIte]
               have hfk : ∀ x, flip i.1 x = x := fun x => by rw [heq]; exact hflip_k x
               rw [hfk]
               exact congrArg f (Fin.ext (by change 2 * k + 1 - 1 - i.1 = i.1; omega))
             · have hi1 : ¬ (i.1 ≤ k) := by omega
               have hi2 : 2 * k + 1 - 1 - i.1 ≤ k := by omega
               simp only [hi1, hi2, ↓reduceDIte]
               exact congrArg (flip i.1) (congrArg f (Fin.ext (by change 2 * k + 1 - 1 - i.1 = 2 * k - i.1; omega)))⟩
      left_inv := by
        rintro ⟨s, hs⟩
        apply Subtype.ext
        funext i
        dsimp only
        split_ifs with hi
        · rfl
        · have hsi := congrFun hs i
          rw [symElem_apply] at hsi
          have h1 : (⟨2 * k + 1 - 1 - i.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k - i.1, by omega⟩ :=
            Fin.ext (by change 2 * k + 1 - 1 - i.1 = 2 * k - i.1; omega)
          rw [h1] at hsi
          exact hsi
      right_inv := by
        intro f; funext i
        have hi : i.1 ≤ k := by omega
        simp [hi] }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

private lemma burnside_symGroup (N : ℕ) (hN : 2 ≤ N) :
    8 * numSymClasses N =
      ∑ p : Bool × Bool × Bool,
        Nat.card {s : Fin N → Bool // symElem N p.1 p.2.1 p.2.2 s = s} := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (symGroup N) (Fin N → Bool)
  have hcardG : Fintype.card (symGroup N) = 8 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (symGroupEquiv N hN)]
    simp [Nat.card_eq_fintype_card]
  have horb : Fintype.card (Quotient (MulAction.orbitRel (symGroup N) (Fin N → Bool))) =
      numSymClasses N := (Nat.card_eq_fintype_card).symm
  rw [hcardG, horb, mul_comm] at hburn
  rw [← hburn]
  rw [← Fintype.sum_equiv (symGroupEquiv N hN)
    (fun p => Nat.card {s : Fin N → Bool // symElem N p.1 p.2.1 p.2.2 s = s})
    (fun g => Fintype.card (MulAction.fixedBy (Fin N → Bool) g))]
  intro p
  rw [Nat.card_eq_fintype_card]
  rfl

theorem prove_claim_22 : claim_22 := by
  intro N hN hodd
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hN2 : 2 ≤ 2 * k + 1 := by omega
  have hburn := burnside_symGroup (2 * k + 1) hN2
  have hsum8 :
      (∑ p : Bool × Bool × Bool,
        Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) p.1 p.2.1 p.2.2 s = s}) =
      2 ^ (2 * k + 1) + 2 ^ (k + 1) + 2 ^ (k + 1) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h_fff : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) false false false s = s} = 2 ^ (2 * k + 1) := by
      have heq : {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) false false false s = s} ≃ (Fin (2 * k + 1) → Bool) :=
        { toFun := Subtype.val
          invFun := fun s => ⟨s, by simp [symElem, powBool]⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq]; simp [Nat.card_eq_fintype_card]
    have h_tff : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) true false false s = s} = 0 :=
      fixedBy_card_zero true false false fun s h => by
        have := congrFun h ⟨0, by omega⟩; rw [symElem_apply] at this; simp at this
    have h_ftf : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) false true false s = s} = 0 :=
      fixedBy_card_zero false true false fun s h => by
        have := congrFun h ⟨0, by omega⟩; rw [symElem_apply] at this; simp at this
    have h_ttf : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) true true false s = s} = 0 :=
      fixedBy_card_zero true true false fun s h => by
        have := congrFun h ⟨1, by omega⟩; rw [symElem_apply] at this; simp at this
    have h_fft : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) false false true s = s} = 2 ^ (k + 1) :=
      fixedBy_card_refl_odd false false (by simp)
    have h_tft : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) true false true s = s} = 0 :=
      fixedBy_card_zero true false true fun s h => by
        have hk0 := congrFun h ⟨k, by omega⟩
        rw [symElem_apply] at hk0
        have hsub : (⟨2 * k + 1 - 1 - k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [false_and, ↓reduceIte, hsub] at hk0
        cases hx : s ⟨k, by omega⟩ <;> simp [hx] at hk0
    by_cases hke : k % 2 = 0
    · have h_ftt : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) false true true s = s} = 0 :=
        fixedBy_card_zero false true true fun s h => by
          have hk0 := congrFun h ⟨k, by omega⟩
          rw [symElem_apply] at hk0
          have hsub : (⟨2 * k + 1 - 1 - k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hke, true_and, ↓reduceIte, hsub] at hk0
          cases hx : s ⟨k, by omega⟩ <;> simp [hx] at hk0
      have h_ttt : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) true true true s = s} = 2 ^ (k + 1) :=
        fixedBy_card_refl_odd true true (by simp [hke])
      rw [h_fff, h_tff, h_ftf, h_ttf, h_fft, h_tft, h_ftt, h_ttt]; omega
    · have h_ftt : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) false true true s = s} = 2 ^ (k + 1) :=
        fixedBy_card_refl_odd false true (by simp [hke])
      have h_ttt : Nat.card {s : Fin (2 * k + 1) → Bool // symElem (2 * k + 1) true true true s = s} = 0 :=
        fixedBy_card_zero true true true fun s h => by
          have hk0 := congrFun h ⟨k, by omega⟩
          rw [symElem_apply] at hk0
          have hsub : (⟨2 * k + 1 - 1 - k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hke, and_false, ↓reduceIte, hsub] at hk0
          cases hx : s ⟨k, by omega⟩ <;> simp [hx] at hk0
      rw [h_fff, h_tff, h_ftf, h_ttf, h_fft, h_tft, h_ftt, h_ttt]; omega
  rw [hsum8] at hburn
  have hcast : (8 : ℝ) * (numSymClasses (2 * k + 1) : ℝ) = (2 : ℝ) ^ (2 * k + 1) + 4 * (2 : ℝ) ^ k := by
    have : ((8 * numSymClasses (2 * k + 1) : ℕ) : ℝ) = ((2 ^ (2 * k + 1) + 2 ^ (k + 1) + 2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hburn
    push_cast at this
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    linarith
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  have hp1 : (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℤ) - 3) = (2 : ℝ) ^ (2 * k + 1) / 8 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have hp2 : (2 : ℝ) ^ ((k : ℤ) - 1) = (2 : ℝ) ^ k / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  rw [hp1, hp2]
  linarith

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  have h1 := h 3 1 (by omega) ⟨1, rfl⟩ (by omega) (by omega)
  have h32 : (numBoundaryClasses 3 1 : ℝ) = 3 / 2 := by
    rw [h1]; norm_num
  have h2n : ((2 * numBoundaryClasses 3 1 : ℕ) : ℝ) = (3 : ℝ) := by
    push_cast; linarith
  have hnat : 2 * numBoundaryClasses 3 1 = 3 := by exact_mod_cast h2n
  omega

theorem refute_claim_26 : ¬ claim_26 := by
  intro h
  have h1 := h 3 1 (by omega) (by omega) (by omega)
  have h32 : (numBoundaryClasses 3 1 : ℝ) = 3 / 2 := by
    rw [h1]; norm_num
  have h2n : ((2 * numBoundaryClasses 3 1 : ℕ) : ℝ) = (3 : ℝ) := by
    push_cast; linarith
  have hnat : 2 * numBoundaryClasses 3 1 = 3 := by exact_mod_cast h2n
  omega

private def symApply14 (b c a : Bool) (s : Fin 14 → Bool) : Fin 14 → Bool :=
  fun i =>
    let base := if a then s ⟨13 - i.1, by omega⟩ else s i
    let afterA := if c ∧ i.1 % 2 = 0 then !base else base
    if b then !afterA else afterA

theorem refute_claim_27 : ¬ claim_27 := by
  rintro ⟨hmin, hcomp⟩
  let s0 : Fin 14 → Bool := rleToSeq [5, 1, 1, 1, 2, 2, 2] rfl
  have he19 : energy s0 = 19 := by decide
  have hopt : ∀ t : Fin 14 → Bool, energy s0 ≤ energy t := by
    intro t; rw [he19]; exact hmin t
  rcases hcomp s0 hopt with ⟨r, hr, g, hgr⟩
  rcases symGroup_mem_range 14 g.1 g.2 with ⟨b, c, a, hg⟩
  have happly : symApply14 b c a r = s0 := by
    rw [hg] at hgr
    funext i
    have h1 := congrFun hgr i
    simpa [symElem_apply, symApply14] using h1
  have hchk : ∀ r' : Fin 14 → Bool,
      (∀ b' c' a' : Bool, (List.finRange 14).any (fun i => symApply14 b' c' a' r' i != s0 i) = true) →
      symApply14 b c a r' ≠ s0 := by
    intro r' hne heq
    have h1 := List.any_eq_true.mp (hne b c a)
    rcases h1 with ⟨i, _, hi⟩
    rw [congrFun heq i] at hi
    simp at hi
  simp only [table1N14Reps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly
  · exact hchk _ (by decide) happly

end Audit.A3489
