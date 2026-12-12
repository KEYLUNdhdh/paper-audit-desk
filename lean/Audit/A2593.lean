import Mathlib

set_option autoImplicit false

namespace Audit.A2593

open Finset

/-- q-th root of unity ξ = exp(2πi/q) (paper §2 symbols). -/
noncomputable def xi (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

/-- Aperiodic cross-correlation for τ ≥ 0 (paper Definition, Eq. for 0 ≤ τ ≤ L-1). -/
noncomputable def corrPos {q : ℕ} (a b : ℕ → ZMod q) (L τ : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (L - τ), (xi q) ^ (a i - b (i + τ)).val

/-- Aperiodic cross-correlation R_{a,b}(τ) for all integers τ (paper §2 Definition;
    τ < 0 branch: ∑_{i=0}^{L-1+τ} ξ^{a_{i-τ}-b_i}). Sequences are ℕ-indexed;
    only indices < L matter. -/
noncomputable def corr {q : ℕ} (a b : ℕ → ZMod q) (L : ℕ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ then corrPos a b L τ.toNat
  else ∑ i ∈ Finset.range (L - (-τ).toNat), (xi q) ^ (a (i + (-τ).toNat) - b i).val

/-- ACCF between two (N,L)-SSs: R_{A,B}(τ) = ∑_{n=1}^N R_{a_n,b_n}(τ). -/
noncomputable def corrSet {q N : ℕ} (A B : Fin N → ℕ → ZMod q) (L : ℕ) (τ : ℤ) : ℂ :=
  ∑ n, corr (A n) (B n) L τ

/-- (N,L)-CSS: R_A(τ) = 0 for all τ ≠ 0 (outside range the sum is empty, hence 0). -/
def IsCSS {q N : ℕ} (A : Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → corrSet A A L τ = 0

/-- (N,L)-ESCSS: R_A(τ) = 0 for all even τ ≠ 0 (paper: even 1 < |τ|). -/
def IsESCSS {q N : ℕ} (A : Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → Even τ → corrSet A A L τ = 0

/-- (M,N,L,Z)-ZCCS (paper §2 Definition). -/
def IsZCCS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L Z : ℕ) : Prop :=
  (∀ i, corrSet (fam i) (fam i) L 0 = ((N * L : ℕ) : ℂ)) ∧
  (∀ i (τ : ℤ), τ ≠ 0 → τ.natAbs < Z → corrSet (fam i) (fam i) L τ = 0) ∧
  (∀ i j, i ≠ j → ∀ τ : ℤ, τ.natAbs < Z → corrSet (fam i) (fam j) L τ = 0)

/-- (M,N,L)-MOCSS: ZCCS with Z = L. -/
def IsMOCSS {q M N : ℕ} (fam : Fin M → Fin N → ℕ → ZMod q) (L : ℕ) : Prop :=
  IsZCCS fam L L

/-- (M,L)-CCC: MOCSS with M = N (flock size equals set size). -/
def IsCCC {q M : ℕ} (fam : Fin M → Fin M → ℕ → ZMod q) (L : ℕ) : Prop :=
  IsMOCSS fam L

/-- q-ary digit: digit q k i = (i / q^k) % q (least significant digit k = 0). -/
def digit (q k i : ℕ) : ℕ := (i / q ^ k) % q

/-- Digit as element of ZMod q: the variable x_{k+1} evaluated at index i. -/
def digitZ (q k i : ℕ) : ZMod q := (digit q k i : ZMod q)

/-- The digit vector of i: x_k = digitZ q (k-1) i, here ℕ-indexed x k = digitZ q k i. -/
def digitVec (q i : ℕ) : ℕ → ZMod q := fun k => digitZ q k i

/-- Cross term ∑_{k=1}^{m-1} x_{π(k)} x_{π(k+1)} (0-based: k = 0..m-2). -/
def crossSum {q : ℕ} (π : ℕ → ℕ) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ k ∈ Finset.range (m - 1), x (π k) * x (π (k + 1))

/-- Univariate part ∑_{l=1}^{q-1} ∑_{k=1}^{m} c_{l,k} x_k^l (0-based l,k). -/
def uniSum {q : ℕ} (c : ℕ → ℕ → ZMod q) (x : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  ∑ l ∈ Finset.range (q - 1), ∑ k ∈ Finset.range m, c l k * (x k) ^ (l + 1)

/-- EBF value in Theorem th-css: α∑x_{π(k)}x_{π(k+1)} + ∑_{l,k}c_{l,k}x_k^l + c_0. -/
def ebfVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * crossSum π x m + uniSum c x m + c0

/-- Sequence f_n of Theorem th-css: f_n(x) = f(x) + n·x_{π(1)} associated to index i. -/
def cssSeq {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m n i : ℕ) : ZMod q :=
  ebfVal α π c c0 m (digitVec q i) + (n : ZMod q) * digitZ q (π 0) i

/-- EBF value in Theorem th-zccs: cross sum only over the first m-v variables. -/
def zccsVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * (∑ k ∈ Finset.range (m - v - 1), x (π k) * x (π (k + 1))) + uniSum c x m + c0

/-- Sequence s_n^p of Theorem th-zccs (p digits LSB-first, as in Table 1 of the paper). -/
def zccsSeq {q : ℕ} (α β : ZMod q) (π : ℕ → ℕ) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (m v p n i : ℕ) : ZMod q :=
  zccsVal α π c c0 m v (digitVec q i)
    + (n : ZMod q) * digitZ q (π 0) i
    + β * ((digit q 0 p : ZMod q) * digitZ q (π (m - v - 1)) i
      + ∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (m - v + k) i)

/-- π is a permutation of {0, …, m-1} (ℕ-coded form of the paper's permutations). -/
def IsPermRange (π : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ k, k < m → π k < m) ∧
  (∀ a b, a < m → b < m → π a = π b → a = b) ∧
  (∀ k, k < m → ∃ j, j < m ∧ π j = k)

/-- Concatenation a|b: first part a of length L1 followed by b. -/
def concatSeq {q : ℕ} (a b : ℕ → ZMod q) (L1 : ℕ) : ℕ → ZMod q :=
  fun i => if i < L1 then a i else b (i - L1)

/-- Interleaved sequence I(a,b) = (a_0,b_0,a_1,b_1,…). -/
def interleaveSeq {q : ℕ} (a b : ℕ → ZMod q) : ℕ → ZMod q :=
  fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)

/-- φ(d,a,b) = (a⊕d_0)|(b⊕d_1)|(a⊕d_2)|(b⊕d_3)|… with block length Lb = length of a, b
    (Lemma le-mocss: d = p_t/q_t has length L1, a, b are rows of C of length L2 = Lb). -/
def phiSeq {q : ℕ} (d a b : ℕ → ZMod q) (Lb : ℕ) : ℕ → ZMod q :=
  fun i => (if (i / Lb) % 2 = 0 then a (i % Lb) else b (i % Lb)) + d (i / Lb)

/-- Row (t,j) of S^{k,t} in Lemma le-mocss, ℕ-coded: idx = t*M + j. -/
def mocssSeq {q : ℕ} (P Q : ℕ → ℕ → ZMod q) (C : ℕ → ℕ → ℕ → ZMod q) (M L1 L2 k idx : ℕ) : ℕ → ZMod q :=
  let t := idx / M
  let j := idx % M
  if k < M / 2 then phiSeq (P t) (C (2 * k) j) (C (2 * k + 1) j) L2
  else phiSeq (Q t) (C (2 * k - M) j) (C (2 * k - M + 1) j) L2

/-- Row k of A^m in Theorem th-escss: I(s_{2k}^m, s_{2k+1}^m). -/
def escssSeq {q : ℕ} (S : ℕ → ℕ → ℕ → ZMod q) (m k : ℕ) : ℕ → ZMod q :=
  interleaveSeq (S m (2 * k)) (S m (2 * k + 1))

/-- Row idx of C^m in Theorem th-moscc: rows a_n|b_n then a_n|-b_n (idx < M first). -/
def mosccSeq {q : ℕ} (A B : ℕ → ℕ → ℕ → ZMod q) (M L1 m idx : ℕ) : ℕ → ZMod q :=
  if idx < M then concatSeq (A m idx) (B m idx) L1
  else concatSeq (A m (idx - M)) (fun i => -B m (idx - M) i) L1

/-- Row of the union family in Theorem th-ccc: set index (k,s), row index (t,j),
    both packed with block size M2, built by Lemma le-mocss from A^{2k}, A^{2k+1}, B. -/
def cccUnionSeq {q : ℕ} (S1 B : ℕ → ℕ → ℕ → ZMod q) (M2 L1 L2 : ℕ)
    (setIdx idx : ℕ) : ℕ → ZMod q :=
  let k := setIdx / M2
  let s := setIdx % M2
  let t := idx / M2
  let j := idx % M2
  mocssSeq (fun tt => escssSeq S1 (2 * k) tt) (fun tt => escssSeq S1 (2 * k + 1) tt)
    B M2 (2 * L1) L2 s (t * M2 + j)

/-- The five sequences listed in the Example after Theorem th-css (q=5, m=2), verbatim. -/
def listedRows : List (List ℕ) :=
  [[0,4,3,3,0,1,1,1,2,0,3,4,0,2,1,4,1,3,1,1,2,0,3,2,3],
   [0,4,3,3,0,2,2,2,3,1,0,1,2,4,3,2,4,1,4,4,1,4,2,1,2],
   [0,4,3,3,0,3,3,3,4,2,2,3,4,1,0,0,2,4,2,2,0,3,1,0,1],
   [0,4,3,3,0,4,4,4,0,3,4,0,1,3,2,3,0,2,0,0,4,2,0,4,0],
   [0,4,3,3,0,0,0,0,1,4,1,2,3,0,4,1,3,0,3,3,3,1,4,3,4]]

def listedSeq (n i : ℕ) : ZMod 5 := ((listedRows.getD n []).getD i 0 : ZMod 5)

/-- Parameters of the th-css Example: π = (2,1) 1-based, coefficients as printed. -/
def πex : ℕ → ℕ := fun k => 1 - k

def cEx : ℕ → ℕ → ZMod 5 :=
  fun l k => (([[1,3],[2,4],[1,1],[0,3]].getD l [0,0]).getD k 0 : ZMod 5)

def cssSeqExample (n i : ℕ) : ZMod 5 := cssSeq 1 πex cEx 0 2 n i

/-- Ternary EBF of Lemma le-css: α∑x_{π(k)}x_{π(k+1)} + ∑c_k x_k^2 + ∑d_k x_k + d_0. -/
def ternVal {q : ℕ} (α : ZMod q) (π : ℕ → ℕ) (c d : ℕ → ZMod q) (d0 : ZMod q)
    (m : ℕ) (x : ℕ → ZMod q) : ZMod q :=
  α * crossSum π x m + (∑ k ∈ Finset.range m, c k * (x k) ^ 2)
    + (∑ k ∈ Finset.range m, d k * x k) + d0

/-- Parameters of the th-zccs Example: q=3, m=3, v=1, π = id on first block,
    α=2, β=1, (c_{1,·})=(1,2,1), (c_{2,·})=(0,1,2). -/
def cEx3 : ℕ → ℕ → ZMod 3 :=
  fun l k => (([[1,2,1],[0,1,2]].getD l [0,0,0]).getD k 0 : ZMod 3)

def zccsSeqExample (p n i : ℕ) : ZMod 3 :=
  zccsSeq 2 1 (fun k => k) cEx3 0 3 1 p n i

/-- Table 1 (Example ex-zccs) printed sequences, verbatim: tableRows s n = row n of S^s. -/
def tableRows : List (List (List ℕ)) :=
  [[[0,1,2,0,0,0,2,1,0,0,1,2,0,0,0,2,1,0,1,2,0,1,1,1,0,2,1], [0,2,1,0,1,2,2,2,2,0,2,1,0,1,2,2,2,2,1,0,2,1,2,0,0,0,0], [0,0,0,0,2,1,2,0,1,0,0,0,0,2,1,2,0,1,1,1,1,1,0,2,0,1,2]],
  [[0,1,2,1,1,1,1,0,2,0,1,2,1,1,1,1,0,2,1,2,0,2,2,2,2,1,0], [0,2,1,1,2,0,1,1,1,0,2,1,1,2,0,1,1,1,1,0,2,2,0,1,2,2,2], [0,0,0,1,0,2,1,2,0,0,0,0,1,0,2,1,2,0,1,1,1,2,1,0,2,0,1]],
  [[0,1,2,2,2,2,0,2,1,0,1,2,2,2,2,0,2,1,1,2,0,0,0,0,1,0,2], [0,2,1,2,0,1,0,0,0,0,2,1,2,0,1,0,0,0,1,0,2,0,1,2,1,1,1], [0,0,0,2,1,0,0,1,2,0,0,0,2,1,0,0,1,2,1,1,1,0,2,1,1,2,0]],
  [[0,1,2,0,0,0,2,1,0,1,2,0,1,1,1,0,2,1,0,1,2,0,0,0,2,1,0], [0,2,1,0,1,2,2,2,2,1,0,2,1,2,0,0,0,0,0,2,1,0,1,2,2,2,2], [0,0,0,0,2,1,2,0,1,1,1,1,1,0,2,0,1,2,0,0,0,0,2,1,2,0,1]],
  [[0,1,2,1,1,1,1,0,2,1,2,0,2,2,2,2,1,0,0,1,2,1,1,1,1,0,2], [0,2,1,1,2,0,1,1,1,1,0,2,2,0,1,2,2,2,0,2,1,1,2,0,1,1,1], [0,0,0,1,0,2,1,2,0,1,1,1,2,1,0,2,0,1,0,0,0,1,0,2,1,2,0]],
  [[0,1,2,2,2,2,0,2,1,1,2,0,0,0,0,1,0,2,0,1,2,2,2,2,0,2,1], [0,2,1,2,0,1,0,0,0,1,0,2,0,1,2,1,1,1,0,2,1,2,0,1,0,0,0], [0,0,0,2,1,0,0,1,2,1,1,1,0,2,1,1,2,0,0,0,0,2,1,0,0,1,2]],
  [[0,1,2,0,0,0,2,1,0,2,0,1,2,2,2,1,0,2,2,0,1,2,2,2,1,0,2], [0,2,1,0,1,2,2,2,2,2,1,0,2,0,1,1,1,1,2,1,0,2,0,1,1,1,1], [0,0,0,0,2,1,2,0,1,2,2,2,2,1,0,1,2,0,2,2,2,2,1,0,1,2,0]],
  [[0,1,2,1,1,1,1,0,2,2,0,1,0,0,0,0,2,1,2,0,1,0,0,0,0,2,1], [0,2,1,1,2,0,1,1,1,2,1,0,0,1,2,0,0,0,2,1,0,0,1,2,0,0,0], [0,0,0,1,0,2,1,2,0,2,2,2,0,2,1,0,1,2,2,2,2,0,2,1,0,1,2]],
  [[0,1,2,2,2,2,0,2,1,2,0,1,1,1,1,2,1,0,2,0,1,1,1,1,2,1,0], [0,2,1,2,0,1,0,0,0,2,1,0,1,2,0,2,2,2,2,1,0,1,2,0,2,2,2], [0,0,0,2,1,0,0,1,2,2,2,2,1,0,2,2,0,1,2,2,2,1,0,2,2,0,1]]]

def tableSeq (s n i : ℕ) : ZMod 3 := (((tableRows.getD s []).getD n []).getD i 0 : ZMod 3)

/-- Eq. (RabRba) in §2: R_{b,a}(-τ) = R_{a,b}^*(τ) for all lengths, sequences, shifts τ. -/
def claim_1 : Prop :=
  ∀ (q L : ℕ) (a b : ℕ → ZMod q) (τ : ℤ),
    corr b a L (-τ) = star (corr a b L τ)

/-- Lemma (Suehiro-1988) in §2: a (M,N,L)-MOCSS satisfies M ≤ N. -/
def claim_2 : Prop :=
  ∀ (q M N L : ℕ), 0 < N → 0 < L → ∀ (fam : Fin M → Fin N → ℕ → ZMod q),
    IsMOCSS fam L → M ≤ N

/-- Lemma (Feng-2013) in §2: a (M,N,L,Z)-ZCCS satisfies M ≤ N⌊L/Z⌋ (Z ≥ 1). -/
def claim_3 : Prop :=
  ∀ (q M N L Z : ℕ), 0 < N → 0 < L → 1 ≤ Z → Z ≤ L → ∀ (fam : Fin M → Fin N → ℕ → ZMod q),
    IsZCCS fam L Z → M ≤ N * (L / Z)

/-- Example in §2 (EBF): associated sequences of x_1, x_2, x_1x_2+1 for m=2, q=3. -/
def claim_4 : Prop :=
  ∀ i, i < 9 →
    digitZ 3 0 i = (([0,1,2,0,1,2,0,1,2].getD i 0) : ZMod 3) ∧
    digitZ 3 1 i = (([0,0,0,1,1,1,2,2,2].getD i 0) : ZMod 3) ∧
    (digitZ 3 0 i * digitZ 3 1 i + 1) = (([1,1,1,1,2,0,1,0,2].getD i 0) : ZMod 3)

/-- Lemma le-css (Wang-Ma-2020): the ternary {f, f+x_{π(1)}, f+2x_{π(1)}} is a CSS. -/
def claim_5 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (α : ZMod 3), IsUnit α → ∀ (π : ℕ → ℕ), IsPermRange π m →
    ∀ (c d : ℕ → ZMod 3) (d0 : ZMod 3),
      IsCSS (fun n : Fin 3 => fun i =>
        ternVal α π c d d0 m (digitVec 3 i) + (n.val : ZMod 3) * digitZ 3 (π 0) i) (3 ^ m)

/-- Theorem th-css: {f_n}_{n=0}^{q-1} forms a q-ary CSS of length q^m. -/
def claim_6 : Prop :=
  ∀ (q m : ℕ), 2 ≤ q → 1 ≤ m → ∀ (α : ZMod q), IsUnit α →
    ∀ (π : ℕ → ℕ), IsPermRange π m → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q),
      IsCSS (fun n : Fin q => fun i => cssSeq α π c c0 m n.val i) (q ^ m)

/-- Example after Theorem th-css: the five listed sequences are the ones given by
    Theorem th-css for the printed parameters (f_1 listed = n=1-generated sequence). -/
def claim_7 : Prop :=
  ∀ k, k < 5 → ∀ i, i < 25 → listedSeq k i = cssSeqExample (k + 1) i

/-- Example after Theorem th-css: the listed family F = {f_1,…,f_5} is a (5,25)-CSS. -/
def claim_8 : Prop :=
  IsCSS (fun n : Fin 5 => listedSeq n.val) 25

/-- Theorem th-zccs: S = {S^p} is a (q^{v+1},q,q^m,q^{m-v})-ZCCS.
    (The printed formula needs m-v ≥ 1 for x_{π(1)} and x_{π(m-v)}; the boundary case is kept as printed.
    π, printed as a partition, is used in the proof as a permutation
    of the first m-v variables.) -/
def claim_9 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m →
    ∀ (α β : ZMod q), IsUnit α → IsUnit β →
    ∀ (π : ℕ → ℕ), IsPermRange π (m - v) → ∀ (c : ℕ → ℕ → ZMod q) (c0 : ZMod q),
      IsZCCS (fun p : Fin (q ^ (v + 1)) => fun n : Fin q =>
        zccsSeq α β π c c0 m v p.val n.val) (q ^ m) (q ^ (m - v))

/-- Eq. (21)–(23) in the proof of Theorem th-zccs: within each block of length
    q^{m-v} the sequence s_n^p is the first block shifted by a constant (the tail
    digits x_{m-v+1},…,x_m are constant on a block). -/
def claim_10 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → ∀ (π : ℕ → ℕ), (∀ k, k < m - v → π k < m - v) →
    ∀ (α β : ZMod q) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q) (r t : ℕ),
      (∀ (n b : ℕ), b < q ^ v → ∃ d : ZMod q, ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v r n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v r n i + d) ∧
      (∀ (n b : ℕ), b < q ^ v → ∃ d : ZMod q, ∀ i, i < q ^ (m - v) →
        zccsSeq α β π c c0 m v t n (i + b * q ^ (m - v)) =
          zccsSeq α β π c c0 m v t n i + d)

/-- Remark after Theorem th-zccs (optimality): q^{v+1} = q·(q^m / q^{m-v}). -/
def claim_11 : Prop :=
  ∀ (q m v : ℕ), 2 ≤ q → 2 ≤ m → v ≤ m → q ^ (v + 1) = q * (q ^ m / q ^ (m - v))

/-- Example ex-zccs (Table 1): the 27 printed sequences equal the sequences
    produced by Theorem th-zccs for the printed parameters. -/
def claim_13 : Prop :=
  ∀ s, s < 9 → ∀ n, n < 3 → ∀ i, i < 27 →
    tableSeq s n i = zccsSeqExample s n i

/-- Lemma le-mocss (Shen-Yang-2021): from mutually orthogonal (N,L1)-ESCSSs P,Q and an
    (M,L2)-CCC C (M even), the φ-concatenation family S is an (M,MN,L1·L2)-MOCSS. -/
def claim_14 : Prop :=
  ∀ (q M N L1 L2 : ℕ), Even M →
    ∀ (P Q : ℕ → ℕ → ZMod q) (C : ℕ → ℕ → ℕ → ZMod q),
      IsESCSS (fun t : Fin N => P t.val) L1 →
      IsESCSS (fun t : Fin N => Q t.val) L1 →
      (∀ τ : ℤ, corrSet (fun t : Fin N => P t.val) (fun t : Fin N => Q t.val) L1 τ = 0) →
      IsCCC (fun a b : Fin M => C a.val b.val) L2 →
      IsMOCSS (fun k : Fin M => fun idx : Fin (M * N) =>
        mocssSeq P Q C M L1 L2 k.val idx.val) (L1 * L2)

/-- Theorem th-escss: interleaving consecutive rows of an (M,L)-CCC gives, for distinct
    m₁ ≠ m₂, zero cross-correlation at every even shift τ. -/
def claim_15 : Prop :=
  ∀ (q M L : ℕ), Even M → ∀ (S : ℕ → ℕ → ℕ → ZMod q),
    IsCCC (fun a b : Fin M => S a.val b.val) L →
    ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ τ : ℤ, Even τ →
      corrSet (fun k : Fin (M / 2) => escssSeq S m₁.val k.val)
        (fun k : Fin (M / 2) => escssSeq S m₂.val k.val) (2 * L) τ = 0


/-- Theorem th-moscc: from (M,L1)-CCC A and (M,L2)-CCC B, C^m = [A^m|B^m; A^m|-B^m]
    is an (M,2M,L1+L2)-MOCSS. -/
def claim_16 : Prop :=
  ∀ (q M L1 L2 : ℕ), 0 < L1 → 0 < L2 → ∀ (A B : ℕ → ℕ → ℕ → ZMod q),
    IsCCC (fun a b : Fin M => A a.val b.val) L1 →
    IsCCC (fun a b : Fin M => B a.val b.val) L2 →
    IsMOCSS (fun m : Fin M => fun idx : Fin (2 * M) =>
      mosccSeq A B M L1 m.val idx.val) (L1 + L2)

/-- Remark after Lemma le-mocss (tex:437-439): the mutual orthogonality hypothesis
    can be weakened to vanishing at even shifts only. -/
def claim_17 : Prop :=
  ∀ (q M N L1 L2 : ℕ), Even M →
    ∀ (P Q : ℕ → ℕ → ZMod q) (C : ℕ → ℕ → ℕ → ZMod q),
      IsESCSS (fun t : Fin N => P t.val) L1 →
      IsESCSS (fun t : Fin N => Q t.val) L1 →
      (∀ τ : ℤ, Even τ → corrSet (fun t : Fin N => P t.val) (fun t : Fin N => Q t.val) L1 τ = 0) →
      IsCCC (fun a b : Fin M => C a.val b.val) L2 →
      IsMOCSS (fun k : Fin M => fun idx : Fin (M * N) =>
        mocssSeq P Q C M L1 L2 k.val idx.val) (L1 * L2)

/-- Remark after Theorem th-escss (tex:474-476): each A^m in th-escss is an
    (M/2, 2L)-ESCSS. -/
def claim_18 : Prop :=
  ∀ (q M L : ℕ), Even M → ∀ (S : ℕ → ℕ → ℕ → ZMod q),
    IsCCC (fun a b : Fin M => S a.val b.val) L →
    ∀ m : Fin M, IsESCSS (fun k : Fin (M / 2) => escssSeq S m.val k.val) (2 * L)

theorem aux_xi5_pow : (xi 5) ^ 5 = 1 := by
  unfold xi
  rw [← Complex.exp_nat_mul]
  have h5 : ((5 : ℕ) : ℂ) ≠ 0 := by norm_num
  have heq : ((5 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
  rw [heq, Complex.exp_two_pi_mul_I]

theorem aux_xi5_im : (xi 5).im = Real.sin (2 * Real.pi / 5) := by
  unfold xi
  rw [show (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))
      = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

theorem aux_xi5_ne_one : xi 5 ≠ 1 := by
  intro h
  have him : (xi 5).im = 0 := by rw [h]; rfl
  rw [aux_xi5_im] at him
  have hp := Real.pi_pos
  have hpos : 0 < Real.sin (2 * Real.pi / 5) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith
  linarith

theorem aux_xi5_geom : (∑ e ∈ Finset.range 5, (xi 5) ^ e) = 0 := by
  have h := geom_sum_mul (xi 5) 5
  rw [aux_xi5_pow, sub_self] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact absurd (eq_of_sub_eq_zero h1) aux_xi5_ne_one

theorem aux_toNat_eq_natAbs_of_nonneg {τ : ℤ} (hτ : 0 ≤ τ) : τ.toNat = τ.natAbs := by
  have h1 : ((τ.toNat : ℕ) : ℤ) = τ := Int.toNat_of_nonneg hτ
  have h2 : ((τ.natAbs : ℕ) : ℤ) = τ := Int.natAbs_of_nonneg hτ
  exact_mod_cast h1.trans h2.symm

theorem aux_corrSet_eq_zero_of_le_natAbs {N L q : ℕ} (A B : Fin N → ℕ → ZMod q) (τ : ℤ)
    (h : L ≤ τ.natAbs) : corrSet A B L τ = 0 := by
  unfold corrSet
  apply Finset.sum_eq_zero
  intro n _
  unfold corr
  by_cases hτ : 0 ≤ τ
  · rw [if_pos hτ]
    unfold corrPos
    rw [aux_toNat_eq_natAbs_of_nonneg hτ, Nat.sub_eq_zero_of_le h]
    simp
  · rw [if_neg hτ]
    have h1 : (-τ).toNat = τ.natAbs := by
      rw [aux_toNat_eq_natAbs_of_nonneg (by omega : (0 : ℤ) ≤ -τ), Int.natAbs_neg]
    rw [h1, Nat.sub_eq_zero_of_le h]
    simp

theorem aux_sum_pow_uniform {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ)
    (hcount : ∀ e : ℕ, e < 5 → (s.filter (fun i => f i % 5 = e)).card = c) :
    ∑ i ∈ s, (xi 5) ^ (f i) = 0 := by
  have hpow : ∀ i, (xi 5) ^ (f i) = (xi 5) ^ (f i % 5) := by
    intro i
    conv_lhs => rw [← Nat.div_add_mod (f i) 5]
    rw [pow_add, pow_mul, aux_xi5_pow, one_pow, one_mul]
  have hinner : ∀ e ∈ Finset.range 5,
      (∑ i ∈ s.filter (fun i => f i % 5 = e), (xi 5) ^ (f i % 5)) = (c : ℂ) * (xi 5) ^ e := by
    intro e he
    have h1 : (∑ i ∈ s.filter (fun i => f i % 5 = e), (xi 5) ^ (f i % 5))
        = ∑ _i ∈ s.filter (fun i => f i % 5 = e), (xi 5) ^ e := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2]
    rw [h1, Finset.sum_const, hcount e (Finset.mem_range.mp he), nsmul_eq_mul]
  calc ∑ i ∈ s, (xi 5) ^ (f i) = ∑ i ∈ s, (xi 5) ^ (f i % 5) :=
        Finset.sum_congr rfl (fun i _ => hpow i)
    _ = ∑ e ∈ Finset.range 5, ∑ i ∈ s.filter (fun i => f i % 5 = e), (xi 5) ^ (f i % 5) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) _).symm
    _ = ∑ e ∈ Finset.range 5, (c : ℂ) * (xi 5) ^ e := Finset.sum_congr rfl hinner
    _ = (c : ℂ) * ∑ e ∈ Finset.range 5, (xi 5) ^ e :=
        (Finset.mul_sum (Finset.range 5) (fun e => (xi 5) ^ e) (c : ℂ)).symm
    _ = 0 := by rw [aux_xi5_geom, mul_zero]

theorem aux_listed_corrSet_pos_of_count (t : ℕ)
    (hcount : ∀ e : ℕ, e < 5 →
      (((Finset.univ : Finset (Fin 5)) ×ˢ Finset.range (25 - t)).filter
        (fun p => (listedSeq p.1.val p.2 - listedSeq p.1.val (p.2 + t)).val % 5 = e)).card
        = 25 - t) :
    corrSet (fun n : Fin 5 => listedSeq n.val) (fun n : Fin 5 => listedSeq n.val) 25 (t : ℤ) = 0 := by
  have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
  simp only [corrSet, corr, corrPos, Int.toNat_natCast, ht_nonneg, if_true]
  rw [← Finset.sum_product']
  exact aux_sum_pow_uniform _ _ _ hcount

theorem aux_listed_corrSet_neg_of_count (t : ℕ) (ht : 0 < t)
    (hcount : ∀ e : ℕ, e < 5 →
      (((Finset.univ : Finset (Fin 5)) ×ˢ Finset.range (25 - t)).filter
        (fun p => (listedSeq p.1.val (p.2 + t) - listedSeq p.1.val p.2).val % 5 = e)).card
        = 25 - t) :
    corrSet (fun n : Fin 5 => listedSeq n.val) (fun n : Fin 5 => listedSeq n.val) 25 (-(t : ℤ)) = 0 := by
  have ht_neg : ¬ (0 : ℤ) ≤ -(t : ℤ) := by omega
  simp only [corrSet, corr, ht_neg, if_false, neg_neg, Int.toNat_natCast]
  rw [← Finset.sum_product']
  exact aux_sum_pow_uniform _ _ _ hcount

theorem aux_listed_corrSet_pos (t : ℕ) (ht0 : 0 < t) (ht25 : t < 25) :
    corrSet (fun n : Fin 5 => listedSeq n.val) (fun n : Fin 5 => listedSeq n.val) 25 (t : ℤ) = 0 := by
  apply aux_listed_corrSet_pos_of_count
  interval_cases t <;> decide

theorem aux_listed_corrSet_neg (t : ℕ) (ht0 : 0 < t) (ht25 : t < 25) :
    corrSet (fun n : Fin 5 => listedSeq n.val) (fun n : Fin 5 => listedSeq n.val) 25 (-(t : ℤ)) = 0 := by
  apply aux_listed_corrSet_neg_of_count t ht0
  interval_cases t <;> decide

/-- The constant-zero family used for the smallest instances below. -/
def zeroFam (_M q : ℕ) : ℕ → ℕ → ℕ → ZMod q := fun _ _ _ => 0

theorem prove_claim_4 : claim_4 := by
  unfold claim_4
  decide

theorem prove_claim_11 : claim_11 := by
  intro q m v hq hm hv
  have h1 : q ^ m = q ^ (m - v) * q ^ v := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, Nat.mul_div_cancel_left _ (Nat.pow_pos (show 0 < q by omega)), pow_succ']

theorem refute_claim_7 : ¬claim_7 := by
  intro h
  have h5 := h 0 (by norm_num) 5 (by norm_num)
  have hne : ¬(listedSeq 0 5 = cssSeqExample (0 + 1) 5) := by decide
  exact hne h5

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  have hccc : IsCCC (fun a b : Fin 1 => zeroFam 1 2 a.val b.val) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp [corrSet, corr, corrPos, zeroFam]
    · intro i τ hτ hlt
      have h0 : τ = 0 := by omega
      exact absurd h0 hτ
    · intro i j hij τ hlt
      exact absurd (Subsingleton.elim i j) hij
  have hmo := h 2 1 1 1 (by norm_num) (by norm_num) (zeroFam 1 2) (zeroFam 1 2) hccc hccc
  obtain ⟨-, hauto, -⟩ := hmo
  have h1 := hauto ⟨0, by norm_num⟩ 1 (by norm_num) (by norm_num)
  simp [corrSet, corr, corrPos, mosccSeq, concatSeq, zeroFam, Fin.sum_univ_two] at h1

theorem prove_claim_8 : claim_8 := by
  unfold claim_8 IsCSS
  intro τ hτ
  by_cases hpos : 0 < τ
  · have ht0 : 0 < τ.toNat := by
      rw [aux_toNat_eq_natAbs_of_nonneg (le_of_lt hpos)]
      exact Int.natAbs_pos.mpr hτ
    by_cases hlt : τ.toNat < 25
    · rw [← Int.toNat_of_nonneg (le_of_lt hpos)]
      exact aux_listed_corrSet_pos _ ht0 hlt
    · push_neg at hlt
      apply aux_corrSet_eq_zero_of_le_natAbs
      rw [← aux_toNat_eq_natAbs_of_nonneg (le_of_lt hpos)]
      exact hlt
  · have hneg : τ < 0 := by omega
    have ht0 : 0 < τ.natAbs := Int.natAbs_pos.mpr hτ
    by_cases hlt : τ.natAbs < 25
    · have hτeq : τ = -(τ.natAbs : ℤ) := by
        have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        linarith
      rw [hτeq]
      exact aux_listed_corrSet_neg _ ht0 hlt
    · push_neg at hlt
      apply aux_corrSet_eq_zero_of_le_natAbs
      exact hlt

theorem prove_claim_13 : claim_13 := by
  unfold claim_13
  decide


theorem aux_digitZ_zero {q k : ℕ} : digitZ q k 0 = 0 := by
  simp [digitZ, digit]

theorem aux_digit_eq_of_low {q K k i t : ℕ} (hk : k < K) (hi : i < q ^ K) :
    digit q k (i + t * q ^ K) = digit q k i := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le k) hk
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hK)] at hi
      exact (Nat.not_lt_zero i hi).elim
    · exact h
  unfold digit
  have hKk : q ^ K = q ^ k * q ^ (K - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hdiv : (i + t * q ^ K) / q ^ k = i / q ^ k + t * q ^ (K - k) := by
    have heq : t * q ^ K = q ^ k * (t * q ^ (K - k)) := by rw [hKk]; ring
    rw [heq, Nat.add_mul_div_left _ _ (pow_pos hq k)]
  have hmod : t * q ^ (K - k) % q = 0 := by
    obtain ⟨K', hK'⟩ : ∃ K', K - k = K' + 1 := ⟨K - k - 1, by omega⟩
    rw [hK', pow_succ]
    have heq : t * (q ^ K' * q) = (t * q ^ K') * q := by ring
    rw [heq, Nat.mul_mod_left]
  rw [hdiv, Nat.add_mod, hmod, add_zero, Nat.mod_mod]

theorem aux_digit_eq_of_high {q K k i t : ℕ} (hq : 0 < q) (hk : K ≤ k) (hi : i < q ^ K) :
    digit q k (i + t * q ^ K) = digit q k (t * q ^ K) := by
  unfold digit
  congr 1
  have hQpos : 0 < q ^ K := pow_pos hq K
  have hdpos : 0 < q ^ k := pow_pos hq k
  have hQdvd : q ^ K ∣ q ^ k := pow_dvd_pow q hk
  have hQle : q ^ K ≤ q ^ k := Nat.pow_le_pow_right hq hk
  have hkk : q ^ k = q ^ K * q ^ (k - K) := by
    rw [← pow_add]
    congr 1
    omega
  have hrem_dvd : q ^ K ∣ (t * q ^ K) % q ^ k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd _ hQdvd, Nat.mul_mod_left]
  obtain ⟨s, hs⟩ := hrem_dvd
  have hslt : s < q ^ (k - K) := by
    have hrlt : (t * q ^ K) % q ^ k < q ^ k := Nat.mod_lt _ hdpos
    rw [hs, hkk] at hrlt
    exact lt_of_mul_lt_mul_left hrlt (Nat.zero_le _)
  have hrem_le : (t * q ^ K) % q ^ k ≤ q ^ k - q ^ K := by
    have hsle : s ≤ q ^ (k - K) - 1 := by omega
    calc (t * q ^ K) % q ^ k = q ^ K * s := hs
      _ ≤ q ^ K * (q ^ (k - K) - 1) := Nat.mul_le_mul (le_refl _) hsle
      _ = q ^ k - q ^ K := by rw [Nat.mul_sub_left_distrib, mul_one, ← hkk]
  have hrem : (t * q ^ K) % q ^ k + i < q ^ k := by omega
  have hdiv : (i + t * q ^ K) / q ^ k = (t * q ^ K) / q ^ k := by
    conv_lhs => rw [← Nat.mod_add_div (t * q ^ K) (q ^ k)]
    rw [show i + ((t * q ^ K) % q ^ k + q ^ k * ((t * q ^ K) / q ^ k))
        = ((t * q ^ K) % q ^ k + i) + q ^ k * ((t * q ^ K) / q ^ k) from by ring,
      Nat.add_mul_div_left _ _ hdpos, Nat.div_eq_of_lt hrem, zero_add]
  exact hdiv


theorem aux_digitZ_of_low {q K k i t : ℕ} (hk : k < K) (hi : i < q ^ K) :
    digitZ q k (i + t * q ^ K) = digitZ q k i := by
  unfold digitZ
  rw [aux_digit_eq_of_low hk hi]

theorem aux_digitZ_of_high {q K k i t : ℕ} (hq : 0 < q) (hk : K ≤ k) (hi : i < q ^ K) :
    digitZ q k (i + t * q ^ K) = digitZ q k (t * q ^ K) := by
  unfold digitZ
  rw [aux_digit_eq_of_high hq hk hi]

theorem aux_digitZ_eq_zero_of_ge {q K k i : ℕ} (hq : 0 < q) (hk : K ≤ k) (hi : i < q ^ K) :
    digitZ q k i = 0 := by
  unfold digitZ digit
  have hlt : i < q ^ k := lt_of_lt_of_le hi (Nat.pow_le_pow_right hq hk)
  rw [Nat.div_eq_of_lt hlt]
  simp

theorem aux_digitZ_shift_eq_zero_of_lt {q K k t : ℕ} (hq : 0 < q) (hk : k < K) :
    digitZ q k (t * q ^ K) = 0 := by
  have h := aux_digitZ_of_low (q := q) (K := K) (k := k) (i := 0) (t := t) hk (pow_pos hq K)
  simpa [aux_digitZ_zero] using h

theorem aux_digitZ_term_diff {q K t i : ℕ} (hq : 0 < q) (hi : i < q ^ K) (A : ZMod q) (j : ℕ) :
    A * digitZ q j (i + t * q ^ K) =
      A * digitZ q j i + (A * digitZ q j (t * q ^ K) - A * digitZ q j 0) := by
  rcases lt_or_ge j K with hj | hj
  · rw [aux_digitZ_of_low hj hi, aux_digitZ_shift_eq_zero_of_lt hq hj, aux_digitZ_zero]
    simp
  · rw [aux_digitZ_of_high hq hj hi, aux_digitZ_eq_zero_of_ge hq hj hi, aux_digitZ_zero]
    simp

theorem aux_crossSum_shift {q m v : ℕ} {π : ℕ → ℕ}
    (hπ : ∀ k, k < m - v → π k < m - v) {t i : ℕ} (hi : i < q ^ (m - v)) :
    crossSum π (digitVec q (i + t * q ^ (m - v))) (m - v) =
      crossSum π (digitVec q i) (m - v) := by
  unfold crossSum
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  have hk1 : π k < m - v := hπ k (by omega)
  have hk2 : π (k + 1) < m - v := hπ (k + 1) (by omega)
  simp only [digitVec]
  rw [aux_digitZ_of_low hk1 hi, aux_digitZ_of_low hk2 hi]

theorem aux_crossSum_shift_eq_zero {q m v : ℕ} {π : ℕ → ℕ}
    (hπ : ∀ k, k < m - v → π k < m - v) (hq : 0 < q) (t : ℕ) :
    crossSum π (digitVec q (t * q ^ (m - v))) (m - v) =
      crossSum π (digitVec q 0) (m - v) := by
  unfold crossSum
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  have hk1 : π k < m - v := hπ k (by omega)
  have hk2 : π (k + 1) < m - v := hπ (k + 1) (by omega)
  simp only [digitVec]
  rw [aux_digitZ_shift_eq_zero_of_lt hq hk1, aux_digitZ_shift_eq_zero_of_lt hq hk2,
    aux_digitZ_zero, aux_digitZ_zero]

theorem aux_uniSum_shift {q m K : ℕ} (hq : 0 < q) (c : ℕ → ℕ → ZMod q) {t i : ℕ}
    (hi : i < q ^ K) :
    uniSum c (digitVec q (i + t * q ^ K)) m =
      uniSum c (digitVec q i) m +
        (uniSum c (digitVec q (t * q ^ K)) m - uniSum c (digitVec q 0) m) := by
  have hterm : ∀ l k : ℕ,
      c l k * (digitZ q k (i + t * q ^ K)) ^ (l + 1) =
        c l k * (digitZ q k i) ^ (l + 1) +
          (c l k * (digitZ q k (t * q ^ K)) ^ (l + 1) - c l k * (digitZ q k 0) ^ (l + 1)) := by
    intro l k
    have hz : (0 : ZMod q) ^ (l + 1) = 0 := zero_pow (by omega)
    rcases lt_or_ge k K with hk | hk
    · rw [aux_digitZ_of_low hk hi, aux_digitZ_shift_eq_zero_of_lt hq hk, aux_digitZ_zero, hz]
      simp
    · rw [aux_digitZ_of_high hq hk hi, aux_digitZ_eq_zero_of_ge hq hk hi, aux_digitZ_zero, hz]
      simp
  calc uniSum c (digitVec q (i + t * q ^ K)) m
      = ∑ l ∈ Finset.range (q - 1), ∑ k ∈ Finset.range m,
          (c l k * (digitZ q k i) ^ (l + 1) +
            (c l k * (digitZ q k (t * q ^ K)) ^ (l + 1) -
              c l k * (digitZ q k 0) ^ (l + 1))) := by
        unfold uniSum
        simp only [digitVec]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro k _
        exact hterm l k
    _ = uniSum c (digitVec q i) m +
          (uniSum c (digitVec q (t * q ^ K)) m - uniSum c (digitVec q 0) m) := by
        simp only [digitVec, uniSum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem aux_tailSum_diff {q K v p : ℕ} (hq : 0 < q) {t i : ℕ} (hi : i < q ^ K) :
    (∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) (i + t * q ^ K)) =
      (∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) i) +
        ((∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) (t * q ^ K)) -
          (∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) 0)) := by
  calc (∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) (i + t * q ^ K))
      = ∑ k ∈ Finset.range v, ((digit q (k + 1) p : ZMod q) * digitZ q (K + k) i +
          ((digit q (k + 1) p : ZMod q) * digitZ q (K + k) (t * q ^ K) -
            (digit q (k + 1) p : ZMod q) * digitZ q (K + k) 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact aux_digitZ_term_diff hq hi _ _
    _ = (∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) i) +
          ((∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) (t * q ^ K)) -
            (∑ k ∈ Finset.range v, (digit q (k + 1) p : ZMod q) * digitZ q (K + k) 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem aux_zccsSeq_shift {q m v : ℕ} (hq : 0 < q) {π : ℕ → ℕ}
    (hπ : ∀ k, k < m - v → π k < m - v)
    (α β : ZMod q) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q) (p n t i : ℕ)
    (hi : i < q ^ (m - v)) :
    zccsSeq α β π c c0 m v p n (i + t * q ^ (m - v)) =
      zccsSeq α β π c c0 m v p n i +
        (zccsSeq α β π c c0 m v p n (t * q ^ (m - v)) - zccsSeq α β π c c0 m v p n 0) := by
  have hcross := aux_crossSum_shift (t := t) hπ hi
  have hcross0 := aux_crossSum_shift_eq_zero hπ hq t
  have huni := aux_uniSum_shift (m := m) hq c (t := t) (K := m - v) hi
  have htail := aux_tailSum_diff (q := q) (K := m - v) (v := v) (p := p) (t := t) hq hi
  have hπ0 := aux_digitZ_term_diff (t := t) (i := i) (K := m - v) hq hi (n : ZMod q) (π 0)
  have hπlast := aux_digitZ_term_diff (t := t) (i := i) (K := m - v) hq hi
    (digit q 0 p : ZMod q) (π (m - v - 1))
  unfold zccsSeq zccsVal
  unfold crossSum at hcross hcross0
  rw [hcross, hcross0, huni, htail, hπ0, hπlast]
  ring

theorem prove_claim_10 : claim_10 := by
  intro q m v hq π hπ α β c c0 r t
  constructor
  · intro n b _hb
    refine ⟨zccsSeq α β π c c0 m v r n (b * q ^ (m - v)) - zccsSeq α β π c c0 m v r n 0, ?_⟩
    intro i hi
    exact aux_zccsSeq_shift (by omega) hπ α β c c0 r n b i hi
  · intro n b _hb
    refine ⟨zccsSeq α β π c c0 m v t n (b * q ^ (m - v)) - zccsSeq α β π c c0 m v t n 0, ?_⟩
    intro i hi
    exact aux_zccsSeq_shift (by omega) hπ α β c c0 t n b i hi

theorem aux_xi_pow {q : ℕ} (hq : q ≠ 0) : (xi q) ^ q = 1 := by
  unfold xi
  rw [← Complex.exp_nat_mul]
  have hq0 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq
  have heq : ((q : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((q : ℕ) : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
  rw [heq, Complex.exp_two_pi_mul_I]

theorem aux_star_xi {q : ℕ} (hq : q ≠ 0) : star (xi q) = (xi q) ^ (q - 1) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
  have hstar : star (xi q)
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) := by
    unfold xi
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  have hpow : (xi q) ^ (q - 1)
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) := by
    unfold xi
    rw [← Complex.exp_nat_mul]
    have h1 : (((q - 1 : ℕ)) : ℂ) = (q : ℂ) - 1 := by
      rw [Nat.cast_sub hq1]; simp
    have heq : (((q - 1 : ℕ)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
        = -(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I := by
      have hq0 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq
      rw [h1]; field_simp; ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hstar, hpow]

theorem aux_star_xi_pow_val {q : ℕ} (hq : 0 < q) (x : ZMod q) :
    star ((xi q) ^ x.val) = (xi q) ^ (-x).val := by
  haveI : NeZero q := ⟨by omega⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hlt : x.val < q := ZMod.val_lt x
    have hpow : (xi q) ^ q = 1 := aux_xi_pow (by omega)
    have hmul1 : (xi q) ^ (q - 1) * (xi q) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hq]; exact hpow
    have hstarinv : (xi q) ^ (q - 1) = (xi q)⁻¹ := eq_inv_of_mul_eq_one_left hmul1
    have hmul2 : (xi q) ^ (q - x.val) * (xi q) ^ x.val = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]; exact hpow
    have h2 : (xi q) ^ (q - x.val) = ((xi q) ^ x.val)⁻¹ := eq_inv_of_mul_eq_one_left hmul2
    rw [ZMod.neg_val, if_neg hx]
    rw [star_pow, aux_star_xi (by omega), hstarinv, inv_pow, h2]

theorem aux_star_xi_pow_val_all {q : ℕ} (x : ZMod q) :
    star ((xi q) ^ x.val) = (xi q) ^ (-x).val := by
  by_cases hq : q = 0
  · subst hq
    have hxi : xi 0 = 1 := by simp [xi]
    simp [hxi]
  · exact aux_star_xi_pow_val (Nat.pos_of_ne_zero hq) x

theorem prove_claim_1 : claim_1 := by
  intro q L a b τ
  by_cases hτ : 0 ≤ τ
  · by_cases hτ0 : τ = 0
    · subst hτ0
      unfold corr corrPos
      simp only [neg_zero, Int.toNat_zero]
      rw [if_pos le_rfl, if_pos le_rfl, star_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := (aux_star_xi_pow_val_all (q := q) (a i - b (i + 0))).symm
      rw [neg_sub] at h
      simpa using h
    · have hτpos : 0 < τ := by omega
      have hneg : ¬ (0 : ℤ) ≤ -τ := by omega
      unfold corr corrPos
      rw [if_pos hτ, if_neg hneg]
      simp only [neg_neg]
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := (aux_star_xi_pow_val_all (q := q) (a i - b (i + τ.toNat))).symm
      rw [neg_sub] at h
      exact h
  · have hτneg : τ < 0 := by omega
    have hpos : (0 : ℤ) ≤ -τ := by omega
    unfold corr corrPos
    rw [if_pos hpos, if_neg hτ]
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := (aux_star_xi_pow_val_all (q := q) (a (i + (-τ).toNat) - b i)).symm
    rw [neg_sub] at h
    exact h

theorem aux_sum_range_two_mul (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), f i)
      = (∑ j ∈ Finset.range n, f (2 * j)) + (∑ j ∈ Finset.range n, f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ,
      show 2 * n + 1 = (2 * n) + 1 by ring, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    ring

theorem aux_interleaveSeq_two_mul {q : ℕ} (a b : ℕ → ZMod q) (j : ℕ) :
    interleaveSeq a b (2 * j) = a j := by
  unfold interleaveSeq
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  rw [if_pos h1, h2]

theorem aux_interleaveSeq_two_mul_add_one {q : ℕ} (a b : ℕ → ZMod q) (j : ℕ) :
    interleaveSeq a b (2 * j + 1) = b j := by
  unfold interleaveSeq
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [if_neg h1, h2]

theorem aux_corrPos_interleave_even {q : ℕ} (a b c d : ℕ → ZMod q) (L s : ℕ) :
    corrPos (interleaveSeq a b) (interleaveSeq c d) (2 * L) (2 * s)
      = corrPos a c L s + corrPos b d L s := by
  unfold corrPos
  have hr : 2 * L - 2 * s = 2 * (L - s) := by omega
  rw [hr, aux_sum_range_two_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : 2 * j + 2 * s = 2 * (j + s) := by ring
    rw [h1, aux_interleaveSeq_two_mul, aux_interleaveSeq_two_mul]
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : (2 * j + 1) + 2 * s = 2 * (j + s) + 1 := by ring
    rw [h1, aux_interleaveSeq_two_mul_add_one, aux_interleaveSeq_two_mul_add_one]

theorem aux_corr_neg_interleave_even {q : ℕ} (a b c d : ℕ → ZMod q) (L s : ℕ) :
    (∑ i ∈ Finset.range (2 * L - 2 * s),
        (xi q) ^ ((interleaveSeq a b (i + 2 * s) - interleaveSeq c d i).val))
      = (∑ i ∈ Finset.range (L - s), (xi q) ^ ((a (i + s) - c i).val))
        + (∑ i ∈ Finset.range (L - s), (xi q) ^ ((b (i + s) - d i).val)) := by
  have hr : 2 * L - 2 * s = 2 * (L - s) := by omega
  rw [hr, aux_sum_range_two_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : 2 * j + 2 * s = 2 * (j + s) := by ring
    rw [h1, aux_interleaveSeq_two_mul, aux_interleaveSeq_two_mul]
  · apply Finset.sum_congr rfl
    intro j _
    have h1 : (2 * j + 1) + 2 * s = 2 * (j + s) + 1 := by ring
    rw [h1, aux_interleaveSeq_two_mul_add_one, aux_interleaveSeq_two_mul_add_one]

theorem aux_corr_interleave_even {q : ℕ} (a b c d : ℕ → ZMod q) (L : ℕ) (u : ℤ) :
    corr (interleaveSeq a b) (interleaveSeq c d) (2 * L) (2 * u)
      = corr a c L u + corr b d L u := by
  by_cases hu : 0 ≤ u
  · have h2u : (0 : ℤ) ≤ 2 * u := by omega
    have ht : (2 * u).toNat = 2 * u.toNat := by
      have h1 := aux_toNat_eq_natAbs_of_nonneg h2u
      have h2 := aux_toNat_eq_natAbs_of_nonneg hu
      rw [h1, h2, Int.natAbs_mul]; rfl
    simp only [corr, if_pos h2u, if_pos hu, ht]
    exact aux_corrPos_interleave_even a b c d L u.toNat
  · have h2u : ¬ (0 : ℤ) ≤ 2 * u := by omega
    have ht : (-(2 * u)).toNat = 2 * (-u).toNat := by
      have h1 := aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ 2 * (-u) by omega)
      have h2 := aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ -u by omega)
      rw [show -(2 * u) = 2 * (-u) by ring, h1, h2, Int.natAbs_mul]; rfl
    simp only [corr, if_neg h2u, if_neg hu, ht]
    exact aux_corr_neg_interleave_even a b c d L (-u).toNat

theorem aux_corrSet_escss_even {q n L : ℕ} (S : ℕ → ℕ → ℕ → ZMod q) (m₁ m₂ u : ℕ) (uτ : ℤ) :
    corrSet (fun k : Fin n => escssSeq S m₁ k.val)
        (fun k : Fin n => escssSeq S m₂ k.val) (2 * L) (2 * uτ)
      = corrSet (fun j : Fin (2 * n) => S m₁ j.val) (fun j : Fin (2 * n) => S m₂ j.val) L uτ := by
  unfold corrSet
  rw [Fin.sum_univ_eq_sum_range (fun j => corr (S m₁ j) (S m₂ j) L uτ) (2 * n),
    Fin.sum_univ_eq_sum_range (fun k => corr (escssSeq S m₁ k) (escssSeq S m₂ k) (2 * L) (2 * uτ)) n,
    aux_sum_range_two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold escssSeq
  exact aux_corr_interleave_even (S m₁ (2 * k)) (S m₁ (2 * k + 1)) (S m₂ (2 * k)) (S m₂ (2 * k + 1)) L uτ

theorem prove_claim_15 : claim_15 := by
  intro q M L hM S hccc m₁ m₂ hm₁₂ τ hτeven
  obtain ⟨n, hn⟩ := hM
  subst hn
  obtain ⟨u, hu⟩ := hτeven
  have hτ2 : τ = 2 * u := by rw [hu]; ring
  have hdiv : (n + n) / 2 = n := by omega
  rw [hdiv, hτ2, aux_corrSet_escss_even S m₁.val m₂.val n u]
  have h2n : (2 * n) = n + n := by ring
  rw [h2n]
  obtain ⟨-, -, hcross⟩ := hccc
  by_cases hu0 : u = 0
  · subst hu0
    by_cases hL : L = 0
    · subst hL
      simp [corrSet, corr, corrPos]
    · have hLpos : 0 < L := Nat.pos_of_ne_zero hL
      exact hcross m₁ m₂ hm₁₂ 0 (by simp [hLpos])
  · by_cases hlt : u.natAbs < L
    · exact hcross m₁ m₂ hm₁₂ u hlt
    · push_neg at hlt
      exact aux_corrSet_eq_zero_of_le_natAbs _ _ _ hlt

theorem prove_claim_18 : claim_18 := by
  intro q M L hM S hccc m
  obtain ⟨n, hn⟩ := hM
  subst hn
  unfold IsESCSS
  intro τ hτ hτeven
  obtain ⟨u, hu⟩ := hτeven
  have hu0 : u ≠ 0 := by
    intro hu0
    apply hτ
    rw [hu, hu0]
    norm_num
  have hτ2 : τ = 2 * u := by rw [hu]; ring
  have hdiv : (n + n) / 2 = n := by omega
  rw [hdiv, hτ2, aux_corrSet_escss_even S m.val m.val n u]
  have h2n : (2 * n) = n + n := by ring
  rw [h2n]
  obtain ⟨-, haut, -⟩ := hccc
  by_cases hlt : u.natAbs < L
  · exact haut m u hu0 hlt
  · push_neg at hlt
    exact aux_corrSet_eq_zero_of_le_natAbs _ _ _ hlt

/-- Example ex-zccs: the table family itself is a (9,3,27,9)-ZCCS. -/
def claim_20 : Prop :=
  IsZCCS (fun s : Fin 9 => fun n : Fin 3 => tableSeq s.val n.val) 27 9

theorem aux_xi3_im : (xi 3).im = Real.sin (2 * Real.pi / 3) := by
  unfold xi
  rw [show (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ))
      = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

theorem aux_xi3_ne_one : xi 3 ≠ 1 := by
  intro h
  have him : (xi 3).im = 0 := by rw [h]; rfl
  rw [aux_xi3_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hp := Real.pi_pos; linarith
  linarith

theorem aux_xi3_geom : (∑ e ∈ Finset.range 3, (xi 3) ^ e) = 0 := by
  have h := geom_sum_mul (xi 3) 3
  rw [aux_xi_pow (by norm_num : (3 : ℕ) ≠ 0), sub_self] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact absurd (eq_of_sub_eq_zero h1) aux_xi3_ne_one

theorem aux_sum_pow_uniform3 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ)
    (hcount : ∀ e : ℕ, e < 3 → (s.filter (fun i => f i % 3 = e)).card = c) :
    ∑ i ∈ s, (xi 3) ^ (f i) = 0 := by
  have hpow : (xi 3) ^ 3 = 1 := aux_xi_pow (by norm_num)
  have hterm : ∀ i, (xi 3) ^ (f i) = (xi 3) ^ (f i % 3) := by
    intro i
    conv_lhs => rw [← Nat.div_add_mod (f i) 3]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  have hinner : ∀ e ∈ Finset.range 3,
      (∑ i ∈ s.filter (fun i => f i % 3 = e), (xi 3) ^ (f i % 3)) = (c : ℂ) * (xi 3) ^ e := by
    intro e he
    have h1 : (∑ i ∈ s.filter (fun i => f i % 3 = e), (xi 3) ^ (f i % 3))
        = ∑ _i ∈ s.filter (fun i => f i % 3 = e), (xi 3) ^ e := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2]
    rw [h1, Finset.sum_const, hcount e (Finset.mem_range.mp he), nsmul_eq_mul]
  calc ∑ i ∈ s, (xi 3) ^ (f i) = ∑ i ∈ s, (xi 3) ^ (f i % 3) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ e ∈ Finset.range 3, ∑ i ∈ s.filter (fun i => f i % 3 = e), (xi 3) ^ (f i % 3) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) _).symm
    _ = ∑ e ∈ Finset.range 3, (c : ℂ) * (xi 3) ^ e := Finset.sum_congr rfl hinner
    _ = (c : ℂ) * ∑ e ∈ Finset.range 3, (xi 3) ^ e :=
        (Finset.mul_sum (Finset.range 3) (fun e => (xi 3) ^ e) (c : ℂ)).symm
    _ = 0 := by rw [aux_xi3_geom, mul_zero]

theorem aux_table_corrSet_pos_of_count (s1 s2 : Fin 9) (t : ℕ)
    (hcount : ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - t)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + t)).val % 3 = e)).card
        = 27 - t) :
    corrSet (fun n : Fin 3 => tableSeq s1.val n.val)
      (fun n : Fin 3 => tableSeq s2.val n.val) 27 (t : ℤ) = 0 := by
  have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
  simp only [corrSet, corr, corrPos, Int.toNat_natCast, ht_nonneg, if_true]
  rw [← Finset.sum_product']
  exact aux_sum_pow_uniform3 _ _ _ hcount

theorem aux_table_corrSet_neg_of_count (s1 s2 : Fin 9) (t : ℕ) (ht : 0 < t)
    (hcount : ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - t)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + t) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - t) :
    corrSet (fun n : Fin 3 => tableSeq s1.val n.val)
      (fun n : Fin 3 => tableSeq s2.val n.val) 27 (-(t : ℤ)) = 0 := by
  have ht_neg : ¬ (0 : ℤ) ≤ -(t : ℤ) := by omega
  simp only [corrSet, corr, ht_neg, if_false, neg_neg, Int.toNat_natCast]
  rw [← Finset.sum_product']
  exact aux_sum_pow_uniform3 _ _ _ hcount

theorem aux_table_count_pos_t0 : ∀ (s1 s2 : Fin 9), (0 < 0 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 0)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 0)).val % 3 = e)).card
        = 27 - 0 := by decide

theorem aux_table_count_pos_t1 : ∀ (s1 s2 : Fin 9), (0 < 1 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 1)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 1)).val % 3 = e)).card
        = 27 - 1 := by decide

theorem aux_table_count_pos_t2 : ∀ (s1 s2 : Fin 9), (0 < 2 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 2)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 2)).val % 3 = e)).card
        = 27 - 2 := by decide

theorem aux_table_count_pos_t3 : ∀ (s1 s2 : Fin 9), (0 < 3 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 3)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 3)).val % 3 = e)).card
        = 27 - 3 := by decide

theorem aux_table_count_pos_t4 : ∀ (s1 s2 : Fin 9), (0 < 4 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 4)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 4)).val % 3 = e)).card
        = 27 - 4 := by decide

theorem aux_table_count_pos_t5 : ∀ (s1 s2 : Fin 9), (0 < 5 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 5)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 5)).val % 3 = e)).card
        = 27 - 5 := by decide

theorem aux_table_count_pos_t6 : ∀ (s1 s2 : Fin 9), (0 < 6 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 6)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 6)).val % 3 = e)).card
        = 27 - 6 := by decide

theorem aux_table_count_pos_t7 : ∀ (s1 s2 : Fin 9), (0 < 7 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 7)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 7)).val % 3 = e)).card
        = 27 - 7 := by decide

theorem aux_table_count_pos_t8 : ∀ (s1 s2 : Fin 9), (0 < 8 ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 8)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + 8)).val % 3 = e)).card
        = 27 - 8 := by decide

theorem aux_table_count_pos : ∀ (s1 s2 : Fin 9) (t : ℕ), t < 9 → (0 < t ∨ s1 ≠ s2) →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - t)).filter
        (fun p => (tableSeq s1.val p.1.val p.2 - tableSeq s2.val p.1.val (p.2 + t)).val % 3 = e)).card
        = 27 - t := by
  intro s1 s2 t ht9 hcond e he
  interval_cases t
  · exact aux_table_count_pos_t0 s1 s2 hcond e he
  · exact aux_table_count_pos_t1 s1 s2 hcond e he
  · exact aux_table_count_pos_t2 s1 s2 hcond e he
  · exact aux_table_count_pos_t3 s1 s2 hcond e he
  · exact aux_table_count_pos_t4 s1 s2 hcond e he
  · exact aux_table_count_pos_t5 s1 s2 hcond e he
  · exact aux_table_count_pos_t6 s1 s2 hcond e he
  · exact aux_table_count_pos_t7 s1 s2 hcond e he
  · exact aux_table_count_pos_t8 s1 s2 hcond e he

theorem aux_table_count_neg_t1 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 1)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 1) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 1 := by decide

theorem aux_table_count_neg_t2 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 2)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 2) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 2 := by decide

theorem aux_table_count_neg_t3 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 3)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 3) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 3 := by decide

theorem aux_table_count_neg_t4 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 4)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 4) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 4 := by decide

theorem aux_table_count_neg_t5 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 5)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 5) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 5 := by decide

theorem aux_table_count_neg_t6 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 6)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 6) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 6 := by decide

theorem aux_table_count_neg_t7 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 7)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 7) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 7 := by decide

theorem aux_table_count_neg_t8 : ∀ (s1 s2 : Fin 9),
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - 8)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + 8) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - 8 := by decide

theorem aux_table_count_neg : ∀ (s1 s2 : Fin 9) (t : ℕ), t < 9 → 0 < t →
    ∀ e : ℕ, e < 3 →
      (((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (27 - t)).filter
        (fun p => (tableSeq s1.val p.1.val (p.2 + t) - tableSeq s2.val p.1.val p.2).val % 3 = e)).card
        = 27 - t := by
  intro s1 s2 t ht9 ht0 e he
  interval_cases t
  · exact aux_table_count_neg_t1 s1 s2 e he
  · exact aux_table_count_neg_t2 s1 s2 e he
  · exact aux_table_count_neg_t3 s1 s2 e he
  · exact aux_table_count_neg_t4 s1 s2 e he
  · exact aux_table_count_neg_t5 s1 s2 e he
  · exact aux_table_count_neg_t6 s1 s2 e he
  · exact aux_table_count_neg_t7 s1 s2 e he
  · exact aux_table_count_neg_t8 s1 s2 e he

theorem prove_claim_20 : claim_20 := by
  unfold claim_20 IsZCCS
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp [corrSet, corr, corrPos]
    norm_num
  · intro s τ hτ hlt
    by_cases hpos : 0 < τ
    · have ht0 : 0 < τ.toNat := by
        rw [aux_toNat_eq_natAbs_of_nonneg (le_of_lt hpos)]
        exact Int.natAbs_pos.mpr hτ
      have ht9 : τ.toNat < 9 := by
        rw [aux_toNat_eq_natAbs_of_nonneg (le_of_lt hpos)]
        exact hlt
      rw [← Int.toNat_of_nonneg (le_of_lt hpos)]
      exact aux_table_corrSet_pos_of_count s s τ.toNat
        (aux_table_count_pos s s τ.toNat ht9 (Or.inl ht0))
    · have hneg : τ < 0 := by omega
      have ht0 : 0 < τ.natAbs := Int.natAbs_pos.mpr hτ
      have hτeq : τ = -(τ.natAbs : ℤ) := by
        have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        linarith
      rw [hτeq]
      exact aux_table_corrSet_neg_of_count s s τ.natAbs ht0
        (aux_table_count_neg s s τ.natAbs hlt ht0)
  · intro s1 s2 hne τ hlt
    by_cases hpos : 0 ≤ τ
    · have ht9 : τ.toNat < 9 := by
        rw [aux_toNat_eq_natAbs_of_nonneg hpos]
        exact hlt
      have hτeq : τ = (τ.toNat : ℤ) := (Int.toNat_of_nonneg hpos).symm
      rw [hτeq]
      exact aux_table_corrSet_pos_of_count s1 s2 τ.toNat
        (aux_table_count_pos s1 s2 τ.toNat ht9 (Or.inr hne))
    · have hneg : τ < 0 := by omega
      have ht0 : 0 < τ.natAbs := Int.natAbs_pos.mpr (by omega)
      have hτeq : τ = -(τ.natAbs : ℤ) := by
        have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        linarith
      rw [hτeq]
      exact aux_table_corrSet_neg_of_count s1 s2 τ.natAbs ht0
        (aux_table_count_neg s1 s2 τ.natAbs hlt ht0)

theorem aux_gen_corrSet_pos_of_count (t : ℕ)
    (hcount : ∀ e : ℕ, e < 5 →
      (((Finset.univ : Finset (Fin 5)) ×ˢ Finset.range (25 - t)).filter
        (fun p => (cssSeqExample p.1.val p.2 - cssSeqExample p.1.val (p.2 + t)).val % 5 = e)).card
        = 25 - t) :
    corrSet (fun n : Fin 5 => cssSeqExample n.val)
      (fun n : Fin 5 => cssSeqExample n.val) 25 (t : ℤ) = 0 := by
  have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
  simp only [corrSet, corr, corrPos, Int.toNat_natCast, ht_nonneg, if_true]
  rw [← Finset.sum_product']
  exact aux_sum_pow_uniform _ _ _ hcount

theorem aux_gen_corrSet_neg_of_count (t : ℕ) (ht : 0 < t)
    (hcount : ∀ e : ℕ, e < 5 →
      (((Finset.univ : Finset (Fin 5)) ×ˢ Finset.range (25 - t)).filter
        (fun p => (cssSeqExample p.1.val (p.2 + t) - cssSeqExample p.1.val p.2).val % 5 = e)).card
        = 25 - t) :
    corrSet (fun n : Fin 5 => cssSeqExample n.val)
      (fun n : Fin 5 => cssSeqExample n.val) 25 (-(t : ℤ)) = 0 := by
  have ht_neg : ¬ (0 : ℤ) ≤ -(t : ℤ) := by omega
  simp only [corrSet, corr, ht_neg, if_false, neg_neg, Int.toNat_natCast]
  rw [← Finset.sum_product']
  exact aux_sum_pow_uniform _ _ _ hcount

theorem aux_gen_corrSet_pos (t : ℕ) (ht0 : 0 < t) (ht25 : t < 25) :
    corrSet (fun n : Fin 5 => cssSeqExample n.val)
      (fun n : Fin 5 => cssSeqExample n.val) 25 (t : ℤ) = 0 := by
  apply aux_gen_corrSet_pos_of_count
  interval_cases t <;> decide

theorem aux_gen_corrSet_neg (t : ℕ) (ht0 : 0 < t) (ht25 : t < 25) :
    corrSet (fun n : Fin 5 => cssSeqExample n.val)
      (fun n : Fin 5 => cssSeqExample n.val) 25 (-(t : ℤ)) = 0 := by
  apply aux_gen_corrSet_neg_of_count t ht0
  interval_cases t <;> decide

theorem refute_claim_9 : ¬claim_9 := by
  intro h
  have hperm : IsPermRange (fun _ => 5) (2 - 2) := by
    exact ⟨fun k hk => absurd hk (show ¬ (k < 2 - 2) by omega),
      fun a b ha hb hab => absurd ha (show ¬ (a < 2 - 2) by omega),
      fun k hk => absurd hk (show ¬ (k < 2 - 2) by omega)⟩
  have hmo := h 3 2 2 (by norm_num) (by norm_num) (by norm_num) 1 1
    (by norm_num) (by norm_num) (fun _ => 5) hperm (fun _ _ => 0) 0
  obtain ⟨-, -, hcross⟩ := hmo
  have h01 := hcross ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by norm_num) 0 (by norm_num)
  have hseq : ∀ (n i : ℕ), i < 9 →
      zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 0 n i =
        zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 1 n i := by
    intro n i hi
    have hd5 : digitZ 3 5 i = 0 := by
      have hlt : i < 243 := by omega
      simp [digitZ, digit, Nat.div_eq_of_lt hlt]
    simp [zccsSeq, zccsVal, crossSum, uniSum, hd5, digit, digitZ, Finset.sum_range_succ]
    rw [Nat.div_eq_of_lt (show i < 243 by omega)]
    simp
  have hcorr : ∀ n : Fin 3,
      corr (zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 0 n.val)
        (zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 1 n.val) 9 0 = 9 := by
    intro n
    unfold corr corrPos
    rw [if_pos le_rfl]
    simp only [Int.toNat_zero, Nat.sub_zero, add_zero]
    have hterm : ∀ i ∈ Finset.range 9,
        (xi 3) ^ ((zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 0 n.val i -
          zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 1 n.val i).val) = 1 := by
      intro i hi
      rw [hseq n.val i (Finset.mem_range.mp hi)]
      simp
    rw [Finset.sum_eq_card_nsmul hterm]
    simp
  have h01' : corrSet (fun n : Fin 3 => zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 0 n.val)
      (fun n : Fin 3 => zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 1 n.val) 9 0 = 0 := h01
  have h27 : corrSet (fun n : Fin 3 => zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 0 n.val)
      (fun n : Fin 3 => zccsSeq (1 : ZMod 3) (1 : ZMod 3) (fun _ => 5) (fun _ _ => (0 : ZMod 3)) (0 : ZMod 3) 2 2 1 n.val) 9 0 = 27 := by
    simp [corrSet, hcorr]
    norm_num
  rw [h27] at h01'
  norm_num at h01'

end Audit.A2593
