import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775

/-- xi q a is ξ^a with ξ = exp(2π√-1/q) a primitive q-th root of unity and a ∈ ℤ_q. -/
noncomputable def xi (q : ℕ) (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ))

/-- The entry A_n of a length-L sequence (0 outside the index range; only used inside it). -/
def seqAt {L : ℕ} (A : Fin L → ℂ) (n : ℕ) : ℂ :=
  if h : n < L then A ⟨n, h⟩ else 0

/-- Definition 1: aperiodic cross-correlation ρ(A,B;u) of two length-L complex sequences. -/
noncomputable def accf (L : ℕ) (A B : Fin L → ℂ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i ∈ Finset.range (L - u.toNat), seqAt A (i + u.toNat) * starRingEnd ℂ (seqAt B i)
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i ∈ Finset.range (L - (-u).toNat), seqAt A i * starRingEnd ℂ (seqAt B (i + (-u).toNat))
  else 0

/-- Definition 2: (A,B) is an (L,Z)-ZCP (with Z ≤ L); a GCP is the case Z = L. -/
def IsZCP (L Z : ℕ) (A B : Fin L → ℂ) : Prop :=
  Z ≤ L ∧ accf L A A 0 + accf L B B 0 = 2 * (L : ℂ) ∧
    ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 → accf L A A u + accf L B B u = 0

/-- The entry C_{n,k} of an L₁ × L₂ array (0 outside the index range; only used inside it). -/
def arrAt {L₁ L₂ : ℕ} (C : Fin L₁ → Fin L₂ → ℂ) (n k : ℕ) : ℂ :=
  if h₁ : n < L₁ then (if h₂ : k < L₂ then C ⟨n, h₁⟩ ⟨k, h₂⟩ else 0) else 0

/-- Definition 4 (only the autocorrelation ρ(C;u₁,u₂) = ρ(C,C;u₁,u₂) is used in the paper). -/
noncomputable def aacf2 (L₁ L₂ : ℕ) (C : Fin L₁ → Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat),
      arrAt C (i + u₁.toNat) (g + u₂.toNat) * starRingEnd ℂ (arrAt C i g)
  else if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i ∈ Finset.range (L₁ - u₁.toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat),
      arrAt C (i + u₁.toNat) g * starRingEnd ℂ (arrAt C i (g + (-u₂).toNat))
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - u₂.toNat),
      arrAt C i (g + u₂.toNat) * starRingEnd ℂ (arrAt C (i + (-u₁).toNat) g)
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i ∈ Finset.range (L₁ - (-u₁).toNat), ∑ g ∈ Finset.range (L₂ - (-u₂).toNat),
      arrAt C i g * starRingEnd ℂ (arrAt C (i + (-u₁).toNat) (g + (-u₂).toNat))
  else 0

/-- Definition 5: (C,D) is an ((L₁,L₂),(Z₁,Z₂))-ZCAP; a GCAP is the case Z₁ = L₁, Z₂ = L₂. -/
def IsZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (C D : Fin L₁ → Fin L₂ → ℂ) : Prop :=
  aacf2 L₁ L₂ C 0 0 + aacf2 L₁ L₂ D 0 0 = 2 * (L₁ : ℂ) * (L₂ : ℂ) ∧
    ∀ u₁ u₂ : ℤ, |u₁| < (Z₁ : ℤ) → |u₂| < (Z₂ : ℤ) → (u₁, u₂) ≠ (0, 0) →
      aacf2 L₁ L₂ C u₁ u₂ + aacf2 L₁ L₂ D u₁ u₂ = 0

/-- The binary digit i_l (1 ≤ l ≤ m) of i = ∑_{l=1}^{m} i_l 2^{m-l}. -/
def bit (m i l : ℕ) : ℕ := i / 2 ^ (m - l) % 2

/-- A permutation π of {1,…,m} (stored as a permutation of Fin m), evaluated at l ∈ {1,…,m}. -/
def permAt {m : ℕ} (π : Equiv.Perm (Fin m)) (l : ℕ) : ℕ :=
  if h : l - 1 < m then (π ⟨l - 1, h⟩).val + 1 else 0

/-- q/2 as an element of ℤ_q. -/
def half (q : ℕ) : ZMod q := ((q / 2 : ℕ) : ZMod q)

/-- Lemma 1 (GDJ). -/
def claim_1 : Prop :=
  ∀ (q m : ℕ), 0 < q → Even q → 1 ≤ m →
  ∀ (π : Equiv.Perm (Fin m)) (v : ℕ → ZMod q) (f : Fin (2 ^ m) → ZMod q),
    (∀ i : Fin (2 ^ m), f i =
      half q * ∑ l ∈ Finset.Icc 1 (m - 1),
          (bit m i.val (permAt π l) : ZMod q) * (bit m i.val (permAt π (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 m, v l * (bit m i.val l : ZMod q) + v 0) →
    IsZCP (2 ^ m) (2 ^ m) (fun i => xi q (f i))
        (fun i => xi q (f i + half q * (bit m i.val (permAt π 1) : ZMod q))) ∧
      IsZCP (2 ^ m) (2 ^ m) (fun i => xi q (f i))
        (fun i => xi q (f i + half q * (bit m i.val (permAt π m) : ZMod q)))

/-- Lemma 2. -/
def claim_2 : Prop :=
  ∀ (q L : ℕ), 0 < q → ∀ (c d : Fin L → ZMod q),
    IsZCP L L (fun i => xi q (c i)) (fun i => xi q (d i)) →
    ∀ u : ℤ, 0 < u → u < (L : ℤ) →
      accf L (fun i => starRingEnd ℂ (xi q (d (Fin.rev i))))
          (fun i => starRingEnd ℂ (xi q (d (Fin.rev i)))) u
        + accf L (fun i => starRingEnd ℂ (xi q (c (Fin.rev i))))
          (fun i => starRingEnd ℂ (xi q (c (Fin.rev i)))) u = 0 ∧
      accf L (fun i => xi q (d (Fin.rev i))) (fun i => xi q (d (Fin.rev i))) u
        + accf L (fun i => xi q (c (Fin.rev i))) (fun i => xi q (c (Fin.rev i))) u = 0

/-- Lemma 3. -/
def claim_3 : Prop :=
  ∀ (q L Z : ℕ), 0 < q → ∀ (c d : Fin L → ZMod q),
    IsZCP L Z (fun i => xi q (c i)) (fun i => xi q (d i)) →
    IsZCP L Z (fun i => starRingEnd ℂ (xi q (d (Fin.rev i))))
        (fun i => -starRingEnd ℂ (xi q (c (Fin.rev i)))) ∧
      ∀ u : ℤ, |u| < (Z : ℤ) →
        accf L (fun i => xi q (c i)) (fun i => starRingEnd ℂ (xi q (d (Fin.rev i)))) u
          + accf L (fun i => xi q (d i)) (fun i => -starRingEnd ℂ (xi q (c (Fin.rev i)))) u = 0

/-- Signs and block choices of S = (A‖C‖A‖A‖-A‖A‖-C‖A‖-C‖-C‖C‖C‖-A‖-C) in Lemma 4
(true = the block is A resp. B, false = C resp. D). -/
def yuSign : List ℂ := [1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1]

def yuIsA : List Bool :=
  [true, false, true, true, true, true, false, true, false, false, false, false, true, false]

/-- Lemma 4 (Yu). -/
def claim_4 : Prop :=
  ∀ (q L : ℕ), 0 < q → ∀ (a b : Fin L → ZMod q),
    IsZCP L L (fun i => xi q (a i)) (fun i => xi q (b i)) →
    ∀ (A B C D : Fin L → ℂ),
      (∀ i, A i = xi q (a i)) → (∀ i, B i = xi q (b i)) →
      (∀ i, C i = starRingEnd ℂ (B (Fin.rev i))) → (∀ i, D i = -starRingEnd ℂ (A (Fin.rev i))) →
    ∀ (S T : Fin (14 * L) → ℂ),
      (∀ j : Fin (14 * L), S j = yuSign.getD (j.val / L) 0 *
          (if yuIsA.getD (j.val / L) false then seqAt A (j.val % L) else seqAt C (j.val % L))) →
      (∀ j : Fin (14 * L), T j = yuSign.getD (j.val / L) 0 *
          (if yuIsA.getD (j.val / L) false then seqAt B (j.val % L) else seqAt D (j.val % L))) →
      IsZCP (14 * L) (12 * L) S T

/-- Theorem 1. -/
def claim_5 : Prop :=
  ∀ (q L₁ Z₁ L₂ Z₂ : ℕ), 0 < q →
  ∀ (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q),
    IsZCP L₁ Z₁ (fun i => xi 2 (a i)) (fun i => xi 2 (b i)) →
    IsZCP L₂ Z₂ (fun g => xi q (c g)) (fun g => xi q (d g)) →
    ∀ (S T : Fin L₁ → Fin L₂ → ℂ),
      (∀ i g, S i g = (xi 2 (a i) + xi 2 (b i)) / 2 * xi q (c g)
          + (xi 2 (a i) - xi 2 (b i)) / 2 * starRingEnd ℂ (xi q (d (Fin.rev g)))) →
      (∀ i g, T i g = (xi 2 (a i) + xi 2 (b i)) / 2 * xi q (d g)
          - (xi 2 (a i) - xi 2 (b i)) / 2 * starRingEnd ℂ (xi q (c (Fin.rev g)))) →
      IsZCAP L₁ L₂ Z₁ Z₂ S T ∧ (L₁ = Z₁ → L₂ = Z₂ → IsZCAP L₁ L₂ L₁ L₂ S T)

/-- Corollary 1. -/
def claim_6 : Prop :=
  ∀ (q L₁ Z₁ L₂ Z₂ : ℕ), 0 < q → Even q →
  ∀ (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q),
    IsZCP L₁ Z₁ (fun i => xi 2 (a i)) (fun i => xi 2 (b i)) →
    IsZCP L₂ Z₂ (fun g => xi q (c g)) (fun g => xi q (d g)) →
    ∀ (s t : Fin L₁ → Fin L₂ → ZMod q),
      (∀ i g, s i g = c g - (d (Fin.rev g) + c g) * (((a i + b i : ZMod 2).val : ℕ) : ZMod q)
          + half q * ((a i).val : ZMod q)) →
      (∀ i g, t i g = d g - (d (Fin.rev g) + c g) * (((a i + b i : ZMod 2).val : ℕ) : ZMod q)
          + half q * ((a i).val : ZMod q)) →
      IsZCAP L₁ L₂ Z₁ Z₂ (fun i g => xi q (s i g)) (fun i g => xi q (t i g)) ∧
        (L₁ = Z₁ → L₂ = Z₂ →
          IsZCAP L₁ L₂ L₁ L₂ (fun i g => xi q (s i g)) (fun i g => xi q (t i g)))

/-- Lemma 5. -/
def claim_7 : Prop :=
  ∀ (q n m t' v : ℕ), 0 < q → Even q → 1 ≤ n → v < t' → t' < m →
  ∀ (dα : ℕ → ZMod 2) (L₁ Z₁ : ℕ),
    L₁ = 2 ^ (m - 1) + ∑ α ∈ Finset.Icc (t' + 1) (m - 1), (dα α).val * 2 ^ (α - 1) + 2 ^ v →
    Z₁ = 2 ^ (t' - 1) + 2 ^ v →
  ∀ (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)) (p : ℕ → ZMod 2) (vv : ℕ → ZMod q)
    (a b : Fin L₁ → ZMod 2) (c d : Fin (2 ^ n) → ZMod q),
    (∀ i : Fin L₁, a i =
      ∑ k ∈ Finset.Icc 1 (t' - 1),
          (bit m i.val (permAt π₁ k) : ZMod 2) * (bit m i.val (permAt π₁ (k + 1)) : ZMod 2)
        + ∑ k ∈ Finset.Icc 1 m, p k * (bit m i.val k : ZMod 2) + p 0) →
    (∀ i : Fin L₁, b i = a i + (bit m i.val (permAt π₁ 1) : ZMod 2)) →
    (∀ g : Fin (2 ^ n), c g =
      half q * ∑ l ∈ Finset.Icc 1 (n - 1),
          (bit n g.val (permAt π₂ l) : ZMod q) * (bit n g.val (permAt π₂ (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 n, vv l * (bit n g.val l : ZMod q) + vv 0) →
    (∀ g : Fin (2 ^ n), d g = c g + half q * (bit n g.val (permAt π₂ 1) : ZMod q)) →
    IsZCP L₁ Z₁ (fun i => xi 2 (a i)) (fun i => xi 2 (b i)) →
    ∀ (s t : Fin (2 ^ n) → Fin L₁ → ZMod q),
      (∀ g i, s g i =
        half q * ∑ l ∈ Finset.Icc 1 (n - 1),
            (bit n g.val (permAt π₂ l) : ZMod q) * (bit n g.val (permAt π₂ (l + 1)) : ZMod q)
          + ∑ l ∈ Finset.Icc 1 n,
              (1 - 2 * (bit m i.val (permAt π₁ 1) : ZMod q)) * vv l * (bit n g.val l : ZMod q)
          + half q * (bit n g.val (permAt π₂ n) : ZMod q) * (bit m i.val (permAt π₁ 1) : ZMod q)
          + half q * ∑ k ∈ Finset.Icc 1 (t' - 1),
              (bit m i.val (permAt π₁ k) : ZMod q) * (bit m i.val (permAt π₁ (k + 1)) : ZMod q)
          + (half q * (n : ZMod q) - 2 * vv 0 - ∑ l ∈ Finset.Icc 1 n, vv l)
              * (bit m i.val (permAt π₁ 1) : ZMod q)
          + ∑ k ∈ Finset.Icc 1 m, half q * ((p k).val : ZMod q) * (bit m i.val k : ZMod q)
          + half q * ((p 0).val : ZMod q)) →
      (∀ g i, t g i = s g i + half q * (bit n g.val (permAt π₂ 1) : ZMod q)) →
      IsZCAP (2 ^ n) L₁ (2 ^ n) Z₁ (fun g i => xi q (s g i)) (fun g i => xi q (t g i))

/-- The 2-D generalized Boolean function f of Theorem 2 (= s_{i,g} of Lemma 6), with
x = (x₁,x₂,x₃,x₄) and y = (y₁,…,y_m) given as 0/1 values, computed in ℤ_q. -/
def fThm2 (q m : ℕ) (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q) (x y : ℕ → ℕ) : ZMod q :=
  half q * ∑ l ∈ Finset.Icc 1 (m - 1), (y (permAt π l) : ZMod q) * (y (permAt π (l + 1)) : ZMod q)
    + ∑ l ∈ Finset.Icc 1 m, vv l * (y l : ZMod q) + vv 0
    + half q * ((x 1 : ZMod q) + (x 2 : ZMod q) + (x 1 : ZMod q) * (x 2 : ZMod q)
        + (x 1 : ZMod q) * (x 3 : ZMod q) + (x 2 : ZMod q) * (x 4 : ZMod q)
        + (x 1 : ZMod q) * (x 2 : ZMod q) * (x 4 : ZMod q))
    + (half q * (m : ZMod q) + half q * (y (permAt π m) : ZMod q)
        - 2 * ∑ l ∈ Finset.Icc 1 m, vv l * (y l : ZMod q)
        - ∑ l ∈ Finset.Icc 1 m, vv l - 2 * vv 0)
      * ((x 1 : ZMod q) + (x 4 : ZMod q) + (x 1 : ZMod q) * (x 2 : ZMod q)
        + (x 2 : ZMod q) * (x 3 : ZMod q) + (x 2 : ZMod q) * (x 4 : ZMod q)
        + (x 3 : ZMod q) * (x 4 : ZMod q) + (x 1 : ZMod q) * (x 4 : ZMod q)
        + (x 1 : ZMod q) * (x 2 : ZMod q) * (x 3 : ZMod q)
        + (x 1 : ZMod q) * (x 3 : ZMod q) * (x 4 : ZMod q))

/-- Lemma 6. -/
def claim_8 : Prop :=
  ∀ (q m : ℕ), 0 < q → Even q → 1 ≤ m →
  ∀ (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q) (a b : Fin 14 → ZMod 2) (c d : Fin (2 ^ m) → ZMod q),
    (∀ i : Fin 14, a i =
      (bit 4 i.val 1 : ZMod 2) + (bit 4 i.val 2 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 2 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 3 : ZMod 2)
        + (bit 4 i.val 2 : ZMod 2) * (bit 4 i.val 4 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 2 : ZMod 2) * (bit 4 i.val 4 : ZMod 2)) →
    (∀ i : Fin 14, b i =
      (bit 4 i.val 2 : ZMod 2) + (bit 4 i.val 4 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 3 : ZMod 2)
        + (bit 4 i.val 2 : ZMod 2) * (bit 4 i.val 3 : ZMod 2)
        + (bit 4 i.val 3 : ZMod 2) * (bit 4 i.val 4 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 4 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 2 : ZMod 2) * (bit 4 i.val 3 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 2 : ZMod 2) * (bit 4 i.val 4 : ZMod 2)
        + (bit 4 i.val 1 : ZMod 2) * (bit 4 i.val 3 : ZMod 2) * (bit 4 i.val 4 : ZMod 2)) →
    (∀ g : Fin (2 ^ m), c g =
      half q * ∑ l ∈ Finset.Icc 1 (m - 1),
          (bit m g.val (permAt π l) : ZMod q) * (bit m g.val (permAt π (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 m, vv l * (bit m g.val l : ZMod q) + vv 0) →
    (∀ g : Fin (2 ^ m), d g = c g + half q * (bit m g.val (permAt π 1) : ZMod q)) →
    IsZCP 14 12 (fun i => xi 2 (a i)) (fun i => xi 2 (b i)) →
    ∀ (s t : Fin 14 → Fin (2 ^ m) → ZMod q),
      (∀ i g, s i g = fThm2 q m π vv (fun k => bit 4 i.val k) (fun l => bit m g.val l)) →
      (∀ i g, t i g = s i g + half q * (bit m g.val (permAt π 1) : ZMod q)) →
      IsZCAP 14 (2 ^ m) 12 (2 ^ m) (fun i g => xi q (s i g)) (fun i g => xi q (t i g))

/-- Theorem 2: the 14 × 2^m array of f (rows x, columns y, the 2^4 × 2^m array truncated
to 14 rows) and the length-14·2^m sequence S₀‖S₁‖⋯‖S₁₃ (the case n = m). -/
def claim_9 : Prop :=
  ∀ (q m : ℕ), 0 < q → Even q → 1 ≤ m →
  ∀ (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q),
    IsZCAP 14 (2 ^ m) 12 (2 ^ m)
        (fun i g => xi q (fThm2 q m π vv (fun k => bit 4 i.val k) (fun l => bit m g.val l)))
        (fun i g => xi q (fThm2 q m π vv (fun k => bit 4 i.val k) (fun l => bit m g.val l)
          + half q * (bit m g.val (permAt π 1) : ZMod q))) ∧
      IsZCP (14 * 2 ^ m) (12 * 2 ^ m)
        (fun j => xi q (fThm2 q m π vv (fun k => bit 4 (j.val / 2 ^ m) k)
          (fun l => bit m (j.val % 2 ^ m) l)))
        (fun j => xi q (fThm2 q m π vv (fun k => bit 4 (j.val / 2 ^ m) k)
          (fun l => bit m (j.val % 2 ^ m) l)
          + half q * (bit m (j.val % 2 ^ m) (permAt π 1) : ZMod q)))

/-! Refutations (counterexamples). -/

theorem xi2_zero : xi 2 0 = 1 := by simp [xi]

theorem xi2_one : xi 2 1 = -1 := by
  unfold xi
  have h1 : ((1 : ZMod 2).val : ℂ) = 1 := by rw [ZMod.val_one]; norm_num
  rw [h1]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * 1 / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

theorem refute_claim_6 : ¬ claim_6 := by
  intro H
  have hab : IsZCP 2 2 (fun i => xi 2 ((![0, 0] : Fin 2 → ZMod 2) i))
      (fun i => xi 2 ((![0, 1] : Fin 2 → ZMod 2) i)) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
      norm_num
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [accf, seqAt, xi2_zero, xi2_one]
      · simp [accf, seqAt, xi2_zero, xi2_one]
  have hcd : IsZCP 1 1 (fun g => xi 2 ((![0] : Fin 1 → ZMod 2) g))
      (fun g => xi 2 ((![0] : Fin 1 → ZMod 2) g)) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [accf, seqAt, xi2_zero]
      norm_num
    · intro u h1 h2 h3
      omega
  obtain ⟨⟨_, h⟩, _⟩ := H 2 2 2 1 1 (by norm_num) (by decide) ![0, 0] ![0, 1] ![0] ![0] hab hcd
    (fun _ _ => 0) (fun _ _ => 0) (by decide) (by decide)
  have h10 := h 1 0 (by norm_num) (by norm_num) (by simp)
  simp [aacf2, arrAt, xi2_zero] at h10

theorem xi4_eq (x : ZMod 4) : xi 4 x = Complex.I ^ x.val := by
  unfold xi
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / ((4 : ℕ) : ℂ)
      = (x.val : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

def vvCE : ℕ → ZMod 4 := fun l => if l = 1 then 1 else 0


theorem refute_claim_9 : ¬ claim_9 := by
  intro H
  obtain ⟨⟨_, h⟩, _⟩ := H 4 1 (by norm_num) (by decide) le_rfl 1 vvCE
  have h1 := h 11 0 (by norm_num) (by norm_num) (by simp)
  simp [aacf2, arrAt, Finset.sum_range_succ, xi4_eq] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 0 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 1 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 0 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 1 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 1 l).val = 2 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 0 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 1 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 0 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 1 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 1 l).val = 2 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 0 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 1 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 0 l).val = 3 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 1 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 2 from by decide] at h1
  norm_num [pow_succ, Complex.ext_iff] at h1

def aCE : Fin 14 → ZMod 2 := ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1]

def bCE : Fin 14 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0]

theorem abCE_zcp : IsZCP 14 12 (fun i => xi 2 (aCE i)) (fun i => xi 2 (bCE i)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one, aCE, bCE]
    norm_num
  · intro u h1 h2 h3
    interval_cases u <;> first | exact absurd rfl h3 |
      (simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one, aCE, bCE]; try norm_num)

theorem refute_claim_8 : ¬ claim_8 := by
  intro H
  have h0 := H 4 1 (by norm_num) (by decide) le_rfl 1 vvCE aCE bCE (fun g => (g.val : ZMod 4))
    (fun g => 3 * (g.val : ZMod 4)) (by decide) (by decide) (by decide) (by decide) abCE_zcp
    (fun i g => fThm2 4 1 1 vvCE (fun k => bit 4 i.val k) (fun l => bit 1 g.val l))
    (fun i g => fThm2 4 1 1 vvCE (fun k => bit 4 i.val k) (fun l => bit 1 g.val l)
      + half 4 * ((bit 1 g.val (permAt 1 1) : ℕ) : ZMod 4))
    (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨_, h⟩ := h0
  have h1 := h 11 0 (by norm_num) (by norm_num) (by simp)
  simp [aacf2, arrAt, Finset.sum_range_succ, xi4_eq] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 0 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 1 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 0 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 0 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 1 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 1 l).val = 2 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 1 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 0 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 1 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 2 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 0 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 1 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 1 l).val = 2 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 11 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 0 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 0 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 1 l).val = 1 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 12 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 0 l).val = 3 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 0 l) + half 4 * ((bit 1 0 (permAt 1 1) : ℕ) : ZMod 4)).val = 3 from by decide] at h1
  rw [show (fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 1 l).val = 0 from by decide] at h1
  rw [show ((fThm2 4 1 1 vvCE (fun k => bit 4 13 k) fun l => bit 1 1 l) + half 4 * ((bit 1 1 (permAt 1 1) : ℕ) : ZMod 4)).val = 2 from by decide] at h1
  norm_num [pow_succ, Complex.ext_iff] at h1

def pCE : ℕ → ZMod 2 := fun k => if k = 1 then 1 else 0

def sCE7 : Fin 2 → Fin 3 → ZMod 4 := ![![0, 1, 2], ![1, 2, 3]]

def tCE7 : Fin 2 → Fin 3 → ZMod 4 := ![![0, 1, 2], ![3, 0, 1]]

theorem refute_claim_7 : ¬ claim_7 := by
  intro H
  have hab : IsZCP 3 2 (fun i => xi 2 ((![0, 0, 1] : Fin 3 → ZMod 2) i))
      (fun i => xi 2 ((![0, 1, 1] : Fin 3 → ZMod 2) i)) := by
    refine ⟨by norm_num, ?_, ?_⟩
    · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
      norm_num
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
      · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
  have h0 := H 4 1 2 1 0 (by norm_num) (by decide) le_rfl (by norm_num) (by norm_num)
    (fun _ => 0) 3 2 (by decide) (by decide) (Equiv.swap 0 1) 1 pCE vvCE
    ![0, 0, 1] ![0, 1, 1] (fun g => (g.val : ZMod 4)) (fun g => 3 * (g.val : ZMod 4))
    (by decide) (by decide) (by decide) (by decide) hab sCE7 tCE7 (by decide) (by decide)
  obtain ⟨_, h⟩ := h0
  have h1 := h 0 1 (by norm_num) (by norm_num) (by simp)
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  simp [aacf2, arrAt, Finset.sum_range_succ, xi4_eq, sCE7, tCE7, v1, v2, v3] at h1

end Audit.A3775
