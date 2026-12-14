import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787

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

/-- The array entry s_{g,i} of Lemma 5 as printed, as a function of the natural numbers g and i
(g read with n binary digits, i with m binary digits). -/
def sL5 (q n m t' : ℕ) (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)) (p : ℕ → ZMod 2)
    (vv : ℕ → ZMod q) (g i : ℕ) : ZMod q :=
  half q * ∑ l ∈ Finset.Icc 1 (n - 1),
      (bit n g (permAt π₂ l) : ZMod q) * (bit n g (permAt π₂ (l + 1)) : ZMod q)
    + ∑ l ∈ Finset.Icc 1 n,
        (1 - 2 * (bit m i (permAt π₁ 1) : ZMod q)) * vv l * (bit n g l : ZMod q)
    + half q * (bit n g (permAt π₂ n) : ZMod q) * (bit m i (permAt π₁ 1) : ZMod q)
    + half q * ∑ k ∈ Finset.Icc 1 (t' - 1),
        (bit m i (permAt π₁ k) : ZMod q) * (bit m i (permAt π₁ (k + 1)) : ZMod q)
    + (half q * (n : ZMod q) - 2 * vv 0 - ∑ l ∈ Finset.Icc 1 n, vv l)
        * (bit m i (permAt π₁ 1) : ZMod q)
    + ∑ k ∈ Finset.Icc 1 m, half q * ((p k).val : ZMod q) * (bit m i k : ZMod q)
    + half q * ((p 0).val : ZMod q)

/-- Lemma 5 (as printed: t_{g,i} = s_{i,g} + (q/2) g_{π₂(1)}, with the index pair of s transposed). -/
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
    IsZCAP (2 ^ n) L₁ (2 ^ n) Z₁
      (fun g i => xi q (sL5 q n m t' π₁ π₂ p vv g.val i.val))
      (fun g i => xi q (sL5 q n m t' π₁ π₂ p vv i.val g.val
        + half q * (bit n g.val (permAt π₂ 1) : ZMod q)))

/-- Entry j of the length 14·2^m sequence S₀‖S₁‖⋯‖S₁₃ of Theorem 2 (x-part j / 2^m, y-part j mod 2^m). -/
def fFlat (q m : ℕ) (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q) (j : ℕ) : ZMod q :=
  fThm2 q m π vv (fun k => bit 4 (j / 2 ^ m) k) (fun l => bit m (j % 2 ^ m) l)

/-- Entry j of the companion sequence f + (q/2) y_{π(1)}. -/
def tFlat (q m : ℕ) (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q) (j : ℕ) : ZMod q :=
  fFlat q m π vv j + half q * (bit m (j % 2 ^ m) (permAt π 1) : ZMod q)

/-- Theorem 2: for every 0 ≤ n ≤ m, the (14·2^n) × 2^(m-n) array whose row r, column c entry is entry
r·2^(m-n) + c of S₀‖⋯‖S₁₃ (for n = 0 this is the 14 × 2^m array of f with rows x and columns y) gives a
((14·2^n, 2^(m-n)), (12·2^n, 2^(m-n)))-ZCAP, and for n = m the sequences form a (14·2^m, 12·2^m)-ZCP. -/
def claim_9 : Prop :=
  ∀ (q m : ℕ), 0 < q → Even q → 1 ≤ m →
  ∀ (π : Equiv.Perm (Fin m)) (vv : ℕ → ZMod q),
    (∀ n : ℕ, n ≤ m →
      IsZCAP (14 * 2 ^ n) (2 ^ (m - n)) (12 * 2 ^ n) (2 ^ (m - n))
        (fun r c => xi q (fFlat q m π vv (r.val * 2 ^ (m - n) + c.val)))
        (fun r c => xi q (tFlat q m π vv (r.val * 2 ^ (m - n) + c.val)))) ∧
      IsZCP (14 * 2 ^ m) (12 * 2 ^ m)
        (fun j => xi q (fFlat q m π vv j.val)) (fun j => xi q (tFlat q m π vv j.val))

/-! Refutations (counterexamples). -/

theorem xi2_zero : xi 2 0 = 1 := by simp [xi]

theorem xi2_one : xi 2 1 = -1 := by
  unfold xi
  have h1 : ((1 : ZMod 2).val : ℂ) = 1 := by rw [ZMod.val_one]; norm_num
  rw [h1]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * 1 / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

theorem xi4_eq (x : ZMod 4) : xi 4 x = Complex.I ^ x.val := by
  unfold xi
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / ((4 : ℕ) : ℂ)
      = (x.val : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

def sTab7 : Fin 2 → Fin 3 → ZMod 2 := ![![0, 1, 0], ![0, 0, 0]]

def tTab7 : Fin 2 → Fin 3 → ZMod 2 := ![![0, 0, 0], ![0, 1, 0]]

theorem refute_claim_7 : ¬ claim_7 := by
  intro H
  have hab : IsZCP 3 2 (fun i => xi 2 ((![0, 0, 0] : Fin 3 → ZMod 2) i))
      (fun i => xi 2 ((![0, 1, 0] : Fin 3 → ZMod 2) i)) := by
    refine ⟨by norm_num, ?_, ?_⟩
    · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
      norm_num
    · intro u h1 h2 h3
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
      · simp [accf, seqAt, Finset.sum_range_succ, xi2_zero, xi2_one]
  have h0 := H 2 1 2 1 0 (by norm_num) (by decide) le_rfl (by norm_num) (by norm_num)
    (fun _ => 0) 3 2 (by decide) (by decide) (Equiv.swap 0 1) 1 (fun _ => 0) (fun _ => 0)
    ![0, 0, 0] ![0, 1, 0] (fun _ => 0) (fun g => (g.val : ZMod 2))
    (by decide) (by decide) (by decide) (by decide) hab
  have eS : ∀ (g : Fin (2 ^ 1)) (i : Fin 3),
      sL5 2 1 2 1 (Equiv.swap 0 1) 1 (fun _ => 0) (fun _ => 0) g.val i.val = sTab7 g i := by
    decide
  have eT : ∀ (g : Fin (2 ^ 1)) (i : Fin 3),
      sL5 2 1 2 1 (Equiv.swap 0 1) 1 (fun _ => 0) (fun _ => 0) i.val g.val
        + half 2 * (bit 1 g.val (permAt (1 : Equiv.Perm (Fin 1)) 1) : ZMod 2) = tTab7 g i := by
    decide
  simp only [eS, eT] at h0
  obtain ⟨_, h⟩ := h0
  have h1 := h 1 0 (by norm_num) (by norm_num) (by simp)
  simp [aacf2, arrAt, Finset.sum_range_succ, sTab7, tTab7, xi2_zero, xi2_one] at h1

def vvCE : ℕ → ZMod 4 := fun l => if l = 1 then 1 else 0

def sTab9 : Fin 14 → Fin 2 → ZMod 4 :=
  ![![0, 1], ![1, 2], ![0, 1], ![2, 3], ![2, 3], ![2, 3], ![3, 0], ![0, 1], ![3, 0], ![1, 2],
    ![1, 2], ![1, 2], ![0, 1], ![3, 0]]

def tTab9 : Fin 14 → Fin 2 → ZMod 4 :=
  ![![0, 3], ![1, 0], ![0, 3], ![2, 1], ![2, 1], ![2, 1], ![3, 2], ![0, 3], ![3, 2], ![1, 0],
    ![1, 0], ![1, 0], ![0, 3], ![3, 2]]

theorem refute_claim_9 : ¬ claim_9 := by
  intro H
  obtain ⟨hall, _⟩ := H 4 1 (by norm_num) (by decide) le_rfl 1 vvCE
  have h0 := hall 0 (by norm_num)
  have eS : ∀ (r : Fin (14 * 2 ^ 0)) (c : Fin (2 ^ (1 - 0))),
      fFlat 4 1 1 vvCE (r.val * 2 ^ (1 - 0) + c.val) = sTab9 r c := by
    decide
  have eT : ∀ (r : Fin (14 * 2 ^ 0)) (c : Fin (2 ^ (1 - 0))),
      tFlat 4 1 1 vvCE (r.val * 2 ^ (1 - 0) + c.val) = tTab9 r c := by
    decide
  simp only [eS, eT] at h0
  obtain ⟨_, h⟩ := h0
  have h1 := h 11 0 (by norm_num) (by norm_num) (by simp)
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  simp [aacf2, arrAt, Finset.sum_range_succ, xi4_eq, sTab9, tTab9, v1, v2, v3] at h1

end Audit.A3787
