import Mathlib

set_option autoImplicit false

namespace Audit.A3006

noncomputable def ecount {V : Type} (G : SimpleGraph V) : Nat :=
  G.edgeSet.ncard

noncomputable def exNum (n k : Nat) : Nat :=
  SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*k+1))

def fl4 (n : Nat) : Nat := n * n / 4

def gval (n k : Nat) : Nat :=
  ((n-2)/(2*k-1)) * Nat.choose (2*k) 2 + Nat.choose ((n-2)%(2*k-1)+2) 2

def h1val (n k : Nat) : Nat := Nat.choose k 2 + k * (n - k)

def h2val (n k : Nat) : Nat := Nat.choose (2*k-1) 2 + 2 * (n - 2*k + 1)

def HasCycleLen {V : Type} (G : SimpleGraph V) (m : Nat) : Prop :=
  ∃ f : ZMod m → V, Function.Injective f ∧ ∀ i : ZMod m, G.Adj (f i) (f (i + 1))

def TwoConnected {V : Type} (G : SimpleGraph V) : Prop :=
  G.Preconnected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Preconnected

def GraphIsoOn {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : V ≃ W, ∀ a b : V, G.Adj a b ↔ H.Adj (e a) (e b)

def bipGraph (n : Nat) : SimpleGraph (Fin n) where
  Adj x y := (x.val < n - n / 2 ∧ ¬ y.val < n - n / 2) ∨ (y.val < n - n / 2 ∧ ¬ x.val < n - n / 2)
  symm := ⟨fun _a _b h => h.symm⟩
  loopless := ⟨by intro _a h; rcases h with h | h <;> exact h.2 h.1⟩

def h1Graph (n k : Nat) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x.val < k ∨ y.val < k)
  symm := ⟨fun _a _b h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _a h => h.1 rfl⟩

def h2Graph (n k : Nat) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val < 2*k - 1 ∧ y.val < 2*k - 1) ∨ x.val < 2 ∨ y.val < 2)
  symm := ⟨fun _a _b h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _a h => h.1 rfl⟩

def bGraph (n k : Nat) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val < 2*k ∧ y.val < 2*k) ∨ ((x.val = 0 ∨ 2*k ≤ x.val) ∧ (y.val = 0 ∨ 2*k ≤ y.val)))
  symm := ⟨fun _a _b h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _a h => h.1 rfl⟩

theorem aux_choose2 (m : Nat) : 2 * ((Nat.choose m 2 : Nat) : Int) = (m : Int) * ((m : Int) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : Nat.choose (m+1) 2 = Nat.choose m 2 + m := by
      rw [Nat.choose_succ_succ]
      simp [add_comm]
    rw [hrec]
    push_cast
    linarith

theorem aux_fl4 (n : Nat) : 4 * ((fl4 n : Nat) : Int) ≤ (n : Int) ^ 2 ∧ (n : Int) ^ 2 ≤ 4 * ((fl4 n : Nat) : Int) + 3 := by
  have h1 : 4 * fl4 n + n * n % 4 = n * n := Nat.div_add_mod _ _
  have h2 : n * n % 4 ≤ 3 := by have := Nat.mod_lt (n*n) (by norm_num : 0 < 4); omega
  have h3 : (4 : Int) * ((fl4 n : Nat) : Int) + ((n * n % 4 : Nat) : Int) = (n : Int) ^ 2 := by
    have hh := congrArg (fun x : Nat => (x : Int)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
    rw [pow_two]
    exact hh
  have h2i : ((n * n % 4 : Nat) : Int) ≤ 3 := by exact_mod_cast h2
  constructor <;> linarith

theorem aux_fl4_real (n : Nat) : (n : Real) ^ 2 ≤ 4 * ((fl4 n : Nat) : Real) + 3 ∧ 4 * ((fl4 n : Nat) : Real) ≤ (n : Real) ^ 2 := by
  have h1 : 4 * fl4 n + n * n % 4 = n * n := Nat.div_add_mod _ _
  have h2 : n * n % 4 ≤ 3 := by have := Nat.mod_lt (n*n) (by norm_num : 0 < 4); omega
  have h3 : (4 : Real) * ((fl4 n : Nat) : Real) + ((n * n % 4 : Nat) : Real) = (n : Real) ^ 2 := by
    have hh := congrArg (fun x : Nat => (x : Real)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
    rw [pow_two]
    exact hh
  have h2i : ((n * n % 4 : Nat) : Real) ≤ 3 := by exact_mod_cast h2
  constructor <;> linarith

theorem aux_gval_int {n k q r : Nat} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hq : q = (n-2)/(2*k-1)) (hr : r = (n-2)%(2*k-1)+2) :
    (n : Int) = (q : Int) * (2 * (k : Int) - 1) + (r : Int)
    ∧ (2 : Int) ≤ (r : Int) ∧ (r : Int) ≤ 2 * (k : Int)
    ∧ 0 ≤ (q : Int)
    ∧ gval n k = q * Nat.choose (2*k) 2 + Nat.choose r 2
    ∧ 2 * ((gval n k : Nat) : Int) = (q : Int) * (2 * (k : Int)) * (2 * (k : Int) - 1)
        + (r : Int) * ((r : Int) - 1) := by
  subst hq
  subst hr
  have hk1 : 0 < 2*k - 1 := by omega
  have h1 : ((n-2)/(2*k-1)) * (2*k - 1) + (n-2)%(2*k-1) = n - 2 := by
    have hh := Nat.div_add_mod (n-2) (2*k-1)
    rwa [mul_comm] at hh
  have h2 : (n-2)%(2*k-1) < 2*k - 1 := Nat.mod_lt _ hk1
  have hrep : n = ((n-2)/(2*k-1)) * (2*k - 1) + ((n-2)%(2*k-1)+2) := by omega
  have hr2 : (n-2)%(2*k-1)+2 ≤ 2*k := by omega
  have hrepI : (n : Int) = (((n-2)/(2*k-1) : Nat) : Int) * (2 * (k : Int) - 1)
      + (((n-2)%(2*k-1)+2 : Nat) : Int) := by
    have hh := congrArg (fun x : Nat => (x : Int)) hrep
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_mul] at hh
    simp only [Nat.cast_ofNat, Nat.cast_one] at hh
    exact hh
  have hrI2 : (2 : Int) ≤ (((n-2)%(2*k-1)+2 : Nat) : Int) := by
    exact_mod_cast (show 2 ≤ (n-2)%(2*k-1)+2 by omega)
  have hrI3 : (((n-2)%(2*k-1)+2 : Nat) : Int) ≤ 2 * (k : Int) := by
    have hh : (((n-2)%(2*k-1)+2 : Nat) : Int) ≤ ((2*k : Nat) : Int) := by exact_mod_cast hr2
    rw [Nat.cast_mul] at hh
    simp only [Nat.cast_ofNat] at hh
    exact hh
  have hq0 : (0 : Int) ≤ (((n-2)/(2*k-1) : Nat) : Int) := by exact_mod_cast Nat.zero_le _
  have hg : gval n k = ((n-2)/(2*k-1)) * Nat.choose (2*k) 2 + Nat.choose ((n-2)%(2*k-1)+2) 2 := rfl
  have hh := congrArg (fun x : Nat => (x : Int)) hg
  rw [Nat.cast_add, Nat.cast_mul] at hh
  have hc1 := aux_choose2 (2*k)
  rw [Nat.cast_mul] at hc1
  simp only [Nat.cast_ofNat] at hc1
  have hc2 := aux_choose2 ((n-2)%(2*k-1)+2)
  have h2g : 2 * ((gval n k : Nat) : Int)
      = (((n-2)/(2*k-1) : Nat) : Int) * (2 * ((Nat.choose (2*k) 2 : Nat) : Int))
        + 2 * ((Nat.choose ((n-2)%(2*k-1)+2) 2 : Nat) : Int) := by
    rw [hh]
    ring
  refine ⟨hrepI, hrI2, hrI3, hq0, hg, ?_⟩
  rw [h2g, hc1, hc2]
  ring

theorem aux_h1val_int (n k : Nat) (hkn : k ≤ n) :
    2 * ((h1val n k : Nat) : Int) = (k : Int) * ((k : Int) - 1) + 2 * (k : Int) * ((n : Int) - (k : Int)) := by
  unfold h1val
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn]
  have hc := aux_choose2 k
  ring_nf at hc ⊢
  linarith

theorem aux_cast_sub1 (a b : Nat) (h : 1 ≤ a + b) : (((a + b - 1 : Nat)) : Int) = (a : Int) + (b : Int) - 1 := by
  rw [Nat.cast_sub h, Nat.cast_add]
  simp

theorem aux_cast_le_mul2 {a b : Nat} (h : a ≤ 2*b) : (a : Int) ≤ 2 * (b : Int) := by
  have hh : ((a : Nat) : Int) ≤ (((2*b : Nat)) : Int) := by exact_mod_cast h
  rw [Nat.cast_mul] at hh
  simp only [Nat.cast_ofNat] at hh
  exact hh

theorem aux_cast_le_2mul_add {a b : Nat} (h : 2*a+1 ≤ b) : 2 * (a : Int) + 1 ≤ (b : Int) := by
  have hh : (((2*a+1 : Nat)) : Int) ≤ ((b : Nat) : Int) := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul] at hh
  simp only [Nat.cast_ofNat, Nat.cast_one] at hh
  exact hh

/-- Theorem 1: the extremal number formula and the list of extremal graphs, for every k at least two and every positive n. -/
def claim_1 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 1 ≤ n →
    exNum n k = (if n ≤ 2*k then Nat.choose n 2 else if n ≤ 4*k-1 then gval n k else fl4 n)
    ∧ (∀ G : SimpleGraph (Fin n), (SimpleGraph.cycleGraph (2*k+1)).Free G → ecount G = exNum n k →
      ((n ≤ 2*k ∧ GraphIsoOn G (⊤ : SimpleGraph (Fin n)))
        ∨ (2*k+1 ≤ n ∧ n ≤ 4*k-1 ∧ GraphIsoOn G (bGraph n k))
        ∨ ((n = 3*k-1 ∨ n = 3*k) ∧ GraphIsoOn G (h1Graph n k))
        ∨ (4*k-2 ≤ n ∧ GraphIsoOn G (bipGraph n))))

/-- Lemma 2: a two-connected non-bipartite example with many edges can only be extremal at the two special orders, where it is the first auxiliary graph. -/
def claim_2 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2*k+1 ≤ n → ∀ G : SimpleGraph (Fin n),
    TwoConnected G → (SimpleGraph.cycleGraph (2*k+1)).Free G → ¬ G.IsBipartite → fl4 n ≤ ecount G →
    ecount G ≤ exNum n k ∧ (ecount G = exNum n k → (n = 3*k-1 ∨ n = 3*k) ∧ GraphIsoOn G (h1Graph n k))

/-- The cited Brandt result: a non-bipartite graph with more than the threshold number of edges has cycles of every length from three up to its longest cycle length. -/
def claim_3 : Prop :=
  ∀ n : Nat, ∀ G : SimpleGraph (Fin n), ∀ ℓ : Nat,
    ¬ G.IsBipartite → ((n : Real) - 1)^2/4 + 1 < ((ecount G : Nat) : Real) →
    HasCycleLen G ℓ → (∀ t : Nat, HasCycleLen G t → t ≤ ℓ) →
    ∀ m : Nat, 3 ≤ m → m ≤ ℓ → HasCycleLen G m

/-- The cited Kopylov result: the bound by the maximum of the two auxiliary edge counts, with only the two auxiliary graphs extremal. -/
def claim_4 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2*k+1 ≤ n → ∀ G : SimpleGraph (Fin n),
    TwoConnected G → (∀ m : Nat, 2*k+1 ≤ m → ¬ HasCycleLen G m) →
    ecount G ≤ max (h1val n k) (h2val n k)
    ∧ (ecount G = max (h1val n k) (h2val n k) →
      GraphIsoOn G (h1Graph n k) ∨ GraphIsoOn G (h2Graph n k))

/-- Proof step in Lemma 2, as printed: the cactus value exceeds the second auxiliary count except at the two listed pairs. -/
def claim_5 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2*k+1 ≤ n →
    h2val n k < gval n k ∨ (n = 5 ∧ k = 2) ∨ (n = 6 ∧ k = 2)

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have hh := h 2 8 (by norm_num) (by norm_num)
  have hg8 : gval 8 2 = 13 := by decide
  have hh8 : h2val 8 2 = 13 := by decide
  rw [hg8, hh8] at hh
  norm_num at hh

/-- Proof step: the first auxiliary count never exceeds the cactus value, with equality exactly for the two remainder values. -/
def claim_6 : Prop :=
  ∀ k n : Nat, 2 ≤ k → k ≤ n →
    h1val n k ≤ gval n k ∧ (h1val n k = gval n k ↔ ((n-2)%(2*k-1)+2 = k ∨ (n-2)%(2*k-1)+2 = k+1))

theorem prove_claim_6 : claim_6 := by
  intro k n hk hkn
  set q := (n-2)/(2*k-1) with hq
  set r := (n-2)%(2*k-1)+2 with hr
  obtain ⟨hnI, hrI2, hrI3, hq0, hgNat, hgI⟩ := aux_gval_int hk (by omega) hq hr
  have hh1 := aux_h1val_int n k hkn
  have hdiff : 2 * ((gval n k : Nat) : Int) - 2 * ((h1val n k : Nat) : Int)
      = ((r : Int) - (k : Int)) * ((r : Int) - (k : Int) - 1) := by
    rw [hgI, hh1, hnI]
    ring
  have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
  have hprod : (0 : Int) ≤ ((r : Int) - (k : Int)) * ((r : Int) - (k : Int) - 1) := by
    rcases lt_trichotomy (k : Int) (r : Int) with hkr | hkr | hkr
    · exact mul_nonneg (by linarith) (by linarith)
    · rw [← hkr]
      simp
    · exact le_of_lt (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  constructor
  · have hgoalI : ((h1val n k : Nat) : Int) ≤ ((gval n k : Nat) : Int) := by linarith
    exact_mod_cast hgoalI
  · constructor
    · intro heq
      have heqI : ((h1val n k : Nat) : Int) = ((gval n k : Nat) : Int) := by exact_mod_cast heq
      have hzero : ((r : Int) - (k : Int)) * ((r : Int) - (k : Int) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h1 | h1
      · left
        omega
      · right
        omega
    · intro hrk
      have heqI : ((gval n k : Nat) : Int) = ((h1val n k : Nat) : Int) := by
        have h1 : ((r : Int) - (k : Int)) * ((r : Int) - (k : Int) - 1) = 0 := by
          rcases hrk with h1 | h1
          · have hh : (r : Int) = (k : Int) := by exact_mod_cast h1
            rw [hh]
            simp
          · have hh : (r : Int) = (k : Int) + 1 := by
              have hcc : ((r : Nat) : Int) = ((k+1 : Nat) : Int) := by exact_mod_cast h1
              push_cast at hcc
              linarith
            rw [hh]
            simp
        linarith
      exact_mod_cast heqI.symm

/-- Proof step: in the initial range the cactus value is strictly above the bipartite Turan count. -/
def claim_7 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 3 ≤ n → n ≤ 4*k-3 → fl4 n < gval n k

theorem prove_claim_7 : claim_7 := by
  intro k n hk hn3 hnle
  set q := (n-2)/(2*k-1) with hq
  set r := (n-2)%(2*k-1)+2 with hr
  obtain ⟨hnI, hrI2, hrI3, hq0, hgNat, hgI⟩ := aux_gval_int hk (by omega) hq hr
  have hrepNat : n = q * (2*k - 1) + r := by
    rw [hq, hr]
    have h1 := Nat.div_add_mod (n-2) (2*k-1)
    rw [mul_comm] at h1
    omega
  have hrNat2 : 2 ≤ r := by rw [hr]; omega
  have hrNat3 : r ≤ 2*k := by
    rw [hr]
    have hlt := Nat.mod_lt (n-2) (show 0 < 2*k - 1 by omega)
    omega
  have hqle : q ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hmul : 2 * (2*k - 1) ≤ q * (2*k - 1) := Nat.mul_le_mul_right _ hcon
    omega
  have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
  have hnleI : (n : Int) ≤ 4 * (k : Int) - 3 := by
    have hh : ((n : Nat) : Int) ≤ (((4*k-3 : Nat)) : Int) := by exact_mod_cast hnle
    rw [Nat.cast_sub (by omega : 3 ≤ 4*k), Nat.cast_mul] at hh
    simp only [Nat.cast_ofNat] at hh
    exact hh
  have hf := aux_fl4 n
  rcases (show q = 0 ∨ q = 1 by omega) with hqcase | hqcase
  · have hqI0 : (q : Int) = 0 := by exact_mod_cast hqcase
    rw [hqI0] at hnI hgI
    simp at hnI
    have hf1 := hf.1
    rw [hnI] at hf1
    have hr3I : (3 : Int) ≤ (r : Int) := by
      rw [← hnI]
      exact_mod_cast hn3
    have hgoalI : ((fl4 n : Nat) : Int) < ((gval n k : Nat) : Int) := by
      nlinarith [hf1, hgI, mul_pos (show (0 : Int) < (r : Int) by linarith) (show (0 : Int) < (r : Int) - 2 by linarith)]
    exact_mod_cast hgoalI
  · have hqI1 : (q : Int) = 1 := by exact_mod_cast hqcase
    rw [hqI1] at hnI hgI
    have hrI' : (r : Int) ≤ 2 * (k : Int) - 2 := by linarith
    have hf1 := hf.1
    rw [hnI] at hf1
    have hprod : (0 : Int) ≤ (2 * (k : Int) - (r : Int) - 2) * (2 * (k : Int) - (r : Int) + 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hgoalI : ((fl4 n : Nat) : Int) < ((gval n k : Nat) : Int) := by
      nlinarith [hf1, hgI, hprod]
    exact_mod_cast hgoalI

/-- Proof step: at the two orders just below four times k the cactus value equals the bipartite Turan count. -/
def claim_8 : Prop :=
  ∀ k : Nat, 2 ≤ k → gval (4*k-2) k = fl4 (4*k-2) ∧ gval (4*k-1) k = fl4 (4*k-1)

theorem prove_claim_8 : claim_8 := by
  intro k hk
  have hq1 : (4*k-2-2)/(2*k-1) = 1 := by
    rw [show 4*k-2-2 = 4*k-4 by omega]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hr1 : (4*k-2-2)%(2*k-1)+2 = 2*k-1 := by
    rw [show 4*k-2-2 = 4*k-4 by omega]
    have hm : (4*k-4)%(2*k-1) = 2*k-3 := by
      rw [show 4*k-4 = (2*k-3) + (2*k-1)*1 by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hfl1 : fl4 (4*k-2) = (2*k-1) * (2*k-1) := by
    have e : 4*k - 2 = 2 * (2*k - 1) := by omega
    unfold fl4
    rw [e]
    have e2 : (2 * (2*k - 1)) * (2 * (2*k - 1)) = 4 * ((2*k - 1) * (2*k - 1)) := by ring
    rw [e2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  have hg1 : gval (4*k-2) k = Nat.choose (2*k) 2 + Nat.choose (2*k-1) 2 := by
    unfold gval
    rw [hq1, hr1]
    simp
  have hq2 : (4*k-1-2)/(2*k-1) = 1 := by
    rw [show 4*k-1-2 = 4*k-3 by omega]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hr2 : (4*k-1-2)%(2*k-1)+2 = 2*k := by
    rw [show 4*k-1-2 = 4*k-3 by omega]
    have hm : (4*k-3)%(2*k-1) = 2*k-2 := by
      rw [show 4*k-3 = (2*k-2) + (2*k-1)*1 by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hfl2 : fl4 (4*k-1) = (2*k-1) * (2*k-1) + (2*k-1) := by
    have e : 4*k - 1 = 2 * (2*k - 1) + 1 := by omega
    unfold fl4
    rw [e]
    have e2 : (2 * (2*k - 1) + 1) * (2 * (2*k - 1) + 1) = 4 * ((2*k - 1) * (2*k - 1) + (2*k - 1)) + 1 := by ring
    rw [e2, show 4 * ((2*k - 1) * (2*k - 1) + (2*k - 1)) + 1 = 1 + 4 * ((2*k - 1) * (2*k - 1) + (2*k - 1)) by ring, Nat.add_mul_div_left]
    · have hz : (1 : Nat) / 4 = 0 := by decide
      rw [hz, zero_add]
    · norm_num
  have hg2 : gval (4*k-1) k = Nat.choose (2*k) 2 + Nat.choose (2*k) 2 := by
    unfold gval
    rw [hq2, hr2]
    simp
  have hc1 := aux_choose2 (2*k)
  rw [Nat.cast_mul] at hc1
  simp only [Nat.cast_ofNat] at hc1
  have hc2 := aux_choose2 (2*k-1)
  rw [Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_mul] at hc2
  simp only [Nat.cast_ofNat, Nat.cast_one] at hc2
  constructor
  · rw [hg1, hfl1]
    have hgoalI : ((Nat.choose (2*k) 2 + Nat.choose (2*k-1) 2 : Nat) : Int) = (((2*k-1) * (2*k-1) : Nat) : Int) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_mul]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      ring_nf at hc1 hc2 ⊢
      linarith
    exact_mod_cast hgoalI
  · rw [hg2, hfl2]
    have hgoalI : ((Nat.choose (2*k) 2 + Nat.choose (2*k) 2 : Nat) : Int) = (((2*k-1) * (2*k-1) + (2*k-1) : Nat) : Int) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_mul]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      ring_nf at hc1 hc2 ⊢
      linarith
    exact_mod_cast hgoalI

/-- Proof step: from four times k onward the cactus value drops strictly below the bipartite Turan count. -/
def claim_9 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 4*k ≤ n → gval n k < fl4 n

theorem prove_claim_9 : claim_9 := by
  intro k n hk hn4
  set q := (n-2)/(2*k-1) with hq
  set r := (n-2)%(2*k-1)+2 with hr
  obtain ⟨hnI, hrI2, hrI3, hq0, hgNat, hgI⟩ := aux_gval_int hk (by omega) hq hr
  have hrepNat : n = q * (2*k - 1) + r := by
    rw [hq, hr]
    have h1 := Nat.div_add_mod (n-2) (2*k-1)
    rw [mul_comm] at h1
    omega
  have hrNat2 : 2 ≤ r := by rw [hr]; omega
  have hrNat3 : r ≤ 2*k := by
    rw [hr]
    have hlt := Nat.mod_lt (n-2) (show 0 < 2*k - 1 by omega)
    omega
  have hq2 : 2 ≤ q := by
    by_contra hcon
    push Not at hcon
    have hmul : q * (2*k - 1) ≤ 1 * (2*k - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
  have hqI : (2 : Int) ≤ (q : Int) := by exact_mod_cast hq2
  have hf := aux_fl4 n
  have hf2 := hf.2
  rw [hnI] at hf2
  have hA : (0 : Int) ≤ (q : Int) * (2 * (k : Int) - 1) * ((q : Int) - 2) * (2 * (k : Int) - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hq0 (by linarith)) (by linarith)) (by linarith)
  have hB : (0 : Int) ≤ ((q : Int) - 2) * (2 * (k : Int) - 1) * ((r : Int) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hC : (0 : Int) ≤ ((r : Int) - 2) * (2 * (k : Int) - (r : Int)) :=
    mul_nonneg (by linarith) (by linarith)
  have hE : (0 : Int) ≤ ((r : Int) - 2) * ((k : Int) - 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hgoalI : ((gval n k : Nat) : Int) < ((fl4 n : Nat) : Int) := by
    nlinarith [hf2, hgI, hA, hB, hC, hE]
  exact_mod_cast hgoalI

/-- Proof step: from four times k onward the first auxiliary count is strictly below the bipartite Turan count. -/
def claim_10 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 4*k ≤ n → h1val n k < fl4 n

theorem prove_claim_10 : claim_10 := by
  intro k n hk hn4
  have hkn : k ≤ n := by omega
  have hh1 := aux_h1val_int n k hkn
  have hf := aux_fl4 n
  have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
  have hnI : 4 * (k : Int) ≤ (n : Int) := by
    have hh : (((4*k : Nat)) : Int) ≤ ((n : Nat) : Int) := by exact_mod_cast hn4
    rw [Nat.cast_mul] at hh
    simp only [Nat.cast_ofNat] at hh
    exact hh
  have hF : (0 : Int) ≤ ((n : Int) - 4 * (k : Int)) * (n : Int) :=
    mul_nonneg (by linarith) (by linarith)
  have hgoalI : ((h1val n k : Nat) : Int) < ((fl4 n : Nat) : Int) := by
    nlinarith [hf.2, hh1, hF]
  exact_mod_cast hgoalI

/-- Proof step: the floor count in Lemma 2 always exceeds the Brandt threshold in the stated range. -/
def claim_11 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2*k+1 ≤ n →
    ((n : Real) - 1)^2/4 + 1 < ((fl4 n : Nat) : Real)

theorem prove_claim_11 : claim_11 := by
  intro k n hk hn
  have hf := aux_fl4_real n
  have hnI : (5 : Real) ≤ (n : Real) := by exact_mod_cast (show 5 ≤ n by omega)
  nlinarith [hf.1, hnI]

/-- Proof step in Lemma 2: cycles of all lengths up to the longest one, together with absence of the forbidden length, force the longest length to be small. -/
def claim_12 : Prop :=
  ∀ k n : Nat, 2 ≤ k → ∀ G : SimpleGraph (Fin n), ∀ ℓ : Nat,
    (∀ m : Nat, 3 ≤ m → m ≤ ℓ → HasCycleLen G m) → ¬ HasCycleLen G (2*k+1) → ℓ ≤ 2*k

theorem prove_claim_12 : claim_12 := by
  intro k n _hk G ℓ hcov hfree
  by_contra hcon
  push Not at hcon
  exact hfree (hcov (2*k+1) (by omega) (by omega))

/-- Proof step in the final deduction of Lemma 2: the special block form together with the order bound leaves only the two special orders. -/
def claim_13 : Prop :=
  ∀ k n s r : Nat, 2 ≤ k → 2 ≤ s → 2 ≤ r → r ≤ 2*k → (r = k ∨ r = k+1) →
    n = (s-1)*(2*k-1) + r → n < 4*k → (n = 3*k-1 ∨ n = 3*k)

theorem prove_claim_13 : claim_13 := by
  intro k n s r hk hs hr hr2 hrk hn hn4
  have hrk2 : k ≤ r := by rcases hrk with h | h <;> omega
  rcases eq_or_lt_of_le hs with hs2 | hs3
  · have hsE : s = 2 := hs2.symm
    subst hsE
    rcases hrk with h | h
    · left
      omega
    · right
      omega
  · have hmul : 2 * (2*k - 1) ≤ (s-1) * (2*k - 1) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Proof step in Theorem 1: merging two bipartite blocks into one bipartite block on the union gains edges. -/
def claim_14 : Prop :=
  ∀ a b : Nat, 5 ≤ a → 2 ≤ b → fl4 a + fl4 b < fl4 (a+b-1)

theorem prove_claim_14 : claim_14 := by
  intro a b ha hb
  have hf1 := aux_fl4 a
  have hf2 := aux_fl4 b
  have hf3 := aux_fl4 (a+b-1)
  have hcast : (((a + b - 1 : Nat)) : Int) = (a : Int) + (b : Int) - 1 := aux_cast_sub1 a b (by omega)
  rw [hcast] at hf3
  have haI : (5 : Int) ≤ (a : Int) := by exact_mod_cast ha
  have hbI : (2 : Int) ≤ (b : Int) := by exact_mod_cast hb
  have hprod : (0 : Int) ≤ ((a : Int) - 5) * ((b : Int) - 2) := mul_nonneg (by linarith) (by linarith)
  have hgoalI : ((fl4 a : Nat) : Int) + ((fl4 b : Nat) : Int) < ((fl4 (a+b-1) : Nat) : Int) := by
    nlinarith [hf1.1, hf2.1, hf3.2, hprod]
  exact_mod_cast hgoalI

/-- Proof steps in Theorem 1: the remaining block replacements all gain edges, in the five printed cases. -/
def claim_15 : Prop :=
  (∀ k a b : Nat, 2 ≤ k → 2*k+1 ≤ a → (b = 3*k-1 ∨ b = 3*k) →
    fl4 a + h1val b k < fl4 (a+b-1))
  ∧ (∀ k a b : Nat, 2 ≤ k → 2*k+1 ≤ a → 2 ≤ b → b ≤ 2*k →
    fl4 a + Nat.choose b 2 < fl4 (a+b-1))
  ∧ (∀ k a b : Nat, 2 ≤ k → (a = 3*k-1 ∨ a = 3*k) → (b = 3*k-1 ∨ b = 3*k) →
    h1val a k + h1val b k < fl4 (a+b-1))
  ∧ (∀ k a b : Nat, 2 ≤ k → (a = 3*k-1 ∨ a = 3*k) → k ≤ b → b ≤ 2*k →
    h1val a k + Nat.choose b 2 < fl4 (a+b-1))
  ∧ (∀ k a b : Nat, 2 ≤ k → (a = 3*k-1 ∨ a = 3*k) → 2 ≤ b → b ≤ k →
    h1val a k + Nat.choose b 2 < Nat.choose (2*k) 2 + Nat.choose (a + b - 2*k) 2)

theorem prove_claim_15 : claim_15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k a b hk ha hbcase
    have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
    have haI : 2 * (k : Int) + 1 ≤ (a : Int) := aux_cast_le_2mul_add ha
    have hf1 := aux_fl4 a
    have hf3 := aux_fl4 (a+b-1)
    have hkk : (0 : Int) ≤ ((k : Int) - 2) * (k : Int) := mul_nonneg (by linarith) (by linarith)
    rcases hbcase with rfl | rfl
    · have hh1 := aux_h1val_int (3*k-1) k (by omega)
      rw [Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul] at hh1
      simp only [Nat.cast_ofNat, Nat.cast_one] at hh1
      have hcast : (((a + (3*k-1) - 1 : Nat)) : Int) = (a : Int) + 3 * (k : Int) - 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a + (3*k-1)), Nat.cast_add, Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        ring_nf
      rw [hcast] at hf3
      have hprod : (0 : Int) ≤ ((a : Int) - (2 * (k : Int) + 1)) * (6 * (k : Int) - 4) :=
        mul_nonneg (by linarith) (by linarith)
      have hgoalI : ((fl4 a : Nat) : Int) + ((h1val (3*k-1) k : Nat) : Int) < ((fl4 (a+(3*k-1)-1) : Nat) : Int) := by
        nlinarith [hf1.1, hf3.2, hh1, hprod, hkk]
      exact_mod_cast hgoalI
    · have hh1 := aux_h1val_int (3*k) k (by omega)
      rw [Nat.cast_mul] at hh1
      simp only [Nat.cast_ofNat] at hh1
      have hcast : (((a + 3*k - 1 : Nat)) : Int) = (a : Int) + 3 * (k : Int) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a + 3*k), Nat.cast_add, Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [hcast] at hf3
      have hprod : (0 : Int) ≤ ((a : Int) - (2 * (k : Int) + 1)) * (6 * (k : Int) - 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hgoalI : ((fl4 a : Nat) : Int) + ((h1val (3*k) k : Nat) : Int) < ((fl4 (a+3*k-1) : Nat) : Int) := by
        nlinarith [hf1.1, hf3.2, hh1, hprod, hkk]
      exact_mod_cast hgoalI
  · intro k a b hk ha hb2 hb2k
    have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
    have haI : 2 * (k : Int) + 1 ≤ (a : Int) := aux_cast_le_2mul_add ha
    have hbI : (2 : Int) ≤ (b : Int) := by exact_mod_cast hb2
    have hb2I : (b : Int) ≤ 2 * (k : Int) := aux_cast_le_mul2 hb2k
    have hf1 := aux_fl4 a
    have hf3 := aux_fl4 (a+b-1)
    have hcast : (((a + b - 1 : Nat)) : Int) = (a : Int) + (b : Int) - 1 := aux_cast_sub1 a b (by omega)
    rw [hcast] at hf3
    have hc := aux_choose2 b
    have h3 : (0 : Int) ≤ ((a : Int) - ((b : Int) + 1)) * ((b : Int) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h4 : (0 : Int) ≤ ((b : Int) - 2) * ((b : Int) + 2) := mul_nonneg (by linarith) (by linarith)
    have hgoalI : ((fl4 a : Nat) : Int) + ((Nat.choose b 2 : Nat) : Int) < ((fl4 (a+b-1) : Nat) : Int) := by
      nlinarith [hf1.1, hf3.2, hc, h3, h4]
    exact_mod_cast hgoalI
  · intro k a b hk hacase hbcase
    have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
    have hkk : (0 : Int) ≤ ((k : Int) - 2) * (k : Int) := mul_nonneg (by linarith) (by linarith)
    have hf3 := aux_fl4 (a+b-1)
    rcases hacase with rfl | rfl <;> rcases hbcase with rfl | rfl
    · have hh1a := aux_h1val_int (3*k-1) k (by omega)
      rw [Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat, Nat.cast_one] at hh1a
      have hh1b := hh1a
      have hcast : (((3*k-1 + (3*k-1) - 1 : Nat)) : Int) = 6 * (k : Int) - 3 := by
        rw [Nat.cast_sub (by omega : 1 ≤ (3*k-1) + (3*k-1)), Nat.cast_add, Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        ring
      rw [hcast] at hf3
      have hgoalI : ((h1val (3*k-1) k : Nat) : Int) + ((h1val (3*k-1) k : Nat) : Int) < ((fl4 (3*k-1+(3*k-1)-1) : Nat) : Int) := by
        nlinarith [hf3.2, hh1a, hh1b, hkk]
      exact_mod_cast hgoalI
    · have hh1a := aux_h1val_int (3*k-1) k (by omega)
      rw [Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat, Nat.cast_one] at hh1a
      have hh1b := aux_h1val_int (3*k) k (by omega)
      rw [Nat.cast_mul] at hh1b
      simp only [Nat.cast_ofNat] at hh1b
      have hcast : (((3*k-1 + 3*k - 1 : Nat)) : Int) = 6 * (k : Int) - 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ (3*k-1) + 3*k), Nat.cast_add, Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        ring
      rw [hcast] at hf3
      have hgoalI : ((h1val (3*k-1) k : Nat) : Int) + ((h1val (3*k) k : Nat) : Int) < ((fl4 (3*k-1+3*k-1) : Nat) : Int) := by
        nlinarith [hf3.2, hh1a, hh1b, hkk]
      exact_mod_cast hgoalI
    · have hh1a := aux_h1val_int (3*k) k (by omega)
      rw [Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat] at hh1a
      have hh1b := aux_h1val_int (3*k-1) k (by omega)
      rw [Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul] at hh1b
      simp only [Nat.cast_ofNat, Nat.cast_one] at hh1b
      have hcast : (((3*k + (3*k-1) - 1 : Nat)) : Int) = 6 * (k : Int) - 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3*k + (3*k-1)), Nat.cast_add, Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        ring
      rw [hcast] at hf3
      have hgoalI : ((h1val (3*k) k : Nat) : Int) + ((h1val (3*k-1) k : Nat) : Int) < ((fl4 (3*k+(3*k-1)-1) : Nat) : Int) := by
        nlinarith [hf3.2, hh1a, hh1b, hkk]
      exact_mod_cast hgoalI
    · have hh1a := aux_h1val_int (3*k) k (by omega)
      rw [Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat] at hh1a
      have hh1b := hh1a
      have hcast : (((3*k + 3*k - 1 : Nat)) : Int) = 6 * (k : Int) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3*k + 3*k), Nat.cast_add, Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        ring
      rw [hcast] at hf3
      have hgoalI : ((h1val (3*k) k : Nat) : Int) + ((h1val (3*k) k : Nat) : Int) < ((fl4 (3*k+3*k-1) : Nat) : Int) := by
        nlinarith [hf3.2, hh1a, hh1b, hkk]
      exact_mod_cast hgoalI
  · intro k a b hk hacase hkb hb2k
    have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
    have hkbI : (k : Int) ≤ (b : Int) := by exact_mod_cast hkb
    have hb2I : (b : Int) ≤ 2 * (k : Int) := aux_cast_le_mul2 hb2k
    have hkk : (0 : Int) ≤ ((k : Int) - 2) * (k : Int) := mul_nonneg (by linarith) (by linarith)
    have hbkk : (0 : Int) ≤ (b : Int) * (k : Int) := mul_nonneg (by exact_mod_cast Nat.zero_le b) (by exact_mod_cast Nat.zero_le k)
    have hbk : (0 : Int) ≤ ((b : Int) - (k : Int)) * (k : Int) := mul_nonneg (by linarith) (by linarith)
    have h1 : (0 : Int) ≤ (2 * (k : Int) - (b : Int)) * ((b : Int) - (k : Int)) := mul_nonneg (by linarith) (by linarith)
    have hc := aux_choose2 b
    have hf3 := aux_fl4 (a+b-1)
    rcases hacase with rfl | rfl
    · have hh1a := aux_h1val_int (3*k-1) k (by omega)
      rw [Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat, Nat.cast_one] at hh1a
      have hcast : (((3*k-1 + b - 1 : Nat)) : Int) = (3 * (k : Int) - 1 + (b : Int) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ (3*k-1) + b), Nat.cast_add, Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [hcast] at hf3
      have hgoalI : ((h1val (3*k-1) k : Nat) : Int) + ((Nat.choose b 2 : Nat) : Int) < ((fl4 (3*k-1+b-1) : Nat) : Int) := by
        nlinarith [hf3.2, hh1a, hc, h1, hbk, hbkk, hkk, sq_nonneg ((b : Int))]
      exact_mod_cast hgoalI
    · have hh1a := aux_h1val_int (3*k) k (by omega)
      rw [Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat] at hh1a
      have hcast : (((3*k + b - 1 : Nat)) : Int) = (3 * (k : Int) + (b : Int) - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3*k + b), Nat.cast_add, Nat.cast_mul]
        simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [hcast] at hf3
      have hgoalI : ((h1val (3*k) k : Nat) : Int) + ((Nat.choose b 2 : Nat) : Int) < ((fl4 (3*k+b-1) : Nat) : Int) := by
        nlinarith [hf3.2, hh1a, hc, h1, hbk, hbkk, hkk, sq_nonneg ((b : Int))]
      exact_mod_cast hgoalI
  · intro k a b hk hacase hb2 hbk
    have hkI : (2 : Int) ≤ (k : Int) := by exact_mod_cast hk
    have hbI : (2 : Int) ≤ (b : Int) := by exact_mod_cast hb2
    have hbkI : (b : Int) ≤ (k : Int) := by exact_mod_cast hbk
    have hcb := aux_choose2 b
    have hc2k := aux_choose2 (2*k)
    rw [Nat.cast_mul] at hc2k
    simp only [Nat.cast_ofNat] at hc2k
    rcases hacase with rfl | rfl
    · rw [show (3*k-1) + b - 2*k = (k-1) + b by omega]
      have hh1a := aux_h1val_int (3*k-1) k (by omega)
      rw [Nat.cast_sub (show 1 ≤ 3*k by omega), Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat, Nat.cast_one] at hh1a
      have hcidx := aux_choose2 ((k-1) + b)
      rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ k by omega)] at hcidx
      simp only [Nat.cast_one] at hcidx
      have hprod : (0 : Int) < ((b : Int) - 1) * ((k : Int) - 1) := mul_pos (by linarith) (by linarith)
      have hgoalI : ((h1val (3*k-1) k : Nat) : Int) + ((Nat.choose b 2 : Nat) : Int)
          < ((Nat.choose (2*k) 2 : Nat) : Int) + ((Nat.choose ((k-1)+b) 2 : Nat) : Int) := by
        nlinarith [hh1a, hcb, hc2k, hcidx, hprod]
      exact_mod_cast hgoalI
    · rw [show 3*k + b - 2*k = k + b by omega]
      have hh1a := aux_h1val_int (3*k) k (by omega)
      rw [Nat.cast_mul] at hh1a
      simp only [Nat.cast_ofNat] at hh1a
      have hcidx := aux_choose2 (k + b)
      rw [Nat.cast_add] at hcidx
      have hprod : (0 : Int) < 2 * (k : Int) * ((b : Int) - 1) := mul_pos (by linarith) (by linarith)
      have hdiff : 2 * ((Nat.choose (2*k) 2 : Nat) : Int) + 2 * ((Nat.choose (k+b) 2 : Nat) : Int)
          - (2 * ((h1val (3*k) k : Nat) : Int) + 2 * ((Nat.choose b 2 : Nat) : Int))
          = 2 * (k : Int) * ((b : Int) - 1) := by
        linear_combination hc2k + hcidx - hh1a - hcb
      have hgoalI : ((h1val (3*k) k : Nat) : Int) + ((Nat.choose b 2 : Nat) : Int)
          < ((Nat.choose (2*k) 2 : Nat) : Int) + ((Nat.choose (k+b) 2 : Nat) : Int) := by
        linarith [hdiff, hprod]
      exact_mod_cast hgoalI

/-- Proof step: the two part sizes of the balanced complete bipartite graph multiply to the floor count. -/
def claim_16 : Prop :=
  ∀ n : Nat, (n - n/2) * (n/2) = fl4 n

theorem prove_claim_16 : claim_16 := by
  intro n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h1 : n / 2 = m := by omega
    have h2 : n * n = 4 * (m * m) := by rw [hm]; ring
    unfold fl4
    rw [h1, h2]
    have h3 : n - m = m := by omega
    rw [h3, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  · have h1 : n / 2 = m := by omega
    have h2 : n * n = 4 * (m * (m+1)) + 1 := by rw [hm]; ring
    unfold fl4
    rw [h1, h2]
    have h3 : n - m = m + 1 := by omega
    rw [h3, show 4 * (m * (m+1)) + 1 = 1 + 4 * (m * (m+1)) by ring, Nat.add_mul_div_left]
    · have hz : (1 : Nat) / 4 = 0 := by decide
      rw [hz, zero_add, mul_comm]
    · norm_num

/-- Proof step: in the middle range the cactus value is the sum of the two printed block clique counts. -/
def claim_17 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2*k+1 ≤ n → n ≤ 4*k-1 →
    gval n k = Nat.choose (2*k) 2 + Nat.choose (n - 2*k + 1) 2

theorem prove_claim_17 : claim_17 := by
  intro k n hk hn1 hn2
  have hq1 : (n-2)/(2*k-1) = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hr1 : (n-2)%(2*k-1)+2 = n - 2*k + 1 := by
    have hm : (n-2)%(2*k-1) = n - 2*k - 1 := by
      rw [show n-2 = (n - 2*k - 1) + (2*k - 1)*1 by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  unfold gval
  rw [hq1, hr1]
  simp

end Audit.A3006
