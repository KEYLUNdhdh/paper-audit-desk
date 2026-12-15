import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3871

open Set

/-- Rate-latency service curve beta(t) = max(0, R*(t-T)). -/
def beta (R T t : ℝ) : ℝ := max 0 (R * (t - T))

/-- Right limit of f at t: infimum of the values of f strictly to the right of t. -/
noncomputable def rightLim (f : ℝ → ℝ) (t : ℝ) : ℝ := sInf (f '' Ioi t)

/-- Supremum of g over the nonnegative reals, valued in EReal (may be top). -/
noncomputable def supNonneg (g : ℝ → ℝ) : EReal :=
  ⨆ t : {t : ℝ // 0 ≤ t}, (g t : EReal)

/-- A FIFO system as in Section II of the paper. Packets are numbered by order of
    arrival; A n is the arrival time of packet n, Q n the time packet n is selected
    for transmission, l n its length. The FIFO assumption means Q n <= Q (n+1);
    numbering by arrival order means A n <= A (n+1). I(t) and O(t) are the numbers
    of bits arrived and served strictly before time t. hserv is the service-curve
    inequality. hIpacket formalizes packetized input with the smallest-index
    characterization used in the proof of Lemma 1: m is the smallest index with
    s <= A m (all earlier arrival times are < s) and I s is the sum of the lengths
    of those earlier packets. -/
structure FIFOsys where
  c : ℝ
  R : ℝ
  T : ℝ
  l : ℕ → ℝ
  A : ℕ → ℝ
  Q : ℕ → ℝ
  I : ℝ → ℝ
  O : ℝ → ℝ
  hc : 0 < c
  hR : 0 < R
  hRc : R ≤ c
  hl : ∀ k, 0 < l k
  hAnonneg : ∀ n, 0 ≤ A n
  hQnonneg : ∀ n, 0 ≤ Q n
  hAmono : Monotone A
  hQmono : Monotone Q
  hO : ∀ n, O (Q n) = (Finset.range n).sum l
  hserv : ∀ t ≥ 0, ∃ s ∈ Set.Icc 0 t, O t ≥ I s + beta R T (t - s)
  hIpacket : ∀ s ≥ 0, ∃ m, (∀ k < m, A k < s) ∧ s ≤ A m ∧
    I s = (Finset.range m).sum l

/-- A FIFO system with arrival curve alpha and departure times D. hmaxplus is the
    max-plus representation of the arrival curve (Eq. 5), and D n = Q n + l n / c
    is the departure time of packet n. -/
structure FIFOsysExt extends FIFOsys where
  alpha : ℝ → ℝ
  hαmono : Monotone alpha
  hmaxplus : ∀ m n, m ≤ n → (Finset.Ico m n).sum l + l n ≤ rightLim alpha (A n - A m)
  D : ℕ → ℝ
  hD : ∀ n, D n = Q n + l n / c

/-- The network-calculus delay bound Delta = T + sup_{t>=0}(alpha(t)/R - t). -/
noncomputable def deltaBound (S : FIFOsysExt) : EReal :=
  (S.T : EReal) + supNonneg (fun t => S.alpha t / S.R - t)

/-- Theorem 1: improved per-packet response-time bound at a FIFO system. -/
def claim_1 : Prop :=
  ∀ (S : FIFOsysExt) (n : ℕ),
    ((S.D n - S.A n : ℝ) : EReal) ≤
      deltaBound S + ((((S.l n) / S.c - (S.l n) / S.R : ℝ) : EReal))

/-- Lemma 1: existence of a dominating packet index. -/
def claim_2 : Prop :=
  ∀ (S : FIFOsys) (n : ℕ),
    ∃ m ≤ n, beta S.R S.T (S.Q n - S.A m) ≤ (Finset.Ico m n).sum S.l

/-- Lemma 2: the right limit does not change the supremum bound. -/
def claim_3 : Prop :=
  ∀ (f : ℝ → ℝ), Monotone f → ∀ (R : ℝ), 0 < R →
    supNonneg (fun t => rightLim f t - R * t) = supNonneg (fun t => f t - R * t)

/-- Theorem 2: tightness of the improved delay bound. -/
def claim_4 : Prop :=
  ∀ (R T Lmax c l : ℝ) (alpha : ℝ → ℝ),
    0 < R → 0 < Lmax → 0 < c → R ≤ c → 0 < l → l ≤ Lmax →
    Monotone alpha →
    ConcaveOn ℝ (Set.Ici 0) alpha →
    rightLim alpha 0 ≥ Lmax →
    supNonneg (fun t => alpha t / R - t) ≠ ⊤ →
    ∃ (S : FIFOsysExt),
      S.R = R ∧ S.T = T ∧ S.c = c ∧ S.alpha = alpha ∧
      (∀ k, S.l k ≤ Lmax) ∧
      (∃ n : ℕ, S.l n = l ∧
        ((S.D n - S.A n : ℝ) : EReal) = deltaBound S + (((l / S.c - l / S.R : ℝ) : EReal)))

end Audit.A3871
