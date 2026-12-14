import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526

open Finset BigOperators

/-- All k-element subsets of {1, ..., n}. -/
def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k

/-- A matching in F is a subfamily of pairwise disjoint sets. -/
def isMatching (F M : Finset (Finset ℕ)) : Prop :=
  M ⊆ F ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

/-- Matching number nu(F): maximum cardinality of a matching in F. -/
noncomputable def matchNum (F : Finset (Finset ℕ)) : ℕ :=
  (F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)).sup Finset.card

/-- Maximum size m(n, k, s) of a k-graph on [n] with nu(F) < s + 1. -/
noncomputable def emcMax (n k s : ℕ) : ℕ :=
  ((kSubsets n k).powerset.filter (fun F => matchNum F < s + 1)).sup Finset.card

/-- Shifting order A ≺ B on k-sets: distinct k-sets with a_i ≤ b_i in increasing order. -/
def shiftLt (A B : Finset ℕ) : Prop :=
  ∃ (k : ℕ) (hA : A.card = k) (hB : B.card = k),
    A ≠ B ∧ ∀ i : Fin k, A.orderEmbOfFin hA i ≤ B.orderEmbOfFin hB i

/-- Initial (shifted) k-uniform family on [n]. -/
def isInitial (n k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F ⊆ kSubsets n k ∧ ∀ G A, A ∈ F → G ⊆ Finset.Icc 1 n → shiftLt G A → G ∈ F

/-- Immediate shadow ∂G of a k-graph G. -/
def shadow (k : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion (fun A => A.powersetCard (k - 1))

/-- Slice F(S) := {A \ S : A ∈ F, A ∩ [s+1] = S}. -/
def slice (s : ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = S)).image (fun A => A \ S)

/-- Largest i with 1 ≤ i < k and |F ∩ [i(s+1)-1]| ≥ i + 1 (0 if none). -/
def iIndex (k s : ℕ) (F : Finset ℕ) : ℕ :=
  ((Finset.Ico 1 k).filter (fun i => i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)).sup id

/-- Tail T(F) := F \ [i_F(s+1)-1]. -/
def tail (k s : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F \ Finset.Icc 1 (iIndex k s F * (s + 1) - 1)

/-- Subfamily G_i of sets with i_F = i. -/
def partGi (k s i : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.filter (fun F => iIndex k s F = i)

/-- Restricted shadow ∂_res H := {F' ∈ ∂H : ∃ F ∈ H, T(F) ⊆ F' ⊆ F}. -/
def resShadow (k s : ℕ) (H : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (shadow k H).filter (fun F' => ∃ F ∈ H, tail k s F ⊆ F' ∧ F' ⊆ F)

/-- Subfamily G_+[T] := {F ∈ G : T(F) = T}. -/
def partGPlusT (k s : ℕ) (G : Finset (Finset ℕ)) (T : Finset ℕ) : Finset (Finset ℕ) :=
  G.filter (fun F => tail k s F = T)

-- ==================== CLAIMS (CLUSTER 1) ====================

/-- Lemma 3 (Frankl): Shifting preserves size and does not increase matching number. -/
def claim_3 : Prop :=
  ∀ m k : ℕ, ∀ F₀ : Finset (Finset ℕ), F₀ ⊆ kSubsets m k →
    ∃ F : Finset (Finset ℕ), isInitial m k F ∧ F.card = F₀.card ∧ matchNum F ≤ matchNum F₀

/-- Proposition 4: Initial F with nu(F) ≤ s avoids (s+1, ..., k(s+1)) and satisfies (6). -/
def claim_4 : Prop :=
  ∀ m k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial m k F → matchNum F ≤ s →
      ((Finset.Icc 1 k).image (fun j => j * (s + 1))) ∉ F ∧
      ∀ A ∈ F, ∃ i, 1 ≤ i ∧ i ≤ k ∧ i ≤ (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

/-- Lemma 5 (Frankl): s * |∂F(∅)| ≥ |F(∅)| for initial F with nu(F) ≤ s. -/
def claim_5 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial n k F → matchNum F ≤ s →
      (slice s F ∅).card ≤ s * (shadow k (slice s F ∅)).card

/-- Proposition 6: nu(∂F(∅)) ≤ s for initial F with nu(F) ≤ s. -/
def claim_6 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial n k F → matchNum F ≤ s →
      matchNum (shadow k (slice s F ∅)) ≤ s

/-- Corollary 7: for initial G ⊆ ([m] choose k) with k ≥ 2 and nu(∂G) ≤ s, every F ∈ G has 1 ≤ i < k with |F ∩ [i(s+1)-1]| ≥ i+1. -/
def claim_7 : Prop :=
  ∀ m k s : ℕ, 2 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
    isInitial m k G → matchNum (shadow k G) ≤ s →
      ∀ F ∈ G, ∃ i, 1 ≤ i ∧ i < k ∧ i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

/-- Lemma 8: |∂_res G_i| ≥ (i+1)/(is) * |G_i| and ∂_res G_i are pairwise disjoint. -/
def claim_8 : Prop :=
  ∀ m k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
    isInitial m k G → matchNum (shadow k G) ≤ s →
      (∀ i, 1 ≤ i → i < k →
        ((resShadow k s (partGi k s i G)).card : ℝ) ≥
          ((i + 1 : ℝ) / ((i * s : ℕ) : ℝ)) * ((partGi k s i G).card : ℝ)) ∧
      (∀ i j, 1 ≤ i → i < k → 1 ≤ j → j < k → i ≠ j →
        Disjoint (resShadow k s (partGi k s i G)) (resShadow k s (partGi k s j G)))

/-- Claim 9: ∂_res G_+[T] and ∂_res G_+[T'] are disjoint for T ≠ T'. -/
def claim_9 : Prop :=
  ∀ m k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
    isInitial m k G → matchNum (shadow k G) ≤ s →
      ∀ T T' : Finset ℕ, T ⊆ Finset.Icc 1 m → T' ⊆ Finset.Icc 1 m → T ≠ T' →
        Disjoint (resShadow k s (partGPlusT k s G T)) (resShadow k s (partGPlusT k s G T'))

/-- All ordered t-matchings of l-subsets of [m]. -/
def tMatchingSpace (m l t : ℕ) : Finset (Fin t → Finset ℕ) :=
  (Fintype.piFinset (fun _ : Fin t => kSubsets m l)).filter
    (fun B => ∀ i j : Fin t, i ≠ j → Disjoint (B i) (B j))

/-- Indicator eta_i of whether the i-th set of a t-matching belongs to G. -/
def etaInd {t : ℕ} (G : Finset (Finset ℕ)) (i : Fin t) (B : Fin t → Finset ℕ) : ℝ :=
  if B i ∈ G then 1 else 0

/-- Intersection size eta = |G ∩ B| for a t-matching B. -/
def etaRV {t : ℕ} (G : Finset (Finset ℕ)) (B : Fin t → Finset ℕ) : ℝ :=
  ((G ∩ Finset.univ.image B).card : ℝ)

/-- Uniform expectation over a finite sample space Omega. -/
noncomputable def unifExp {α : Type*} (Ω : Finset α) (X : α → ℝ) : ℝ :=
  (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)

/-- Uniform probability of an event P over a finite sample space Omega. -/
noncomputable def unifProb {α : Type*} (Ω : Finset α) (P : α → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred P) Ω).card : ℝ) / (Ω.card : ℝ)

/-- Uniform covariance Cov[X, Y] = E[(X - E[X])(Y - E[Y])] over Omega. -/
noncomputable def unifCov {α : Type*} (Ω : Finset α) (X Y : α → ℝ) : ℝ :=
  unifExp Ω (fun ω => (X ω - unifExp Ω X) * (Y ω - unifExp Ω Y))

/-- Lemma 10: Expectation and Chebyshev concentration for |G ∩ B| over uniform t-matchings. -/
def claim_10 : Prop :=
  ∀ m l t : ℕ, 1 ≤ l → 1 ≤ t → t * l ≤ m → ∀ G : Finset (Finset ℕ), G ⊆ kSubsets m l →
    let Ω := tMatchingSpace m l t
    let α : ℝ := (G.card : ℝ) / ((Nat.choose m l : ℕ) : ℝ)
    unifExp Ω (etaRV G) = α * (t : ℝ) ∧
    ∀ β : ℝ, 0 < β →
      unifProb Ω (fun B => β * (t : ℝ) ≤ |etaRV G B - α * (t : ℝ)|) ≤
        2 * α * (1 - α) / (β ^ 2 * (t : ℝ))

/-- Proposition 11: Covariance bound |Cov[eta_i, eta_j]| ≤ alpha(1-alpha)/(t-1) for i ≠ j. -/
def claim_11 : Prop :=
  ∀ m l t : ℕ, t * l ≤ m → ∀ G : Finset (Finset ℕ), G ⊆ kSubsets m l →
    let Ω := tMatchingSpace m l t
    let α : ℝ := (G.card : ℝ) / ((Nat.choose m l : ℕ) : ℝ)
    ∀ i j : Fin t, i ≠ j →
      |unifCov Ω (etaInd G i) (etaInd G j)| ≤ α * (1 - α) / ((t : ℝ) - 1)

/-- Candidate extremal families A_i(n, k, s) from Eq. (1). -/
def extremalFam (n k s i : ℕ) : Finset (Finset ℕ) :=
  (kSubsets n k).filter (fun A => i ≤ (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)

/-- Section 1, Eq. (1)-(3): matching number s for A_i and exact sizes of A_1, A_k. -/
def claim_25 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    (∀ i, 1 ≤ i → i ≤ k → matchNum (extremalFam n k s i) = s) ∧
    (extremalFam n k s 1).card = Nat.choose n k - Nat.choose (n - s) k ∧
    (extremalFam n k s 1).card = ∑ j ∈ Finset.Icc 1 s, Nat.choose (n - j) (k - 1) ∧
    (extremalFam n k s k).card = Nat.choose (k * (s + 1) - 1) k

/-- Cross-dependent families F_1, ..., F_{s+1}: no pairwise disjoint selection. -/
def isCrossDependent {s : ℕ} (F : Fin (s + 1) → Finset (Finset ℕ)) : Prop :=
  ¬ ∃ f : Fin (s + 1) → Finset ℕ, (∀ i, f i ∈ F i) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j))

/-- Nested families F_1 ⊇ F_2 ⊇ ... ⊇ F_{s+1}. -/
def isNested {s : ℕ} (F : Fin (s + 1) → Finset (Finset ℕ)) : Prop :=
  ∀ i j : Fin (s + 1), i ≤ j → F j ⊆ F i

/-- Lemma 18: Pointwise t-matching upper bounds (15) and (16) for cross-dependent nested families. -/
def claim_16 : Prop :=
  ∀ (s l t : ℕ) (x q : ℝ) (Y : Finset ℕ) (F : Fin (s + 1) → Finset (Finset ℕ))
    (B : Finset (Finset ℕ)),
    1 ≤ x → x ≤ (s : ℝ) + 1 → 1 ≤ q → q ≤ (s : ℝ) + 1 →
    (s : ℝ) + x + 1 ≤ (t : ℝ) → t * l ≤ Y.card →
    (∀ i, F i ⊆ Y.powersetCard l) → isCrossDependent F → isNested F →
    B ⊆ Y.powersetCard l → B.card = t → (∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C) →
    (x ≤ ((B ∩ F (Fin.last s)).card : ℝ) →
      (∑ i : Fin s, ((B ∩ F i.castSucc).card : ℝ)) + q * ((B ∩ F (Fin.last s)).card : ℝ) ≤
        (s : ℝ) * (t : ℝ) + q * ((B ∩ F (Fin.last s)).card : ℝ) - (s : ℝ) * x) ∧
    (((B ∩ F (Fin.last s)).card : ℝ) ≤ x →
      (∑ i : Fin s, ((B ∩ F i.castSucc).card : ℝ)) + q * ((B ∩ F (Fin.last s)).card : ℝ) ≤
        (s : ℝ) * (t : ℝ) - ((B ∩ F (Fin.last s)).card : ℝ) *
          (x - q * ((B ∩ F (Fin.last s)).card : ℝ) / ((s : ℝ) + 1)))

/-- Equation (4): Universal bound m(n,k,s) ≤ s * C(n-1, k-1). -/
def claim_26 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    emcMax n k s ≤ s * Nat.choose (n - 1) (k - 1)

/-- Recursion in the proof of Theorem 14: m(n,k,s) ≤ m(n-1,k,s) + m(n-1,k-1,s). -/
def claim_27 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    emcMax n k s ≤ emcMax (n - 1) k s + emcMax (n - 1) (k - 1) s

-- ==================== FRACTIONAL MATCHING & DIRAC DEFINITIONS ====================

/-- Fractional matching w : F → [0, 1] with vertex loads ≤ 1 on [n]. -/
def isFracMatching (n : ℕ) (F : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Prop :=
  (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) ∧
  (∀ A, A ∉ F → w A = 0) ∧
  ∀ i ∈ Finset.Icc 1 n, (∑ A ∈ F.filter (fun A => i ∈ A), w A) ≤ 1

/-- Fractional matching number nu*(F) = sup of sum w(A) over fractional matchings in F. -/
noncomputable def fracMatchNum (n : ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  sSup {t : ℝ | ∃ w, isFracMatching n F w ∧ t = ∑ A ∈ F, w A}

/-- Maximum size m*(n, k, s) of F ⊆ ([n] choose k) with nu*(F) < s + 1 (real threshold s). -/
noncomputable def emcFracMaxR (n k : ℕ) (s : ℝ) : ℕ :=
  (@Finset.filter _ (fun F => fracMatchNum n F < s + 1) (Classical.decPred _)
    (kSubsets n k).powerset).sup Finset.card

/-- Maximum size m*(n, k, s) for natural s. -/
noncomputable def emcFracMax (n k s : ℕ) : ℕ :=
  emcFracMaxR n k (s : ℝ)

/-- Minimum d-degree delta_d(F) = min_{S ∈ ([n] choose d)} |{A ∈ F : S ⊆ A}|. -/
noncomputable def minDeg (n d : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  if h : (kSubsets n d).Nonempty then
    (kSubsets n d).inf' h (fun S => (F.filter (fun A => S ⊆ A)).card)
  else 0

/-- Dirac threshold m_d(n, k, s) = max { delta_d(F) : F ⊆ ([n] choose k), nu(F) < s + 1 }. -/
noncomputable def diracMax (n k d s : ℕ) : ℕ :=
  ((kSubsets n k).powerset.filter (fun F => matchNum F < s + 1)).sup (minDeg n d)

/-- Fractional Dirac threshold m_d*(n, k, s) with real threshold s: nu*(F) < s + 1. -/
noncomputable def diracFracMaxR (n k d : ℕ) (s : ℝ) : ℕ :=
  (@Finset.filter _ (fun F => fracMatchNum n F < s + 1) (Classical.decPred _)
    (kSubsets n k).powerset).sup (minDeg n d)

/-- Fractional Dirac threshold m_d*(n, k, s) for natural s. -/
noncomputable def diracFracMax (n k d s : ℕ) : ℕ :=
  diracFracMaxR n k d (s : ℝ)

/-- Asymptotic fractional Dirac threshold c_x^* = limsup_{n→∞} m_d^*(n,k,xn) / C(n-d, k-d). -/
noncomputable def cStar (k d : ℕ) (x : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ => (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ))
    Filter.atTop

/-- Proposition 20: m_d^*(n, k, s) ≤ m^*(n - d, k - d, s). -/
def claim_17 : Prop :=
  ∀ n k d s : ℕ, 1 ≤ k → 1 ≤ s → d < k → k * (s + 1) ≤ n →
    diracFracMax n k d s ≤ emcFracMax (n - d) (k - d) s

/-- Corollary 23 (as printed): exact fractional Dirac threshold m_d*(n, k, s) = C(n-d, k-d) - C(n-s-d, k-d) for 1 ≤ d ≤ k - 1, s ≤ n/k, and n - d ≥ (5/3)(k - d)s - (2/3)s. -/
def claim_19 : Prop :=
  ∃ s₀ : ℕ, ∀ n k s d : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → s₀ ≤ s → 1 ≤ d → d ≤ k - 1 →
    (s : ℝ) ≤ (n : ℝ) / (k : ℝ) →
    ((5 : ℝ) / 3) * ((k : ℝ) - (d : ℝ)) * (s : ℝ) - ((2 : ℝ) / 3) * (s : ℝ) ≤ (n : ℝ) - (d : ℝ) →
    diracFracMax n k d s = Nat.choose (n - d) (k - d) - Nat.choose (n - s - d) (k - d)

/-- Lemma 30: c_x^* is monotone and continuous on [0, 1/k). -/
def claim_23 : Prop :=
  ∀ k d : ℕ, 1 ≤ k → d < k →
    MonotoneOn (cStar k d) (Set.Ico 0 (1 / (k : ℝ))) ∧
    ContinuousOn (cStar k d) (Set.Ico 0 (1 / (k : ℝ)))

-- ==================== HELPER LEMMAS FOR CLUSTER 1 ====================

private theorem matchNum_le_iff {F : Finset (Finset ℕ)} {s : ℕ} :
    matchNum F ≤ s ↔ ∀ M, isMatching F M → M.card ≤ s := by
  unfold matchNum isMatching
  rw [Finset.sup_le_iff]
  constructor
  · intro h M ⟨hMF, hdisj⟩
    exact h M (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMF, hdisj⟩)
  · intro h M hM
    rcases Finset.mem_filter.mp hM with ⟨hMF, hdisj⟩
    exact h M ⟨Finset.mem_powerset.mp hMF, hdisj⟩

private theorem card_le_matchNum {F M : Finset (Finset ℕ)} (hM : isMatching F M) :
    M.card ≤ matchNum F := by
  unfold matchNum
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM.2⟩)

private theorem card_le_emcMax {n k s : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ kSubsets n k) (hnu : matchNum F < s + 1) :
    F.card ≤ emcMax n k s := by
  unfold emcMax
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hnu⟩)

private theorem exists_emcMax_family (n k s : ℕ) :
    ∃ F : Finset (Finset ℕ), F ⊆ kSubsets n k ∧ matchNum F ≤ s ∧ F.card = emcMax n k s := by
  have hne : ((kSubsets n k).powerset.filter (fun F => matchNum F < s + 1)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    have h0 : matchNum ∅ ≤ 0 := matchNum_le_iff.mpr (fun M hM => by
      have := Finset.subset_empty.mp hM.1; subst this; simp)
    omega
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rcases Finset.mem_filter.mp hFmem with ⟨hFsub, hFnu⟩
  exact ⟨F, Finset.mem_powerset.mp hFsub, Nat.lt_succ_iff.mp hFnu, hFmax.symm⟩

private theorem mem_kSubsets {n k : ℕ} {A : Finset ℕ} :
    A ∈ kSubsets n k ↔ A ⊆ Finset.Icc 1 n ∧ A.card = k := by
  simp [kSubsets, Finset.mem_powersetCard]

private theorem shiftLt_of_replace {A : Finset ℕ} {a b : ℕ}
    (hb : b ∈ A) (ha : a ∉ A) (hab : a < b) :
    shiftLt (insert a (A.erase b)) A := by
  set B := insert a (A.erase b)
  have hcard : B.card = A.card := by
    have h1 : a ∉ A.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hb]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hb⟩)
  have hne : B ≠ A := by
    intro h
    have : a ∈ A := h ▸ Finset.mem_insert_self a _
    exact ha this
  refine ⟨A.card, hcard, rfl, hne, ?_⟩
  intro idx
  by_contra hlt
  push_neg at hlt
  set x := A.orderEmbOfFin rfl idx
  set y := B.orderEmbOfFin hcard idx
  have hxy : x < y := hlt
  -- Count elements of A ≤ x vs elements of B < y
  have hAcount : (A.filter (· ≤ x)).card = idx.1 + 1 := by
    have hbij : (A.filter (· ≤ x)) = (Finset.univ.filter (fun j : Fin A.card => j ≤ idx)).image (A.orderEmbOfFin rfl) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzA, hzx⟩
        have hmem : z ∈ Set.range (A.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hzA
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, (A.orderEmbOfFin rfl).le_iff_le.mp hzx, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem A rfl j, (A.orderEmbOfFin rfl).monotone hji⟩
    rw [hbij, Finset.card_image_of_injective _ (A.orderEmbOfFin rfl).injective]
    rw [show Finset.univ.filter (fun j : Fin A.card => j ≤ idx) = Finset.Iic idx by ext; simp]
    simp [Fin.card_Iic]
  have hBcount : (B.filter (· < y)).card = idx.1 := by
    have hbij : (B.filter (· < y)) = (Finset.univ.filter (fun j : Fin A.card => j < idx)).image (B.orderEmbOfFin hcard) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzB, hzy⟩
        have hmem : z ∈ Set.range (B.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hzB
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, (B.orderEmbOfFin hcard).lt_iff_lt.mp hzy, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem B hcard j, (B.orderEmbOfFin hcard).strictMono hji⟩
    rw [hbij, Finset.card_image_of_injective _ (B.orderEmbOfFin hcard).injective]
    rw [show Finset.univ.filter (fun j : Fin A.card => j < idx) = Finset.Iio idx by ext; simp]
    simp [Fin.card_Iio]
  -- Show (A.filter (· ≤ x)).card ≤ (B.filter (· < y)).card, contradiction!
  have hle : (A.filter (· ≤ x)).card ≤ (B.filter (· < y)).card := by
    by_cases hbx : b ≤ x
    · have hsub : insert a ((A.filter (· ≤ x)).erase b) ⊆ B.filter (· < y) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hza | hz'
        · subst hza; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self z _, by omega⟩
        · rcases Finset.mem_erase.mp hz' with ⟨hzb, hzA⟩
          rcases Finset.mem_filter.mp hzA with ⟨hzA', hzx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzA'⟩), by omega⟩
      have hcard_eq : (insert a ((A.filter (· ≤ x)).erase b)).card = (A.filter (· ≤ x)).card := by
        have hnot : a ∉ (A.filter (· ≤ x)).erase b := fun h =>
          ha (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        have hmem : b ∈ A.filter (· ≤ x) := Finset.mem_filter.mpr ⟨hb, hbx⟩
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hmem⟩)
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    · -- b > x, so every element of A.filter (· ≤ x) is ≠ b, hence in B.filter (· < y)
      have hsub : A.filter (· ≤ x) ⊆ B.filter (· < y) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzA, hzx⟩
        have hzb : z ≠ b := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzb, hzA⟩), by omega⟩
      exact Finset.card_le_card hsub
  omega

-- Single (i,j)-shift on a set and on a family
private def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

private def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∉ F then shiftSet i j A else A)

private theorem shiftSet_card {i j : ℕ} {A : Finset ℕ} : (shiftSet i j A).card = A.card := by
  unfold shiftSet
  split_ifs with h
  · have hnot : i ∉ A.erase j := fun hm => h.2 (Finset.mem_of_mem_erase hm)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem h.1]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, h.1⟩)
  · rfl

private theorem shiftSet_subset_Icc {m i j : ℕ} {A : Finset ℕ}
    (hi : i ∈ Finset.Icc 1 m) (hA : A ⊆ Finset.Icc 1 m) :
    shiftSet i j A ⊆ Finset.Icc 1 m := by
  unfold shiftSet
  split_ifs with h
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hi
    · exact hA (Finset.mem_of_mem_erase hx')
  · exact hA

private theorem shiftFam_subset {m k i j : ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ Finset.Icc 1 m) (hF : F ⊆ kSubsets m k) :
    shiftFam i j F ⊆ kSubsets m k := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hAF, rfl⟩
  have hAk := mem_kSubsets.mp (hF hAF)
  by_cases hSA : shiftSet i j A ∉ F
  · rw [if_pos hSA]
    exact mem_kSubsets.mpr ⟨shiftSet_subset_Icc hi hAk.1, by rw [shiftSet_card, hAk.2]⟩
  · rw [if_neg hSA]
    exact hF hAF

private theorem shiftFam_card {i j : ℕ} {F : Finset (Finset ℕ)} (hij : i ≠ j) :
    (shiftFam i j F).card = F.card := by
  unfold shiftFam
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq
  have hAF : A ∈ F := Finset.mem_coe.mp hA
  have hBF : B ∈ F := Finset.mem_coe.mp hB
  dsimp only at hEq
  by_cases hSA : shiftSet i j A ∉ F <;> by_cases hSB : shiftSet i j B ∉ F
  · rw [if_pos hSA, if_pos hSB] at hEq
    have hAcond : j ∈ A ∧ i ∉ A := by
      by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
    have hBcond : j ∈ B ∧ i ∉ B := by
      by_contra hc; apply hSB; simp [shiftSet, hc, hBF]
    simp only [shiftSet, if_pos hAcond, if_pos hBcond] at hEq
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [hAcond.2, hBcond.2]
    · by_cases hxj : x = j
      · subst hxj; simp [hAcond.1, hBcond.1]
      · have h1 := Finset.ext_iff.mp hEq x
        simp [Finset.mem_insert, Finset.mem_erase, hxi, hxj] at h1
        exact h1
  · rw [if_pos hSA, if_neg hSB] at hEq
    exact absurd (hEq ▸ hBF) hSA
  · rw [if_neg hSA, if_pos hSB] at hEq
    exact absurd (hEq.symm ▸ hAF) hSB
  · rw [if_neg hSA, if_neg hSB] at hEq
    exact hEq

private theorem shiftFam_matchNum_le {i j : ℕ} {F : Finset (Finset ℕ)} (hij : i ≠ j) :
    matchNum (shiftFam i j F) ≤ matchNum F := by
  rw [matchNum_le_iff]
  intro M hM
  -- Any B ∈ M \ F must have i ∈ B, j ∉ B, and insert j (B.erase i) ∈ F
  have hnotF : ∀ B ∈ M, B ∉ F → i ∈ B ∧ j ∉ B ∧ insert j (B.erase i) ∈ F := by
    intro B hBM hBF
    have hBS := hM.1 hBM
    rcases Finset.mem_image.mp hBS with ⟨A, hAF, hEq⟩
    by_cases hSA : shiftSet i j A ∉ F
    · rw [if_pos hSA] at hEq
      have hAcond : j ∈ A ∧ i ∉ A := by
        by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
      rw [← hEq]
      simp only [shiftSet, if_pos hAcond]
      refine ⟨Finset.mem_insert_self i _, ?_, ?_⟩
      · simp [Finset.mem_insert, Finset.mem_erase, hij.symm]
      · have : insert j ((insert i (A.erase j)).erase i) = A := by
          ext x
          by_cases hxj : x = j
          · subst hxj; simp [hAcond.1]
          · by_cases hxi : x = i
            · subst hxi; simp [hij, hAcond.2]
            · simp [Finset.mem_insert, Finset.mem_erase, hxj, hxi]
        rw [this]; exact hAF
    · rw [if_neg hSA] at hEq
      exact absurd (hEq ▸ hAF) hBF
  by_cases hall : M ⊆ F
  · exact card_le_matchNum ⟨hall, hM.2⟩
  · -- There is a unique B1 ∈ M with B1 ∉ F (since all such contain i and M is pairwise disjoint)
    obtain ⟨B1, hB1M, hB1F⟩ : ∃ B1 ∈ M, B1 ∉ F := by
      by_contra h; push_neg at h; exact hall h
    have hB1info := hnotF B1 hB1M hB1F
    have huniq : ∀ B ∈ M, B ≠ B1 → B ∈ F := by
      intro B hBM hne
      by_contra hBF
      have hiB := (hnotF B hBM hBF).1
      exact Finset.disjoint_left.mp (hM.2 B hBM B1 hB1M hne) hiB hB1info.1
    set A1 := insert j (B1.erase i)
    have hA1F : A1 ∈ F := hB1info.2.2
    by_cases hjM : ∃ B2 ∈ M, j ∈ B2
    · obtain ⟨B2, hB2M, hjB2⟩ := hjM
      have hne12 : B2 ≠ B1 := fun h => hB1info.2.1 (h ▸ hjB2)
      have hB2F : B2 ∈ F := huniq B2 hB2M hne12
      have hiB2 : i ∉ B2 := Finset.disjoint_left.mp (hM.2 B1 hB1M B2 hB2M hne12.symm) hB1info.1
      -- Since B2 ∈ shiftFam i j F and j ∈ B2, i ∉ B2, we must have shiftSet i j B2 ∈ F!
      set A2 := insert i (B2.erase j)
      have hA2F : A2 ∈ F := by
        have hB2S := hM.1 hB2M
        rcases Finset.mem_image.mp hB2S with ⟨A, hAF, hEq⟩
        by_cases hSA : shiftSet i j A ∉ F
        · rw [if_pos hSA] at hEq
          have hAcond : j ∈ A ∧ i ∉ A := by
            by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
          have hjnot : j ∉ shiftSet i j A := by
            simp [shiftSet, if_pos hAcond, Finset.mem_insert, Finset.mem_erase, hij.symm]
          exact absurd (hEq ▸ hjB2) hjnot
        · rw [if_neg hSA] at hEq
          subst hEq
          have hS : shiftSet i j A ∈ F := not_not.mp hSA
          simpa [shiftSet, hjB2, hiB2] using hS
      -- Replace B1, B2 by A1, A2 in M!
      set M0 := (M.erase B1).erase B2
      set M' := insert A1 (insert A2 M0)
      have hA1A2_disj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · rcases Finset.mem_insert.mp hx2 with h | hx2'
          · exact hij h.symm
          · exact (Finset.mem_erase.mp hx2').1 rfl
        · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
          · exact (Finset.mem_erase.mp hx1').1 rfl
          · exact Finset.disjoint_left.mp (hM.2 B1 hB1M B2 hB2M hne12.symm)
              (Finset.mem_of_mem_erase hx1') (Finset.mem_of_mem_erase hx2')
      have hA1_M0 : ∀ C ∈ M0, Disjoint A1 C := by
        intro C hCM0
        have hCM : C ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCM0)
        have hCne1 : C ≠ B1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hCM0)).1
        have hCne2 : C ≠ B2 := (Finset.mem_erase.mp hCM0).1
        rw [Finset.disjoint_left]
        intro x hx1 hxC
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact Finset.disjoint_left.mp (hM.2 B2 hB2M C hCM hCne2.symm) hjB2 hxC
        · exact Finset.disjoint_left.mp (hM.2 B1 hB1M C hCM hCne1.symm) (Finset.mem_of_mem_erase hx1') hxC
      have hA2_M0 : ∀ C ∈ M0, Disjoint A2 C := by
        intro C hCM0
        have hCM : C ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCM0)
        have hCne1 : C ≠ B1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hCM0)).1
        have hCne2 : C ≠ B2 := (Finset.mem_erase.mp hCM0).1
        rw [Finset.disjoint_left]
        intro x hx2 hxC
        rcases Finset.mem_insert.mp hx2 with rfl | hx2'
        · exact Finset.disjoint_left.mp (hM.2 B1 hB1M C hCM hCne1.symm) hB1info.1 hxC
        · exact Finset.disjoint_left.mp (hM.2 B2 hB2M C hCM hCne2.symm) (Finset.mem_of_mem_erase hx2') hxC
      have hA1_ne_A2 : A1 ≠ A2 := by
        intro h
        have hjA1 : j ∈ A1 := Finset.mem_insert_self j _
        exact Finset.disjoint_left.mp hA1A2_disj hjA1 (h ▸ hjA1)
      have hA1_not_M0 : A1 ∉ M0 := by
        intro h
        have hjA1 : j ∈ A1 := Finset.mem_insert_self j _
        exact Finset.disjoint_left.mp (hA1_M0 A1 h) hjA1 hjA1
      have hA2_not_M0 : A2 ∉ M0 := by
        intro h
        have hiA2 : i ∈ A2 := Finset.mem_insert_self i _
        exact Finset.disjoint_left.mp (hA2_M0 A2 h) hiA2 hiA2
      have hM'match : isMatching F M' := by
        refine ⟨?_, ?_⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hA1F
          · rcases Finset.mem_insert.mp hC' with rfl | hC''
            · exact hA2F
            · exact huniq C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC''))
                (Finset.mem_erase.mp (Finset.mem_of_mem_erase hC'')).1
        · intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hX' <;>
          rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact absurd rfl hXY
          · rcases Finset.mem_insert.mp hY' with rfl | hY''
            · exact hA1A2_disj
            · exact hA1_M0 Y hY''
          · rcases Finset.mem_insert.mp hX' with rfl | hX''
            · exact hA1A2_disj.symm
            · exact (hA1_M0 X hX'').symm
          · rcases Finset.mem_insert.mp hX' with rfl | hX'' <;>
            rcases Finset.mem_insert.mp hY' with rfl | hY''
            · exact absurd rfl hXY
            · exact hA2_M0 Y hY''
            · exact (hA2_M0 X hX'').symm
            · exact hM.2 X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX''))
                Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY'')) hXY
      have hcard' : M'.card = M.card := by
        have hA1not : A1 ∉ insert A2 M0 := by
          simp [Finset.mem_insert, hA1_ne_A2, hA1_not_M0]
        rw [Finset.card_insert_of_notMem hA1not, Finset.card_insert_of_notMem hA2_not_M0]
        have hB2mem' : B2 ∈ M.erase B1 := Finset.mem_erase.mpr ⟨hne12, hB2M⟩
        rw [Finset.card_erase_of_mem hB2mem', Finset.card_erase_of_mem hB1M]
        have h2le : 2 ≤ M.card := by
          have : ({B1, B2} : Finset (Finset ℕ)) ⊆ M := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hB1M; exact hB2M
          have hc := Finset.card_le_card this
          rwa [Finset.card_pair hne12.symm] at hc
        omega
      rw [← hcard']
      exact card_le_matchNum hM'match
    · -- No set in M contains j: replace B1 by A1
      push_neg at hjM
      set M0 := M.erase B1
      set M' := insert A1 M0
      have hA1_M0 : ∀ C ∈ M0, Disjoint A1 C := by
        intro C hCM0
        have hCM := Finset.mem_of_mem_erase hCM0
        have hCne := (Finset.mem_erase.mp hCM0).1
        rw [Finset.disjoint_left]
        intro x hx1 hxC
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact hjM C hCM hxC
        · exact Finset.disjoint_left.mp (hM.2 B1 hB1M C hCM hCne.symm) (Finset.mem_of_mem_erase hx1') hxC
      have hA1_not_M0 : A1 ∉ M0 := by
        intro h
        have hjA1 : j ∈ A1 := Finset.mem_insert_self j _
        exact Finset.disjoint_left.mp (hA1_M0 A1 h) hjA1 hjA1
      have hM'match : isMatching F M' := by
        refine ⟨?_, ?_⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hA1F
          · exact huniq C (Finset.mem_of_mem_erase hC') (Finset.mem_erase.mp hC').1
        · intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hX' <;>
          rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact absurd rfl hXY
          · exact hA1_M0 Y hY'
          · exact (hA1_M0 X hX').symm
          · exact hM.2 X (Finset.mem_of_mem_erase hX') Y (Finset.mem_of_mem_erase hY') hXY
      have hcard' : M'.card = M.card := by
        rw [Finset.card_insert_of_notMem hA1_not_M0, Finset.card_erase_of_mem hB1M]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨B1, hB1M⟩)
      rw [← hcard']
      exact card_le_matchNum hM'match

private def famWeight (F : Finset (Finset ℕ)) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A, x

private theorem shiftFam_weight_lt {i j : ℕ} {F : Finset (Finset ℕ)}
    (hij : i < j) (hch : ∃ A ∈ F, shiftSet i j A ∉ F) :
    famWeight (shiftFam i j F) < famWeight F := by
  unfold famWeight shiftFam
  have hinj : Set.InjOn (fun A => if shiftSet i j A ∉ F then shiftSet i j A else A) F := by
    intro A hA B hB hEq
    have hAF : A ∈ F := Finset.mem_coe.mp hA
    have hBF : B ∈ F := Finset.mem_coe.mp hB
    dsimp only at hEq
    by_cases hSA : shiftSet i j A ∉ F <;> by_cases hSB : shiftSet i j B ∉ F
    · rw [if_pos hSA, if_pos hSB] at hEq
      have hAcond : j ∈ A ∧ i ∉ A := by by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
      have hBcond : j ∈ B ∧ i ∉ B := by by_contra hc; apply hSB; simp [shiftSet, hc, hBF]
      simp only [shiftSet, if_pos hAcond, if_pos hBcond] at hEq
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hAcond.2, hBcond.2]
      · by_cases hxj : x = j
        · subst hxj; simp [hAcond.1, hBcond.1]
        · have h1 := Finset.ext_iff.mp hEq x
          simp [Finset.mem_insert, Finset.mem_erase, hxi, hxj] at h1
          exact h1
    · rw [if_pos hSA, if_neg hSB] at hEq; exact absurd (hEq ▸ hBF) hSA
    · rw [if_neg hSA, if_pos hSB] at hEq; exact absurd (hEq.symm ▸ hAF) hSB
    · rw [if_neg hSA, if_neg hSB] at hEq; exact hEq
  rw [Finset.sum_image hinj]
  apply Finset.sum_lt_sum
  · intro A hA
    by_cases hSA : shiftSet i j A ∉ F
    · rw [if_pos hSA]
      have hAcond : j ∈ A ∧ i ∉ A := by by_contra hc; apply hSA; simp [shiftSet, hc, hA]
      simp only [shiftSet, if_pos hAcond]
      have hnot : i ∉ A.erase j := fun hm => hAcond.2 (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_insert hnot]
      have hsum := Finset.add_sum_erase A (fun x => x) hAcond.1
      omega
    · rw [if_neg hSA]
  · rcases hch with ⟨A, hAF, hSA⟩
    refine ⟨A, hAF, ?_⟩
    rw [if_pos hSA]
    have hAcond : j ∈ A ∧ i ∉ A := by by_contra hc; apply hSA; simp [shiftSet, hc, hAF]
    simp only [shiftSet, if_pos hAcond]
    have hnot : i ∉ A.erase j := fun hm => hAcond.2 (Finset.mem_of_mem_erase hm)
    rw [Finset.sum_insert hnot]
    have hsum := Finset.add_sum_erase A (fun x => x) hAcond.1
    omega

private theorem sum_eq_sum_orderEmbOfFin {A : Finset ℕ} {k : ℕ} (hA : A.card = k) :
    ∑ x ∈ A, x = ∑ idx : Fin k, A.orderEmbOfFin hA idx := by
  have hEq : A = Finset.univ.image (A.orderEmbOfFin hA) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hz; have : z ∈ Set.range (A.orderEmbOfFin hA) := by rw [Finset.range_orderEmbOfFin]; exact hz
      exact this
    · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem A hA j
  conv_lhs => rw [hEq]
  rw [Finset.sum_image (fun _ _ _ _ h => (A.orderEmbOfFin hA).injective h)]

private theorem isInitial_of_shift_closed {m k : ℕ} {F : Finset (Finset ℕ)}
    (hFsub : F ⊆ kSubsets m k)
    (hclosed : ∀ i j, 1 ≤ i → i < j → j ≤ m → ∀ A ∈ F, shiftSet i j A ∈ F) :
    isInitial m k F := by
  refine ⟨hFsub, ?_⟩
  suffices h : ∀ d : ℕ, ∀ G A : Finset ℕ, A ∈ F → G ⊆ Finset.Icc 1 m → shiftLt G A →
      (∑ x ∈ A, x) - (∑ x ∈ G, x) ≤ d → G ∈ F by
    intro G A hAF hG hlt
    exact h _ G A hAF hG hlt le_rfl
  intro d
  induction d with
  | zero =>
    intro G A hAF hG hlt hd
    rcases hlt with ⟨k', hGcard, hAcard, hne, hle⟩
    have hsum_eq : ∑ idx : Fin k', G.orderEmbOfFin hGcard idx = ∑ idx : Fin k', A.orderEmbOfFin hAcard idx := by
      have hG := sum_eq_sum_orderEmbOfFin hGcard
      have hA := sum_eq_sum_orderEmbOfFin hAcard
      have hsum_le : ∑ idx : Fin k', G.orderEmbOfFin hGcard idx ≤ ∑ idx : Fin k', A.orderEmbOfFin hAcard idx :=
        Finset.sum_le_sum (fun idx _ => hle idx)
      omega
    have hall_eq : ∀ idx : Fin k', G.orderEmbOfFin hGcard idx = A.orderEmbOfFin hAcard idx := by
      intro idx
      by_contra hneq
      have hlt' : G.orderEmbOfFin hGcard idx < A.orderEmbOfFin hAcard idx :=
        lt_of_le_of_ne (hle idx) hneq
      have hstrict : ∑ j : Fin k', G.orderEmbOfFin hGcard j < ∑ j : Fin k', A.orderEmbOfFin hAcard j :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨idx, Finset.mem_univ idx, hlt'⟩
      omega
    exfalso; apply hne
    ext z
    constructor
    · intro hz
      have : z ∈ Set.range (G.orderEmbOfFin hGcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases this with ⟨idx, rfl⟩
      rw [hall_eq idx]; exact Finset.orderEmbOfFin_mem A hAcard idx
    · intro hz
      have : z ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases this with ⟨idx, rfl⟩
      rw [← hall_eq idx]; exact Finset.orderEmbOfFin_mem G hGcard idx
  | succ d ih =>
    intro G A hAF hG hlt hd
    rcases hlt with ⟨k', hGcard, hAcard, hne, hle⟩
    -- Find smallest index r where g_r < a_r
    have hex : ∃ idx : Fin k', G.orderEmbOfFin hGcard idx < A.orderEmbOfFin hAcard idx := by
      by_contra hall
      push_neg at hall
      apply hne
      ext z
      have heq : ∀ idx, G.orderEmbOfFin hGcard idx = A.orderEmbOfFin hAcard idx :=
        fun idx => le_antisymm (hle idx) (hall idx)
      constructor
      · intro hz
        have : z ∈ Set.range (G.orderEmbOfFin hGcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
        rcases this with ⟨idx, rfl⟩; rw [heq idx]; exact Finset.orderEmbOfFin_mem A hAcard idx
      · intro hz
        have : z ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hz
        rcases this with ⟨idx, rfl⟩; rw [← heq idx]; exact Finset.orderEmbOfFin_mem G hGcard idx
    set S := Finset.univ.filter (fun idx : Fin k' => G.orderEmbOfFin hGcard idx < A.orderEmbOfFin hAcard idx)
    have hSne : S.Nonempty := by
      rcases hex with ⟨idx, hidx⟩; exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
    set r := S.min' hSne
    have hrS : r ∈ S := Finset.min'_mem S hSne
    have hrlt : G.orderEmbOfFin hGcard r < A.orderEmbOfFin hAcard r := (Finset.mem_filter.mp hrS).2
    have hbefore : ∀ t : Fin k', t < r → G.orderEmbOfFin hGcard t = A.orderEmbOfFin hAcard t := by
      intro t ht
      apply le_antisymm (hle t)
      by_contra hlt'
      push_neg at hlt'
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      exact not_le_of_gt ht (Finset.min'_le S t htS)
    set g_r := G.orderEmbOfFin hGcard r
    set a_r := A.orderEmbOfFin hAcard r
    have hg_not_A : g_r ∉ A := by
      intro hmem
      have : g_r ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hmem
      rcases this with ⟨t, ht⟩
      rcases lt_trichotomy t r with htr | rfl | hrt
      · have := hbefore t htr
        have hltg : G.orderEmbOfFin hGcard t < G.orderEmbOfFin hGcard r := (G.orderEmbOfFin hGcard).strictMono htr
        omega
      · omega
      · have hlta : A.orderEmbOfFin hAcard r < A.orderEmbOfFin hAcard t := (A.orderEmbOfFin hAcard).strictMono hrt
        omega
    have ha_mem_A : a_r ∈ A := Finset.orderEmbOfFin_mem A hAcard r
    have hg_mem_G : g_r ∈ G := Finset.orderEmbOfFin_mem G hGcard r
    have hg1 : 1 ≤ g_r := (Finset.mem_Icc.mp (hG hg_mem_G)).1
    have ha_m : a_r ≤ m := (Finset.mem_Icc.mp ((mem_kSubsets.mp (hFsub hAF)).1 ha_mem_A)).2
    set A' := insert g_r (A.erase a_r)
    have hA'F : A' ∈ F := by
      have := hclosed g_r a_r hg1 hrlt ha_m A hAF
      simpa [shiftSet, ha_mem_A, hg_not_A] using this
    by_cases hGA' : G = A'
    · exact hGA' ▸ hA'F
    · -- Show G ≺ A' and sum A' < sum A
      have hA'card : A'.card = k' := by
        have hnot : g_r ∉ A.erase a_r := fun h => hg_not_A (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha_mem_A, hAcard]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 r))
      -- Compute the order embedding of A' explicitly!
      let f : Fin k' → ℕ := fun idx => if idx = r then g_r else A.orderEmbOfFin hAcard idx
      have hf_mono : StrictMono f := by
        intro u v huv
        dsimp only [f]
        by_cases hu : u = r <;> by_cases hv : v = r
        · exact absurd (hu.trans hv.symm) (ne_of_lt huv)
        · rw [if_pos hu, if_neg hv]; subst hu
          exact lt_trans hrlt ((A.orderEmbOfFin hAcard).strictMono huv)
        · rw [if_neg hu, if_pos hv]; subst hv
          rw [← hbefore u huv]
          exact (G.orderEmbOfFin hGcard).strictMono huv
        · rw [if_neg hu, if_neg hv]
          exact (A.orderEmbOfFin hAcard).strictMono huv
      have hf_range : ∀ z, z ∈ A' ↔ ∃ idx, f idx = z := by
        intro z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨r, by simp [f]⟩
          · rcases Finset.mem_erase.mp hz' with ⟨hzne, hzA⟩
            have : z ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [Finset.range_orderEmbOfFin]; exact hzA
            rcases this with ⟨idx, rfl⟩
            have hidxr : idx ≠ r := fun h => hzne (by rw [h])
            exact ⟨idx, by simp [f, hidxr]⟩
        · rintro ⟨idx, rfl⟩
          dsimp only [f]
          split_ifs with h
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem A hAcard idx⟩)
            intro heq; exact h ((A.orderEmbOfFin hAcard).injective heq)
      have hf_eq : ∀ idx, A'.orderEmbOfFin hA'card idx = f idx := by
        have heq : f = ⇑(A'.orderEmbOfFin hA'card) :=
          Finset.orderEmbOfFin_unique hA'card (fun idx => (hf_range (f idx)).mpr ⟨idx, rfl⟩) hf_mono
        exact fun idx => (congrFun heq idx).symm
      have hGltA' : shiftLt G A' := by
        refine ⟨k', hGcard, hA'card, hGA', ?_⟩
        intro idx
        rw [hf_eq idx]
        dsimp only [f]
        split_ifs with h
        · subst h; exact le_rfl
        · exact hle idx
      have hsumA' : ∑ x ∈ A', x < ∑ x ∈ A, x := by
        have hnot : g_r ∉ A.erase a_r := fun h => hg_not_A (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hnot]
        have hsum := Finset.add_sum_erase A (fun x => x) ha_mem_A
        omega
      have hsumG_le : ∑ x ∈ G, x ≤ ∑ x ∈ A', x := by
        rw [sum_eq_sum_orderEmbOfFin hGcard, sum_eq_sum_orderEmbOfFin hA'card]
        apply Finset.sum_le_sum
        intro idx _
        rw [hf_eq idx]; dsimp only [f]; split_ifs with h
        · subst h; exact le_rfl
        · exact hle idx
      exact ih G A' hA'F hG hGltA' (by omega)

theorem prove_claim_3 : claim_3 := by
  intro m k F₀ hF₀
  -- Strong induction on famWeight F₀
  suffices h : ∀ w : ℕ, ∀ F₁ : Finset (Finset ℕ), F₁ ⊆ kSubsets m k → famWeight F₁ ≤ w →
      ∃ F : Finset (Finset ℕ), isInitial m k F ∧ F.card = F₁.card ∧ matchNum F ≤ matchNum F₁ by
    exact h (famWeight F₀) F₀ hF₀ le_rfl
  intro w
  induction w with
  | zero =>
    intro F₁ hF₁ hw
    refine ⟨F₁, isInitial_of_shift_closed hF₁ ?_, rfl, le_rfl⟩
    intro i j hi hij hjm A hAF
    by_contra hnot
    have hlt := shiftFam_weight_lt hij ⟨A, hAF, hnot⟩
    omega
  | succ w ih =>
    intro F₁ hF₁ hw
    by_cases hclosed : ∀ i j, 1 ≤ i → i < j → j ≤ m → ∀ A ∈ F₁, shiftSet i j A ∈ F₁
    · exact ⟨F₁, isInitial_of_shift_closed hF₁ hclosed, rfl, le_rfl⟩
    · push_neg at hclosed
      rcases hclosed with ⟨i, j, hi, hij, hjm, A, hAF, hnot⟩
      have hi_mem : i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hi, by omega⟩
      have hsub := shiftFam_subset (j := j) hi_mem hF₁
      have hlt := shiftFam_weight_lt hij ⟨A, hAF, hnot⟩
      obtain ⟨F, hinit, hcard, hnu⟩ := ih (shiftFam i j F₁) hsub (by omega)
      refine ⟨F, hinit, ?_, ?_⟩
      · rw [hcard, shiftFam_card (ne_of_lt hij)]
      · exact le_trans hnu (shiftFam_matchNum_le (ne_of_lt hij))

theorem prove_claim_4 : claim_4 := by
  intro m k s hk hs F ⟨hFsub, hFinit⟩ hnu
  set B := (Finset.Icc 1 k).image (fun j => j * (s + 1))
  have hBnot : B ∉ F := by
    intro hBF
    -- Define F_i = {i + (j-1)*(s+1) : 1 ≤ j ≤ k} for i ∈ Icc 1 (s+1)
    let Fi : ℕ → Finset ℕ := fun i => (Finset.Icc 1 k).image (fun j => i + (j - 1) * (s + 1))
    have hB_eq : Fi (s + 1) = B := by
      ext x; simp only [Fi, B, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        exact ⟨j, ⟨hj1, hjk⟩, by cases j with | zero => omega | succ j' => simp only [Nat.add_sub_cancel]; ring⟩
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        exact ⟨j, ⟨hj1, hjk⟩, by cases j with | zero => omega | succ j' => simp only [Nat.add_sub_cancel]; ring⟩
    have hFi_card : ∀ i, (Fi i).card = k := by
      intro i
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have h1 : (a - 1) * (s + 1) = (b - 1) * (s + 1) := Nat.add_left_cancel hab
        have h2 : a - 1 = b - 1 := Nat.eq_of_mul_eq_mul_right (by omega) h1
        omega
    have hFi_mem : ∀ i ∈ Finset.Icc 1 (s + 1), Fi i ∈ F := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
      by_cases heq : i = s + 1
      · subst heq; rwa [hB_eq]
      · have hlt : i < s + 1 := lt_of_le_of_ne his heq
        have hBsub : B ⊆ Finset.Icc 1 m := (mem_kSubsets.mp (hFsub hBF)).1
        have hFisub : Fi i ⊆ Finset.Icc 1 m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hjB : j * (s + 1) ∈ B := Finset.mem_image.mpr ⟨j, hj, rfl⟩
          have hjm := (Finset.mem_Icc.mp (hBsub hjB)).2
          rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
          have hle : i + (j - 1) * (s + 1) ≤ j * (s + 1) := by
            cases j with | zero => omega | succ j' => simp only [Nat.add_sub_cancel]; nlinarith
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        apply hFinit (Fi i) B hBF hFisub
        refine ⟨k, hFi_card i, by rw [← hB_eq]; exact hFi_card (s + 1), ?_, ?_⟩
        · intro hEq
          have hi_in : i ∈ Fi i := Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, by simp⟩
          rw [hEq] at hi_in
          rcases Finset.mem_image.mp hi_in with ⟨j, hj, hjEq⟩
          have hj1 := (Finset.mem_Icc.mp hj).1
          have : s + 1 ≤ j * (s + 1) := by nlinarith
          omega
        · -- Compute orderEmbOfFin of Fi i and B explicitly
          let embI : Fin k → ℕ := fun idx => i + idx.1 * (s + 1)
          let embB : Fin k → ℕ := fun idx => (idx.1 + 1) * (s + 1)
          have hmonoI : StrictMono embI := fun u v huv => by
            dsimp only [embI]; nlinarith [Fin.lt_def.mp huv]
          have hmonoB : StrictMono embB := fun u v huv => by
            dsimp only [embB]; nlinarith [Fin.lt_def.mp huv]
          have hmemI : ∀ idx : Fin k, embI idx ∈ Fi i := fun idx =>
            Finset.mem_image.mpr ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [embI]⟩
          have hmemB : ∀ idx : Fin k, embB idx ∈ B := fun idx =>
            Finset.mem_image.mpr ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
          have hEqI : embI = ⇑((Fi i).orderEmbOfFin (hFi_card i)) :=
            Finset.orderEmbOfFin_unique (hFi_card i) hmemI hmonoI
          have hEqB : embB = ⇑(B.orderEmbOfFin (by rw [← hB_eq]; exact hFi_card (s + 1))) :=
            Finset.orderEmbOfFin_unique (by rw [← hB_eq]; exact hFi_card (s + 1)) hmemB hmonoB
          intro idx
          rw [← congrFun hEqI idx, ← congrFun hEqB idx]
          dsimp only [embI, embB]
          nlinarith
    -- The s+1 sets Fi 1, ..., Fi (s+1) are pairwise disjoint!
    set M := (Finset.Icc 1 (s + 1)).image Fi
    have hFi_disj : ∀ i₁ ∈ Finset.Icc 1 (s + 1), ∀ i₂ ∈ Finset.Icc 1 (s + 1),
        i₁ ≠ i₂ → Disjoint (Fi i₁) (Fi i₂) := by
      intro i₁ hi₁ i₂ hi₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, hEq⟩
      rcases Finset.mem_Icc.mp hi₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Icc.mp hi₂ with ⟨h2a, h2b⟩
      have hmod : (i₂ + (j₂ - 1) * (s + 1)) % (s + 1) = (i₁ + (j₁ - 1) * (s + 1)) % (s + 1) :=
        congrArg (· % (s + 1)) hEq
      simp only [Nat.add_mul_mod_self_right] at hmod
      have h1 : i₁ - 1 < s + 1 := by omega
      have h2 : i₂ - 1 < s + 1 := by omega
      have hmod' : (i₂ - 1 + 1) % (s + 1) = (i₁ - 1 + 1) % (s + 1) := by
        rwa [Nat.sub_add_cancel h2a, Nat.sub_add_cancel h1a]
      -- Direct mod check
      by_cases h1s : i₁ = s + 1 <;> by_cases h2s : i₂ = s + 1
      · exact hne (h1s.trans h2s.symm)
      · subst h1s; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · subst h2s; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hne hmod.symm
    have hMmatch : isMatching F M := by
      refine ⟨?_, ?_⟩
      · intro X hX
        rcases Finset.mem_image.mp hX with ⟨i, hi, rfl⟩
        exact hFi_mem i hi
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨i₂, hi₂, rfl⟩
        exact hFi_disj i₁ hi₁ i₂ hi₂ (fun h => hXY (by rw [h]))
    have hMcard : M.card = s + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i₁ hi₁ i₂ hi₂ hEq
        by_contra hne
        have hd := hFi_disj i₁ hi₁ i₂ hi₂ hne
        have hpos : (Fi i₁).Nonempty := Finset.card_pos.mp (by rw [hFi_card]; omega)
        rcases hpos with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hd hx (hEq ▸ hx)
    have := card_le_matchNum hMmatch
    omega
  refine ⟨hBnot, ?_⟩
  intro A hAF
  by_contra hall
  push_neg at hall
  have hAk := mem_kSubsets.mp (hFsub hAF)
  -- Show a_{j} ≥ (j+1)*(s+1) for every j : Fin k
  have hge : ∀ idx : Fin k, (idx.1 + 1) * (s + 1) ≤ A.orderEmbOfFin hAk.2 idx := by
    intro idx
    by_contra hlt
    push_neg at hlt
    have hcard_ge : idx.1 + 1 ≤ (A ∩ Finset.Icc 1 ((idx.1 + 1) * (s + 1) - 1)).card := by
      have hsub : (Finset.univ.filter (fun j : Fin k => j ≤ idx)).image (A.orderEmbOfFin hAk.2) ⊆
          A ∩ Finset.Icc 1 ((idx.1 + 1) * (s + 1) - 1) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        have hjle : j ≤ idx := (Finset.mem_filter.mp hj).2
        have hmemA := Finset.orderEmbOfFin_mem A hAk.2 j
        have hge1 := (Finset.mem_Icc.mp (hAk.1 hmemA)).1
        have hle' : A.orderEmbOfFin hAk.2 j ≤ A.orderEmbOfFin hAk.2 idx :=
          (A.orderEmbOfFin hAk.2).monotone hjle
        exact Finset.mem_inter.mpr ⟨hmemA, Finset.mem_Icc.mpr ⟨hge1, by omega⟩⟩
      have hcard_img : ((Finset.univ.filter (fun j : Fin k => j ≤ idx)).image (A.orderEmbOfFin hAk.2)).card =
          idx.1 + 1 := by
        rw [Finset.card_image_of_injective _ (A.orderEmbOfFin hAk.2).injective]
        rw [show Finset.univ.filter (fun j : Fin k => j ≤ idx) = Finset.Iic idx by ext; simp]
        simp [Fin.card_Iic]
      calc idx.1 + 1 = ((Finset.univ.filter (fun j : Fin k => j ≤ idx)).image (A.orderEmbOfFin hAk.2)).card := hcard_img.symm
        _ ≤ (A ∩ Finset.Icc 1 ((idx.1 + 1) * (s + 1) - 1)).card := Finset.card_le_card hsub
    have := hall (idx.1 + 1) (by omega) (by omega)
    omega
  have hBsub : B ⊆ Finset.Icc 1 m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    let idx : Fin k := ⟨j - 1, by omega⟩
    have h1 := hge idx
    have h2 : idx.1 + 1 = j := by dsimp [idx]; omega
    rw [h2] at h1
    have hmem := Finset.orderEmbOfFin_mem A hAk.2 idx
    have hm := (Finset.mem_Icc.mp (hAk.1 hmem)).2
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by omega⟩
  by_cases hBA : B = A
  · exact hBnot (hBA ▸ hAF)
  · have hBcard : B.card = k := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right (by omega) hab
    have hBltA : shiftLt B A := by
      refine ⟨k, hBcard, hAk.2, hBA, ?_⟩
      let embB : Fin k → ℕ := fun idx => (idx.1 + 1) * (s + 1)
      have hmonoB : StrictMono embB := fun u v huv => by
        dsimp only [embB]; nlinarith [Fin.lt_def.mp huv]
      have hmemB : ∀ idx : Fin k, embB idx ∈ B := fun idx =>
        Finset.mem_image.mpr ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      have hEqB : embB = ⇑(B.orderEmbOfFin hBcard) :=
        Finset.orderEmbOfFin_unique hBcard hmemB hmonoB
      intro idx
      rw [← congrFun hEqB idx]
      exact hge idx
    exact hBnot (hFinit B A hAF hBsub hBltA)

theorem prove_claim_6 : claim_6 := by
  intro n k s hk hs F ⟨hFsub, hFinit⟩ hnu
  rw [matchNum_le_iff]
  intro M ⟨hMsub, hMdisj⟩
  by_contra hgt
  push_neg at hgt
  -- Take s+1 distinct elements of M via orderEmb or Finset.exists_subset_card_eq
  obtain ⟨M₀, hM₀sub, hM₀card⟩ := Finset.exists_subset_card_eq hgt
  -- If k = 1, shadow 1 (slice s F ∅) ⊆ {∅}, so M₀.card ≤ 1 < s + 1, contradiction!
  by_cases hk1 : k = 1
  · subst hk1
    have hsub1 : M₀ ⊆ {∅} := by
      intro G hG
      have hGs := hMsub (hM₀sub hG)
      rcases Finset.mem_biUnion.mp hGs with ⟨A, _, hGA⟩
      have hcard0 := (Finset.mem_powersetCard.mp hGA).2
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp hcard0)
    have := Finset.card_le_card hsub1
    simp only [Finset.card_singleton] at this
    omega
  · -- k ≥ 2; enumerate M₀ as G_0, ..., G_s using Finset.equivFinOfCardEq
    let e := M₀.equivFinOfCardEq hM₀card
    -- For each r : Fin (s + 1), G_r = (e.symm r).1 ∈ shadow k (slice s F ∅),
    -- so there is A_r ∈ F with A_r ∩ [s+1] = ∅ and G_r ⊆ A_r and |G_r| = k - 1.
    -- Thus A_r = insert x_r G_r for some x_r > s + 1, x_r ∉ G_r.
    have hex : ∀ r : Fin (s + 1), ∃ x : ℕ, s + 1 < x ∧ x ∉ (e.symm r).1 ∧
        insert x (e.symm r).1 ∈ F ∧ (e.symm r).1 ∩ Finset.Icc 1 (s + 1) = ∅ := by
      intro r
      have hGmem : (e.symm r).1 ∈ shadow k (slice s F ∅) := hMsub (hM₀sub (e.symm r).2)
      rcases Finset.mem_biUnion.mp hGmem with ⟨A, hAslice, hGA⟩
      rcases Finset.mem_image.mp hAslice with ⟨A', hA'filt, hA'eq⟩
      simp only [Finset.sdiff_empty] at hA'eq
      subst hA'eq
      rcases Finset.mem_filter.mp hA'filt with ⟨hA'F, hA'disj⟩
      rcases Finset.mem_powersetCard.mp hGA with ⟨hGsubA', hGcard⟩
      have hA'card : A'.card = k := (mem_kSubsets.mp (hFsub hA'F)).2
      have hdiff_card : (A' \ (e.symm r).1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hGsubA', hA'card, hGcard]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨x, hxEq⟩
      have hxA' : x ∈ A' := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
      have hxnotG : x ∉ (e.symm r).1 := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
      have hA'eq_ins : insert x (e.symm r).1 = A' := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxA'
          · exact hGsubA' hz'
        · intro hz
          by_cases hzG : z ∈ (e.symm r).1
          · exact Finset.mem_insert_of_mem hzG
          · have : z ∈ A' \ (e.symm r).1 := Finset.mem_sdiff.mpr ⟨hz, hzG⟩
            rw [hxEq, Finset.mem_singleton] at this
            subst this; exact Finset.mem_insert_self z _
      have hx_gt : s + 1 < x := by
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp ((mem_kSubsets.mp (hFsub hA'F)).1 hxA')).1
        by_contra hle
        push_neg at hle
        have : x ∈ A' ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hxA', Finset.mem_Icc.mpr ⟨hx1, hle⟩⟩
        rw [hA'disj] at this
        exact Finset.notMem_empty x this
      have hGdisj : (e.symm r).1 ∩ Finset.Icc 1 (s + 1) = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hzG hzI
        have : z ∈ A' ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hGsubA' hzG, hzI⟩
        rw [hA'disj] at this; exact Finset.notMem_empty z this
      exact ⟨x, hx_gt, hxnotG, hA'eq_ins.symm ▸ hA'F, hGdisj⟩
    -- Define H_r = insert (r.1 + 1) (e.symm r).1; all are in F and pairwise disjoint!
    let H : Fin (s + 1) → Finset ℕ := fun r => insert (r.1 + 1) (e.symm r).1
    have hHF : ∀ r, H r ∈ F := by
      intro r
      obtain ⟨x, hxgt, hxnotG, hAxF, hGdisj⟩ := hex r
      have hr_notG : r.1 + 1 ∉ (e.symm r).1 := by
        intro hmem
        have : r.1 + 1 ∈ (e.symm r).1 ∩ Finset.Icc 1 (s + 1) :=
          Finset.mem_inter.mpr ⟨hmem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hGdisj] at this; exact Finset.notMem_empty _ this
      have hHr_eq : H r = insert (r.1 + 1) ((insert x (e.symm r).1).erase x) := by
        simp [H, Finset.erase_insert hxnotG]
      have hAxsub := (mem_kSubsets.mp (hFsub hAxF)).1
      have hHrsub : H r ⊆ Finset.Icc 1 n := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · have hxle := (Finset.mem_Icc.mp (hAxsub (Finset.mem_insert_self x _))).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact hAxsub (Finset.mem_insert_of_mem hz')
      have hlt : shiftLt (H r) (insert x (e.symm r).1) := by
        rw [hHr_eq]
        exact shiftLt_of_replace (Finset.mem_insert_self x _)
          (fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · omega
            · exact hr_notG h2)
          (by omega)
      exact hFinit (H r) (insert x (e.symm r).1) hAxF hHrsub hlt
    have hHdisj : ∀ r₁ r₂ : Fin (s + 1), r₁ ≠ r₂ → Disjoint (H r₁) (H r₂) := by
      intro r₁ r₂ hne
      obtain ⟨_, _, _, _, hG1disj⟩ := hex r₁
      obtain ⟨_, _, _, _, hG2disj⟩ := hex r₂
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
      rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hne (Fin.ext (by omega))
      · have : r₁.1 + 1 ∈ (e.symm r₂).1 ∩ Finset.Icc 1 (s + 1) :=
          Finset.mem_inter.mpr ⟨hz2', Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hG2disj] at this; exact Finset.notMem_empty _ this
      · rw [h2] at hz1'
        have : r₂.1 + 1 ∈ (e.symm r₁).1 ∩ Finset.Icc 1 (s + 1) :=
          Finset.mem_inter.mpr ⟨hz1', Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hG1disj] at this; exact Finset.notMem_empty _ this
      · have hneG : (e.symm r₁).1 ≠ (e.symm r₂).1 := fun h => hne (e.symm.injective (Subtype.ext h))
        exact Finset.disjoint_left.mp (hMdisj _ (hM₀sub (e.symm r₁).2) _ (hM₀sub (e.symm r₂).2) hneG) hz1' hz2'
    set M' := Finset.univ.image H
    have hM'match : isMatching F M' := by
      refine ⟨?_, ?_⟩
      · intro X hX; rcases Finset.mem_image.mp hX with ⟨r, _, rfl⟩; exact hHF r
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨r₂, _, rfl⟩
        exact hHdisj r₁ r₂ (fun h => hXY (by rw [h]))
    have hM'card : M'.card = s + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hHdisj r₁ r₂ hne) (Finset.mem_insert_self _ _) (hEq ▸ Finset.mem_insert_self _ _)
    have := card_le_matchNum hM'match
    omega

private theorem shadow_isInitial {m k : ℕ} {G : Finset (Finset ℕ)}
    (hk : 1 ≤ k) (hG : isInitial m k G) :
    isInitial m (k - 1) (shadow k G) := by
  have hsub : shadow k G ⊆ kSubsets m (k - 1) := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨A, hAG, hHA⟩
    rcases Finset.mem_powersetCard.mp hHA with ⟨hHsubA, hHcard⟩
    exact mem_kSubsets.mpr ⟨Finset.Subset.trans hHsubA (mem_kSubsets.mp (hG.1 hAG)).1, hHcard⟩
  apply isInitial_of_shift_closed hsub
  intro i j hi hij hjm H hH
  rcases Finset.mem_biUnion.mp hH with ⟨A, hAG, hHA⟩
  rcases Finset.mem_powersetCard.mp hHA with ⟨hHsubA, hHcard⟩
  have hAcard := (mem_kSubsets.mp (hG.1 hAG)).2
  have hAsub := (mem_kSubsets.mp (hG.1 hAG)).1
  unfold shiftSet
  split_ifs with hcond
  · rcases hcond with ⟨hjH, hiH⟩
    by_cases hiA : i ∈ A
    · -- i ∈ A and j ∈ H ⊆ A, so insert i (H.erase j) ⊆ A and has card k-1!
      refine Finset.mem_biUnion.mpr ⟨A, hAG, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hiA
        · exact hHsubA (Finset.mem_of_mem_erase hz')
      · have hnot : i ∉ H.erase j := fun h => hiH (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hjH, hHcard]
        have hpos : 0 < H.card := Finset.card_pos.mpr ⟨j, hjH⟩
        omega
    · -- i ∉ A and j ∈ A, so A' = insert i (A.erase j) ∈ G by initiality!
      set A' := insert i (A.erase j)
      have hjA : j ∈ A := hHsubA hjH
      have hA'sub : A' ⊆ Finset.Icc 1 m := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzi | hz'
        · subst hzi; exact Finset.mem_Icc.mpr ⟨hi, by omega⟩
        · exact hAsub (Finset.mem_of_mem_erase hz')
      have hA'G : A' ∈ G := hG.2 A' A hAG hA'sub (shiftLt_of_replace hjA hiA hij)
      refine Finset.mem_biUnion.mpr ⟨A', hA'G, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzi | hz'
        · rw [hzi]; exact Finset.mem_insert_self i _
        · rcases Finset.mem_erase.mp hz' with ⟨hzj, hzH⟩
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzj, hHsubA hzH⟩)
      · have hnot : i ∉ H.erase j := fun h => hiH (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hjH, hHcard]
        have hpos : 0 < H.card := Finset.card_pos.mpr ⟨j, hjH⟩
        omega
  · exact hH

private theorem cor22_ge_two :
    ∀ m k s : ℕ, 2 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
      isInitial m k G → matchNum (shadow k G) ≤ s →
        ∀ F ∈ G, ∃ i, 1 ≤ i ∧ i < k ∧ i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card := by
  intro m k s hk hs G hGinit hnu F hFG
  have hshInit := shadow_isInitial (by omega) hGinit
  have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  set j := F.min' hFne
  have hjF : j ∈ F := Finset.min'_mem F hFne
  set F' := F.erase j
  have hF'sh : F' ∈ shadow k G := by
    refine Finset.mem_biUnion.mpr ⟨F, hFG, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset j F, ?_⟩⟩
    rw [Finset.card_erase_of_mem hjF, hFcard]
  obtain ⟨_, hprop4⟩ := prove_claim_4 m (k - 1) s (by omega) hs (shadow k G) hshInit hnu
  obtain ⟨i, hi1, hik, hicard⟩ := hprop4 F' hF'sh
  refine ⟨i, hi1, by omega, ?_⟩
  -- Since i ≥ 1 and |F' ∩ [i(s+1)-1]| ≥ i ≥ 1, there is y ∈ F' with y ≤ i(s+1)-1, so j ≤ y ≤ i(s+1)-1!
  have hne' : (F' ∩ Finset.Icc 1 (i * (s + 1) - 1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hne'
  rcases Finset.mem_inter.mp hy with ⟨hyF', hyI⟩
  have hjy : j ≤ y := Finset.min'_le F y (Finset.mem_of_mem_erase hyF')
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp ((mem_kSubsets.mp (hGinit.1 hFG)).1 hjF)).1
  have hjI : j ∈ Finset.Icc 1 (i * (s + 1) - 1) :=
    Finset.mem_Icc.mpr ⟨hj1, le_trans hjy (Finset.mem_Icc.mp hyI).2⟩
  have heq : F ∩ Finset.Icc 1 (i * (s + 1) - 1) = insert j (F' ∩ Finset.Icc 1 (i * (s + 1) - 1)) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, F', Finset.mem_erase]
    constructor
    · rintro ⟨hzF, hzI⟩
      by_cases hzj : z = j
      · left; exact hzj
      · right; exact ⟨⟨hzj, hzF⟩, hzI⟩
    · rintro (rfl | ⟨⟨_, hzF⟩, hzI⟩)
      · exact ⟨hjF, hjI⟩
      · exact ⟨hzF, hzI⟩
  have hnot : j ∉ F' ∩ Finset.Icc 1 (i * (s + 1) - 1) := by
    simp [F', Finset.mem_inter, Finset.mem_erase]
  rw [heq, Finset.card_insert_of_notMem hnot]
  omega

theorem prove_claim_7 : claim_7 := cor22_ge_two

-- Helper facts about iIndex and tail for F ∈ G
private theorem iIndex_spec {m k s : ℕ} {G : Finset (Finset ℕ)}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hGinit : isInitial m k G) (hnu : matchNum (shadow k G) ≤ s)
    {F : Finset ℕ} (hFG : F ∈ G) :
    1 ≤ iIndex k s F ∧ iIndex k s F < k ∧
    (F ∩ Finset.Icc 1 (iIndex k s F * (s + 1) - 1)).card = iIndex k s F + 1 ∧
    (∀ j, iIndex k s F < j → j < k → (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card ≤ j) ∧
    (tail k s F).card = k - iIndex k s F - 1 := by
  set S := (Finset.Ico 1 k).filter (fun i => i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi1, hik, hic⟩ := cor22_ge_two m k s hk hs G hGinit hnu F hFG
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hik⟩, hic⟩⟩
  have hmem : iIndex k s F ∈ S := by
    obtain ⟨i, hiS, hiEq⟩ := Finset.exists_mem_eq_sup S hSne id
    change S.sup id ∈ S
    rw [hiEq]
    exact hiS
  have hle_sup : ∀ j ∈ S, j ≤ iIndex k s F := fun j hj => Finset.le_sup (f := id) hj
  rcases Finset.mem_filter.mp hmem with ⟨hIco, hge⟩
  rcases Finset.mem_Ico.mp hIco with ⟨hi1, hik⟩
  have hmax : ∀ j, iIndex k s F < j → j < k → (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card ≤ j := by
    intro j hgt hjk
    by_contra hc
    push_neg at hc
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjk⟩, hc⟩
    have := hle_sup j hjS
    omega
  have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
  have heq : (F ∩ Finset.Icc 1 (iIndex k s F * (s + 1) - 1)).card = iIndex k s F + 1 := by
    apply le_antisymm _ hge
    by_cases hlast : iIndex k s F + 1 = k
    · have := Finset.card_le_card (Finset.inter_subset_left (s₁ := F) (s₂ := Finset.Icc 1 (iIndex k s F * (s + 1) - 1)))
      omega
    · have hlt : iIndex k s F + 1 < k := by omega
      have hm := hmax (iIndex k s F + 1) (by omega) hlt
      have hsub : F ∩ Finset.Icc 1 (iIndex k s F * (s + 1) - 1) ⊆
          F ∩ Finset.Icc 1 ((iIndex k s F + 1) * (s + 1) - 1) := by
        apply Finset.inter_subset_inter_left
        apply Finset.Icc_subset_Icc_right
        have : iIndex k s F * (s + 1) ≤ (iIndex k s F + 1) * (s + 1) :=
          Nat.mul_le_mul_right (s + 1) (Nat.le_succ _)
        omega
      exact le_trans (Finset.card_le_card hsub) hm
  have htail_card : (tail k s F).card = k - iIndex k s F - 1 := by
    unfold tail
    have hadd := Finset.card_sdiff_add_card_inter F (Finset.Icc 1 (iIndex k s F * (s + 1) - 1))
    rw [heq, hFcard] at hadd
    omega
  exact ⟨hi1, hik, heq, hmax, htail_card⟩

theorem prove_claim_9 : claim_9 := by
  intro m k s hk hs G hGinit hnu T T' _ _ hne
  by_cases hk1 : k = 1
  · subst hk1
    rw [Finset.disjoint_left]
    intro A hA _
    rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F, hFG, hTF, _⟩⟩
    rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
    have hA0 : A.card = 0 := (Finset.mem_powersetCard.mp hAB).2
    have hF1 : F.card = 1 := (mem_kSubsets.mp (hGinit.1 (Finset.mem_filter.mp hFG).1)).2
    have hi0 : iIndex 1 s F = 0 := by simp [iIndex]
    have hTFcard : (tail 1 s F).card = 1 := by simp [tail, hi0, hF1]
    have := Finset.card_le_card hTF
    omega
  · have hk2 : 2 ≤ k := by omega
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_filter.mp hA1 with ⟨hAsh1, ⟨F1, hF1mem, hT1A, hAF1⟩⟩
    rcases Finset.mem_filter.mp hA2 with ⟨_, ⟨F2, hF2mem, hT2A, hAF2⟩⟩
    rcases Finset.mem_filter.mp hF1mem with ⟨hF1G, hT1eq⟩
    rcases Finset.mem_filter.mp hF2mem with ⟨hF2G, hT2eq⟩
    have hAcard : A.card = k - 1 := by
      rcases Finset.mem_biUnion.mp hAsh1 with ⟨B, _, hAB⟩
      exact (Finset.mem_powersetCard.mp hAB).2
    have hspec1 := iIndex_spec hk2 hs hGinit hnu hF1G
    have hspec2 := iIndex_spec hk2 hs hGinit hnu hF2G
    -- WLOG consider |T1| = |T2|, |T2| < |T1|, |T1| < |T2|
    -- Key helper: if |T'| < |T| and T, T' ⊆ A ⊆ F1, F2 then contradiction!
    have hlt_contra : ∀ (X Y : Finset ℕ), X ∈ G → Y ∈ G →
        tail k s X ⊆ A → A ⊆ X → tail k s Y ⊆ A → A ⊆ Y →
        (tail k s Y).card < (tail k s X).card → False := by
      intro X Y hXG hYG hTXA hAX hTYA hAY hlt
      have hspX := iIndex_spec hk2 hs hGinit hnu hXG
      have hspY := iIndex_spec hk2 hs hGinit hnu hYG
      have hi_lt : iIndex k s X < iIndex k s Y := by omega
      -- Every element of tail k s Y is > iIndex k s Y * (s+1) - 1 ≥ iIndex k s X * (s+1) - 1
      -- Wait: X \ [i_Y*(s+1)-1] ⊆ X \ [i_X*(s+1)-1] = tail X ⊆ A ⊆ Y, so X \ [i_Y*(s+1)-1] ⊆ Y \ [i_Y*(s+1)-1] = tail Y!
      have hsub : X \ Finset.Icc 1 (iIndex k s Y * (s + 1) - 1) ⊆ tail k s Y := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzX, hznotI⟩
        have hznotIX : z ∉ Finset.Icc 1 (iIndex k s X * (s + 1) - 1) := by
          intro hmem
          apply hznotI
          have hmul : iIndex k s X * (s + 1) ≤ iIndex k s Y * (s + 1) :=
            Nat.mul_le_mul_right (s + 1) (le_of_lt hi_lt)
          exact Finset.Icc_subset_Icc_right (by omega) hmem
        have hzTX : z ∈ tail k s X := Finset.mem_sdiff.mpr ⟨hzX, hznotIX⟩
        have hzY : z ∈ Y := hAY (hTXA hzTX)
        exact Finset.mem_sdiff.mpr ⟨hzY, hznotI⟩
      have hcard_sdiff : (X \ Finset.Icc 1 (iIndex k s Y * (s + 1) - 1)).card ≤ k - iIndex k s Y - 1 := by
        rw [← hspY.2.2.2.2]
        exact Finset.card_le_card hsub
      have hXcard : X.card = k := (mem_kSubsets.mp (hGinit.1 hXG)).2
      have hadd := Finset.card_sdiff_add_card_inter X (Finset.Icc 1 (iIndex k s Y * (s + 1) - 1))
      have hmaxX := hspX.2.2.2.1 (iIndex k s Y) hi_lt hspY.2.1
      omega
    rcases lt_trichotomy T.card T'.card with hlt | heq | hgt
    · exact hlt_contra F2 F1 hF2G hF1G hT2A hAF2 hT1A hAF1 (by rwa [hT1eq, hT2eq])
    · -- Same card => same iIndex => T = A \ [i*(s+1)-1] = T'!!
      have hi_eq : iIndex k s F1 = iIndex k s F2 := by
        have h1 := hspec1.2.2.2.2; have h2 := hspec2.2.2.2.2
        rw [hT1eq] at h1; rw [hT2eq] at h2; omega
      -- Since T ⊆ A ⊆ F1 and T = F1 \ [i*(s+1)-1], T = A \ [i*(s+1)-1]!
      have hTA : T = A \ Finset.Icc 1 (iIndex k s F1 * (s + 1) - 1) := by
        ext z
        constructor
        · intro hz
          have hz1 : z ∈ tail k s F1 := hT1eq.symm ▸ hz
          exact Finset.mem_sdiff.mpr ⟨hT1A hz1, (Finset.mem_sdiff.mp hz1).2⟩
        · intro hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznot⟩
          rw [← hT1eq]
          exact Finset.mem_sdiff.mpr ⟨hAF1 hzA, hznot⟩
      have hT'A : T' = A \ Finset.Icc 1 (iIndex k s F2 * (s + 1) - 1) := by
        ext z
        constructor
        · intro hz
          have hz2 : z ∈ tail k s F2 := hT2eq.symm ▸ hz
          exact Finset.mem_sdiff.mpr ⟨hT2A hz2, (Finset.mem_sdiff.mp hz2).2⟩
        · intro hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznot⟩
          rw [← hT2eq]
          exact Finset.mem_sdiff.mpr ⟨hAF2 hzA, hznot⟩
      exact hne (by rw [hTA, hT'A, hi_eq])
    · exact hlt_contra F1 F2 hF1G hF2G hT1A hAF1 hT2A hAF2 (by rwa [hT1eq, hT2eq])

theorem prove_claim_8 : claim_8 := by
  intro m k s hk hs G hGinit hnu
  have hdisj_T := prove_claim_9 m k s hk hs G hGinit hnu
  -- First prove disjointness of resShadow (partGi i) and resShadow (partGi j)
  have hdisj_ij : ∀ i j, 1 ≤ i → i < k → 1 ≤ j → j < k → i ≠ j →
      Disjoint (resShadow k s (partGi k s i G)) (resShadow k s (partGi k s j G)) := by
    intro i j hi1 hik hj1 hjk hij
    have hk2 : 2 ≤ k := by omega
    rw [Finset.disjoint_left]
    intro A hAi hAj
    rcases Finset.mem_filter.mp hAi with ⟨hAsh1, ⟨F1, hF1i, hT1A, hAF1⟩⟩
    rcases Finset.mem_filter.mp hAj with ⟨hAsh2, ⟨F2, hF2j, hT2A, hAF2⟩⟩
    rcases Finset.mem_filter.mp hF1i with ⟨hF1G, hiF1⟩
    rcases Finset.mem_filter.mp hF2j with ⟨hF2G, hjF2⟩
    have hsp1 := iIndex_spec hk2 hs hGinit hnu hF1G
    have hsp2 := iIndex_spec hk2 hs hGinit hnu hF2G
    have hTne : tail k s F1 ≠ tail k s F2 := by
      intro hEq
      have hc := congrArg Finset.card hEq
      rw [hsp1.2.2.2.2, hsp2.2.2.2.2, hiF1, hjF2] at hc
      omega
    have hT1sub : tail k s F1 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 hF1G)).1
    have hT2sub : tail k s F2 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 hF2G)).1
    have hA1 : A ∈ resShadow k s (partGPlusT k s G (tail k s F1)) := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨F1, Finset.mem_filter.mpr ⟨hF1G, rfl⟩, hT1A, hAF1⟩⟩
      rcases Finset.mem_biUnion.mp hAsh1 with ⟨B, _, hAB⟩
      exact Finset.mem_biUnion.mpr ⟨F1, Finset.mem_filter.mpr ⟨hF1G, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨hAF1, (Finset.mem_powersetCard.mp hAB).2⟩⟩
    have hA2 : A ∈ resShadow k s (partGPlusT k s G (tail k s F2)) := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨F2, Finset.mem_filter.mpr ⟨hF2G, rfl⟩, hT2A, hAF2⟩⟩
      rcases Finset.mem_biUnion.mp hAsh2 with ⟨B, _, hAB⟩
      exact Finset.mem_biUnion.mpr ⟨F2, Finset.mem_filter.mpr ⟨hF2G, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨hAF2, (Finset.mem_powersetCard.mp hAB).2⟩⟩
    exact Finset.disjoint_left.mp (hdisj_T _ _ hT1sub hT2sub hTne) hA1 hA2
  refine ⟨?_, hdisj_ij⟩
  intro i hi1 hik
  have hk2 : 2 ≤ k := by omega
  -- Prove natural number version: (i + 1) * |G_i| ≤ (i * s) * |∂_res G_i|
  suffices hnat : (i + 1) * (partGi k s i G).card ≤ (i * s) * (resShadow k s (partGi k s i G)).card by
    have his_pos : (0 : ℝ) < ((i * s : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (by omega))
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ his_pos]
    have hcast : ((i + 1 : ℕ) : ℝ) * ((partGi k s i G).card : ℝ) ≤
        ((resShadow k s (partGi k s i G)).card : ℝ) * ((i * s : ℕ) : ℝ) := by
      exact_mod_cast (by linarith : (i + 1) * (partGi k s i G).card ≤ (resShadow k s (partGi k s i G)).card * (i * s))
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  -- Partition G_i by T = tail k s F
  set Ts := (partGi k s i G).image (tail k s)
  have hGi_eq : partGi k s i G = Ts.biUnion (fun T => partGPlusT k s (partGi k s i G) T) := by
    ext F
    simp only [Finset.mem_biUnion, Ts, Finset.mem_image, partGPlusT, Finset.mem_filter]
    constructor
    · intro hF; exact ⟨tail k s F, ⟨F, hF, rfl⟩, hF, rfl⟩
    · rintro ⟨T, _, hF, _⟩; exact hF
  have hGi_card : (partGi k s i G).card = ∑ T ∈ Ts, (partGPlusT k s (partGi k s i G) T).card := by
    conv_lhs => rw [hGi_eq]
    rw [Finset.card_biUnion]
    intro T1 _ T2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro F h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsh_sub : Ts.biUnion (fun T => resShadow k s (partGPlusT k s (partGi k s i G) T)) ⊆
      resShadow k s (partGi k s i G) := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨T, _, hAT⟩
    rcases Finset.mem_filter.mp hAT with ⟨hAsh, ⟨F, hFT, hTFA, hAF⟩⟩
    have hFi := (Finset.mem_filter.mp hFT).1
    rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, hFi,
      Finset.mem_powersetCard.mpr ⟨hAF, (Finset.mem_powersetCard.mp hAB).2⟩⟩, ⟨F, hFi, hTFA, hAF⟩⟩
  have hsh_disj : (Ts : Set (Finset ℕ)).PairwiseDisjoint (fun T => resShadow k s (partGPlusT k s (partGi k s i G) T)) := by
    intro T1 hT1 T2 hT2 hne
    rcases Finset.mem_image.mp hT1 with ⟨F1, hF1, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨F2, hF2, rfl⟩
    have hT1sub : tail k s F1 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 (Finset.mem_filter.mp hF1).1)).1
    have hT2sub : tail k s F2 ⊆ Finset.Icc 1 m :=
      Finset.Subset.trans Finset.sdiff_subset (mem_kSubsets.mp (hGinit.1 (Finset.mem_filter.mp hF2).1)).1
    have hsub1 : resShadow k s (partGPlusT k s (partGi k s i G) (tail k s F1)) ⊆
        resShadow k s (partGPlusT k s G (tail k s F1)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F, hFT, hTFA, hAF⟩⟩
      rcases Finset.mem_filter.mp hFT with ⟨hFi, hFeq⟩
      have hFG := (Finset.mem_filter.mp hFi).1
      rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩,
        Finset.mem_powersetCard.mpr ⟨hAF, (Finset.mem_powersetCard.mp hAB).2⟩⟩,
        ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩, hTFA, hAF⟩⟩
    have hsub2 : resShadow k s (partGPlusT k s (partGi k s i G) (tail k s F2)) ⊆
        resShadow k s (partGPlusT k s G (tail k s F2)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F, hFT, hTFA, hAF⟩⟩
      rcases Finset.mem_filter.mp hFT with ⟨hFi, hFeq⟩
      have hFG := (Finset.mem_filter.mp hFi).1
      rcases Finset.mem_biUnion.mp hAsh with ⟨B, _, hAB⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩,
        Finset.mem_powersetCard.mpr ⟨hAF, (Finset.mem_powersetCard.mp hAB).2⟩⟩,
        ⟨F, Finset.mem_filter.mpr ⟨hFG, hFeq⟩, hTFA, hAF⟩⟩
    exact Disjoint.mono hsub1 hsub2 (hdisj_T _ _ hT1sub hT2sub hne)
  have hsh_card : ∑ T ∈ Ts, (resShadow k s (partGPlusT k s (partGi k s i G) T)).card ≤
      (resShadow k s (partGi k s i G)).card := by
    rw [← Finset.card_biUnion hsh_disj]
    exact Finset.card_le_card hsh_sub
  rw [hGi_card, Finset.mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left (i * s) hsh_card)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T hT
  -- Double counting for fixed T ∈ Ts!
  set HT := partGPlusT k s (partGi k s i G) T
  set ST := resShadow k s HT
  -- Count pairs (F, A) with F ∈ HT, A ∈ ST, A ⊆ F
  -- Each F ∈ HT has F \ T ⊆ [i*(s+1)-1] of size i + 1, so removing any x ∈ F \ T gives A ∈ ST (i+1 choices!)
  have hleft : (i + 1) * HT.card ≤ ∑ F ∈ HT, (ST.filter (fun A => A ⊆ F)).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFi, hFT⟩
    rcases Finset.mem_filter.mp hFi with ⟨hFG, hiF⟩
    have hsp := iIndex_spec hk2 hs hGinit hnu hFG
    set H := F ∩ Finset.Icc 1 (i * (s + 1) - 1)
    have hHcard : H.card = i + 1 := by simpa [H, hiF] using hsp.2.2.1
    have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
    have himg_sub : H.image (fun x => F.erase x) ⊆ ST.filter (fun A => A ⊆ F) := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨x, hxH, rfl⟩
      have hxF : x ∈ F := (Finset.mem_inter.mp hxH).1
      have hxI : x ∈ Finset.Icc 1 (i * (s + 1) - 1) := (Finset.mem_inter.mp hxH).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ⟨F, hF, ?_, Finset.erase_subset x F⟩⟩, Finset.erase_subset x F⟩
      · refine Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x F, ?_⟩⟩
        rw [Finset.card_erase_of_mem hxF, hFcard]
      · intro z hz
        have hzx : z ≠ x := by
          intro h; subst h
          have := (Finset.mem_sdiff.mp hz).2
          rw [hiF] at this; exact this hxI
        exact Finset.mem_erase.mpr ⟨hzx, (Finset.mem_sdiff.mp hz).1⟩
    have hcard_img : (H.image (fun x => F.erase x)).card = H.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hEq
      dsimp only at hEq
      have hxF := (Finset.mem_inter.mp hx).1
      have hyF := (Finset.mem_inter.mp hy).1
      by_contra hxy
      have : x ∈ F.erase y := Finset.mem_erase.mpr ⟨hxy, hxF⟩
      rw [← hEq] at this
      exact (Finset.mem_erase.mp this).1 rfl
    rw [← hHcard, ← hcard_img]
    exact Finset.card_le_card himg_sub
  -- Each A ∈ ST is contained in at most i*s sets F ∈ HT (since F = insert x A with x ∈ [i*(s+1)-1] \ A, and |A ∩ [i*(s+1)-1]| = i!)
  have hright : ∑ A ∈ ST, (HT.filter (fun F => A ⊆ F)).card ≤ (i * s) * ST.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAsh, ⟨F0, hF0T, hTF0A, hAF0⟩⟩
    rcases Finset.mem_biUnion.mp hAsh with ⟨_, _, hAB⟩
    have hAcard : A.card = k - 1 := (Finset.mem_powersetCard.mp hAB).2
    rcases Finset.mem_filter.mp hF0T with ⟨hF0i, hF0Teq⟩
    rcases Finset.mem_filter.mp hF0i with ⟨hF0G, hiF0⟩
    have hsp0 := iIndex_spec hk2 hs hGinit hnu hF0G
    -- Notice A ∩ [i(s+1)-1] has cardinality i (since T ⊆ A ⊆ F0, T = F0 \ [i(s+1)-1], |T| = k - i - 1, |A| = k - 1)
    have hAinter : (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card = i := by
      have hsdiff : A \ Finset.Icc 1 (i * (s + 1) - 1) = tail k s F0 := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hznot⟩
          unfold tail; rw [hiF0]; exact Finset.mem_sdiff.mpr ⟨hAF0 hzA, hznot⟩
        · intro hz
          have hzA : z ∈ A := hTF0A hz
          have hznot : z ∉ Finset.Icc 1 (i * (s + 1) - 1) := by
            rw [← hiF0]; exact (Finset.mem_sdiff.mp hz).2
          exact Finset.mem_sdiff.mpr ⟨hzA, hznot⟩
      have hadd := Finset.card_sdiff_add_card_inter A (Finset.Icc 1 (i * (s + 1) - 1))
      rw [hsdiff, hsp0.2.2.2.2, hiF0, hAcard] at hadd
      omega
    -- Map each F ∈ HT.filter (A ⊆ ·) to the unique x ∈ F \ A, via an injection into [i(s+1)-1] \ A!
    have hinj_map : (HT.filter (fun F => A ⊆ F)).card ≤ (Finset.Icc 1 (i * (s + 1) - 1) \ A).card := by
      have hsub_img : HT.filter (fun F => A ⊆ F) ⊆
          (Finset.Icc 1 (i * (s + 1) - 1) \ A).image (fun x => insert x A) := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFT, hAF⟩
        rcases Finset.mem_filter.mp hFT with ⟨hFi, hFTeq⟩
        rcases Finset.mem_filter.mp hFi with ⟨hFG, hiF⟩
        have hFcard : F.card = k := (mem_kSubsets.mp (hGinit.1 hFG)).2
        have hdiff1 : (F \ A).card = 1 := by
          rw [Finset.card_sdiff_of_subset hAF, hFcard, hAcard]; omega
        rcases Finset.card_eq_one.mp hdiff1 with ⟨x, hxEq⟩
        have hxF : x ∈ F := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
        have hxnotA : x ∉ A := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
        have hxI : x ∈ Finset.Icc 1 (i * (s + 1) - 1) := by
          by_contra hnotI
          have hxT : x ∈ tail k s F := by
            unfold tail; rw [hiF]; exact Finset.mem_sdiff.mpr ⟨hxF, hnotI⟩
          rw [hFTeq, ← hF0Teq] at hxT
          exact hxnotA (hTF0A hxT)
        refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxnotA⟩, ?_⟩
        ext z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxF
          · exact hAF hz'
        · intro hz
          by_cases hzA : z ∈ A
          · exact Finset.mem_insert_of_mem hzA
          · have : z ∈ F \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
            rw [hxEq, Finset.mem_singleton] at this
            subst this; exact Finset.mem_insert_self z _
      exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
    have hbound : (Finset.Icc 1 (i * (s + 1) - 1) \ A).card ≤ i * s := by
      have hadd := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (i * (s + 1) - 1)) A
      rw [Finset.inter_comm, hAinter, Nat.card_Icc] at hadd
      have : i * (s + 1) - 1 + 1 - 1 = i * (s + 1) - 1 := by omega
      have hmul : i * (s + 1) = i * s + i := by ring
      omega
    exact le_trans hinj_map hbound
  -- Swap sums
  have hswap : ∑ F ∈ HT, (ST.filter (fun A => A ⊆ F)).card = ∑ A ∈ ST, (HT.filter (fun F => A ⊆ F)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  omega

theorem prove_claim_5 : claim_5 := by
  intro n k s hk hs F hFinit hnu
  set F0 := slice s F ∅
  -- Case k = 1: if F0 is empty, 0 ≤ 0; if nonempty, shadow has ∅ so card ≥ 1, and |F0| ≤ |F| ≤ s since all 1-sets are pairwise disjoint!
  by_cases hk1 : k = 1
  · subst hk1
    by_cases hne : F0.Nonempty
    · obtain ⟨A, hAF0⟩ := hne
      have hsh1 : 1 ≤ (shadow 1 F0).card := by
        refine Finset.card_pos.mpr ⟨∅, Finset.mem_biUnion.mpr ⟨A, hAF0, ?_⟩⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.empty_subset A, by simp⟩
      have hF0subF : F0 ⊆ F := by
        intro X hX
        rcases Finset.mem_image.mp hX with ⟨Y, hY, rfl⟩
        simpa using (Finset.mem_filter.mp hY).1
      have hF0match : isMatching F F0 := by
        refine ⟨hF0subF, ?_⟩
        intro X hX Y hY hXY
        have hXc : X.card = 1 := (mem_kSubsets.mp (hFinit.1 (hF0subF hX))).2
        have hYc : Y.card = 1 := (mem_kSubsets.mp (hFinit.1 (hF0subF hY))).2
        rcases Finset.card_eq_one.mp hXc with ⟨x, rfl⟩
        rcases Finset.card_eq_one.mp hYc with ⟨y, rfl⟩
        rw [Finset.disjoint_singleton]
        intro h; exact hXY (by rw [h])
      have hle : F0.card ≤ s := le_trans (card_le_matchNum hF0match) hnu
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · -- k ≥ 2: shift F0 down by (s+1) to get an initial family G on [n - (s+1)] with nu(∂G) ≤ s!
    have hk2 : 2 ≤ k := by omega
    have hF0_elements : ∀ A ∈ F0, A ∈ F ∧ A ⊆ Finset.Icc (s + 2) n ∧ A.card = k := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨A', hA'f, rfl⟩
      simp only [Finset.sdiff_empty]
      rcases Finset.mem_filter.mp hA'f with ⟨hA'F, hA'disj⟩
      have hAk := mem_kSubsets.mp (hFinit.1 hA'F)
      refine ⟨hA'F, ?_, hAk.2⟩
      intro x hx
      rcases Finset.mem_Icc.mp (hAk.1 hx) with ⟨hx1, hxn⟩
      have hxgt : s + 1 < x := by
        by_contra hle; push_neg at hle
        have : x ∈ A' ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hx1, hle⟩⟩
        rw [hA'disj] at this; exact Finset.notMem_empty x this
      exact Finset.mem_Icc.mpr ⟨by omega, hxn⟩
    let down : Finset ℕ → Finset ℕ := fun A => A.image (fun x => x - (s + 1))
    let up : Finset ℕ → Finset ℕ := fun B => B.image (fun x => x + (s + 1))
    have hdown_up : ∀ B, down (up B) = B := by
      intro B; ext x; simp [down, up]
    have hup_down : ∀ A, A ⊆ Finset.Icc (s + 2) n → up (down A) = A := by
      intro A hA
      ext x
      simp only [up, down, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hzA, rfl⟩, rfl⟩
        have hz := (Finset.mem_Icc.mp (hA hzA)).1
        rwa [Nat.sub_add_cancel (by omega)]
      · intro hxA
        have hx := (Finset.mem_Icc.mp (hA hxA)).1
        exact ⟨x - (s + 1), ⟨x, hxA, rfl⟩, Nat.sub_add_cancel (by omega)⟩
    have hdown_card : ∀ A, A ⊆ Finset.Icc (s + 2) n → (down A).card = A.card := by
      intro A hA
      apply Finset.card_image_of_injOn
      intro x hx y hy hEq
      dsimp only at hEq
      have hx1 := (Finset.mem_Icc.mp (hA hx)).1
      have hy1 := (Finset.mem_Icc.mp (hA hy)).1
      omega
    set G := F0.image down
    have hGcard : G.card = F0.card := by
      apply Finset.card_image_of_injOn
      intro A hA B hB hEq
      have hAsub := (hF0_elements A hA).2.1
      have hBsub := (hF0_elements B hB).2.1
      rw [← hup_down A hAsub, ← hup_down B hBsub, hEq]
    have hGsub : G ⊆ kSubsets (n - (s + 1)) k := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hAF0, rfl⟩
      have hAinfo := hF0_elements A hAF0
      refine mem_kSubsets.mpr ⟨?_, by rw [hdown_card A hAinfo.2.1, hAinfo.2.2]⟩
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
      rcases Finset.mem_Icc.mp (hAinfo.2.1 hxA) with ⟨hx1, hxn⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hGinit : isInitial (n - (s + 1)) k G := by
      apply isInitial_of_shift_closed hGsub
      intro i j hi hij hjm B hBG
      rcases Finset.mem_image.mp hBG with ⟨A, hAF0, rfl⟩
      have hAinfo := hF0_elements A hAF0
      unfold shiftSet
      split_ifs with hcond
      · rcases hcond with ⟨hjB, hiB⟩
        -- Apply (i + s + 1, j + s + 1)-shift to A in F!
        have hjA : j + (s + 1) ∈ A := by
          rcases Finset.mem_image.mp hjB with ⟨x, hxA, hxEq⟩
          have hx1 := (Finset.mem_Icc.mp (hAinfo.2.1 hxA)).1
          have : x = j + (s + 1) := by omega
          rwa [← this]
        have hiA : i + (s + 1) ∉ A := by
          intro hmem
          apply hiB
          exact Finset.mem_image.mpr ⟨i + (s + 1), hmem, Nat.add_sub_cancel i (s + 1)⟩
        set A' := insert (i + (s + 1)) (A.erase (j + (s + 1)))
        have hA'sub : A' ⊆ Finset.Icc (s + 2) n := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact hAinfo.2.1 (Finset.mem_of_mem_erase hz')
        have hA'F : A' ∈ F := hFinit.2 A' A hAinfo.1
          (fun z hz => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hA'sub hz)).1; omega,
            (Finset.mem_Icc.mp (hA'sub hz)).2⟩)
          (shiftLt_of_replace hjA hiA (by omega))
        have hA'F0 : A' ∈ F0 := by
          refine Finset.mem_image.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'F, ?_⟩, by simp⟩
          ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hzA' hzI
          have h1 := (Finset.mem_Icc.mp (hA'sub hzA')).1
          have h2 := (Finset.mem_Icc.mp hzI).2
          omega
        have hdownA' : down A' = insert i ((down A).erase j) := by
          ext y
          simp only [down, A', Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨x, rfl | ⟨hxne, hxA⟩, rfl⟩
            · left; omega
            · right
              have hx1 := (Finset.mem_Icc.mp (hAinfo.2.1 hxA)).1
              exact ⟨by omega, x, hxA, rfl⟩
          · rintro (hyi | ⟨hyne, x, hxA, rfl⟩)
            · rw [hyi]; exact ⟨i + (s + 1), Or.inl rfl, by omega⟩
            · have hx1 := (Finset.mem_Icc.mp (hAinfo.2.1 hxA)).1
              exact ⟨x, Or.inr ⟨by omega, hxA⟩, rfl⟩
        rw [← hdownA']
        exact Finset.mem_image.mpr ⟨A', hA'F0, rfl⟩
      · exact hBG
    have hshG_eq : shadow k G = (shadow k F0).image down := by
      ext H
      simp only [shadow, G, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨B, ⟨A, hAF0, rfl⟩, hHB, hHcard⟩
        have hAinfo := hF0_elements A hAF0
        refine ⟨up H, ⟨A, hAF0, ?_, ?_⟩, hdown_up H⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hyH, rfl⟩
          rcases Finset.mem_image.mp (hHB hyH) with ⟨z, hzA, hzEq⟩
          have hz1 := (Finset.mem_Icc.mp (hAinfo.2.1 hzA)).1
          have : z = y + (s + 1) := by omega
          rwa [← this]
        · rw [Finset.card_image_of_injective _ (fun u v h => by omega), hHcard]
      · rintro ⟨H', ⟨A, hAF0, hH'A, hH'card⟩, rfl⟩
        have hAinfo := hF0_elements A hAF0
        refine ⟨down A, ⟨A, hAF0, rfl⟩, Finset.image_subset_image hH'A, ?_⟩
        rw [hdown_card H' (Finset.Subset.trans hH'A hAinfo.2.1), hH'card]
    have hshG_card : (shadow k G).card = (shadow k F0).card := by
      rw [hshG_eq]
      apply Finset.card_image_of_injOn
      intro H1 hH1 H2 hH2 hEq
      have hsub1 : H1 ⊆ Finset.Icc (s + 2) n := by
        rcases Finset.mem_biUnion.mp hH1 with ⟨A, hAF0, hHA⟩
        exact Finset.Subset.trans (Finset.mem_powersetCard.mp hHA).1 (hF0_elements A hAF0).2.1
      have hsub2 : H2 ⊆ Finset.Icc (s + 2) n := by
        rcases Finset.mem_biUnion.mp hH2 with ⟨A, hAF0, hHA⟩
        exact Finset.Subset.trans (Finset.mem_powersetCard.mp hHA).1 (hF0_elements A hAF0).2.1
      rw [← hup_down H1 hsub1, ← hup_down H2 hsub2, hEq]
    have hnuG : matchNum (shadow k G) ≤ s := by
      have hnuF0 := prove_claim_6 n k s hk hs F hFinit hnu
      rw [matchNum_le_iff]
      intro M ⟨hMsub, hMdisj⟩
      set M' := M.image up
      have hM'match : isMatching (shadow k F0) M' := by
        refine ⟨?_, ?_⟩
        · intro X hX
          rcases Finset.mem_image.mp hX with ⟨H, hHM, rfl⟩
          have hHsh := hMsub hHM
          rw [hshG_eq] at hHsh
          rcases Finset.mem_image.mp hHsh with ⟨H', hH'sh, rfl⟩
          have hsub' : H' ⊆ Finset.Icc (s + 2) n := by
            rcases Finset.mem_biUnion.mp hH'sh with ⟨A, hAF0, hHA⟩
            exact Finset.Subset.trans (Finset.mem_powersetCard.mp hHA).1 (hF0_elements A hAF0).2.1
          rwa [hup_down H' hsub']
        · intro X hX Y hY hXY
          rcases Finset.mem_image.mp hX with ⟨H1, hH1, rfl⟩
          rcases Finset.mem_image.mp hY with ⟨H2, hH2, rfl⟩
          have hne : H1 ≠ H2 := fun h => hXY (by rw [h])
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨x2, hx2, hxEq⟩
          have : x1 = x2 := by omega
          exact Finset.disjoint_left.mp (hMdisj H1 hH1 H2 hH2 hne) hx1 (this ▸ hx2)
      have hM'card : M'.card = M.card := by
        apply Finset.card_image_of_injOn
        intro H1 _ H2 _ hEq
        rw [← hdown_up H1, ← hdown_up H2, hEq]
      rw [← hM'card]
      exact le_trans (card_le_matchNum hM'match) hnuF0
    -- Now apply Lemma 8 (prove_claim_8) to G!
    obtain ⟨hineq, hdisj⟩ := prove_claim_8 (n - (s + 1)) k s hk hs G hGinit hnuG
    -- G = biUnion_{i=1}^{k-1} partGi k s i G
    have hG_part : G.card = ∑ i ∈ Finset.Ico 1 k, (partGi k s i G).card := by
      have hEq : G = (Finset.Ico 1 k).biUnion (fun i => partGi k s i G) := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_Ico, partGi, Finset.mem_filter]
        constructor
        · intro hAG
          have hsp := iIndex_spec hk2 hs hGinit hnuG hAG
          exact ⟨iIndex k s A, ⟨hsp.1, hsp.2.1⟩, hAG, rfl⟩
        · rintro ⟨_, _, hAG, _⟩; exact hAG
      conv_lhs => rw [hEq]
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsh_sum : ∑ i ∈ Finset.Ico 1 k, (resShadow k s (partGi k s i G)).card ≤ (shadow k G).card := by
      have hpw : (Finset.Ico 1 k : Set ℕ).PairwiseDisjoint (fun i => resShadow k s (partGi k s i G)) := by
        intro i hi j hj hij
        rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hjk⟩
        exact hdisj i j hi1 hik hj1 hjk hij
      rw [← Finset.card_biUnion hpw]
      apply Finset.card_le_card
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨i, _, hAi⟩
      have hAsh := (Finset.mem_filter.mp hAi).1
      rcases Finset.mem_biUnion.mp hAsh with ⟨B, hBi, hAB⟩
      exact Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hBi).1, hAB⟩
    have hstep : ∀ i ∈ Finset.Ico 1 k, (partGi k s i G).card ≤ s * (resShadow k s (partGi k s i G)).card := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
      have hr := hineq i hi1 hik
      have his_pos : (0 : ℝ) < ((i * s : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
      rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ his_pos] at hr
      have hnat : (i + 1) * (partGi k s i G).card ≤ (resShadow k s (partGi k s i G)).card * (i * s) := by
        have hcast : ((i + 1 : ℕ) : ℝ) * ((partGi k s i G).card : ℝ) ≤
            ((resShadow k s (partGi k s i G)).card : ℝ) * ((i * s : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hr
        exact_mod_cast hcast
      have hle1 : i * (partGi k s i G).card ≤ i * (s * (resShadow k s (partGi k s i G)).card) := by
        have : i * (partGi k s i G).card ≤ (i + 1) * (partGi k s i G).card :=
          Nat.mul_le_mul_right _ (Nat.le_succ i)
        linarith
      exact Nat.le_of_mul_le_mul_left hle1 (by omega)
    rw [← hGcard, ← hshG_card, hG_part]
    calc ∑ i ∈ Finset.Ico 1 k, (partGi k s i G).card
        ≤ ∑ i ∈ Finset.Ico 1 k, s * (resShadow k s (partGi k s i G)).card := Finset.sum_le_sum hstep
      _ = s * ∑ i ∈ Finset.Ico 1 k, (resShadow k s (partGi k s i G)).card := (Finset.mul_sum _ _ _).symm
      _ ≤ s * (shadow k G).card := Nat.mul_le_mul_left s hsh_sum

theorem prove_claim_27 : claim_27 := by
  intro n k s hk hs hnk
  obtain ⟨F₀, hF₀sub, hF₀nu, hF₀card⟩ := exists_emcMax_family n k s
  obtain ⟨F, hFinit, hFcard, hFnu⟩ := prove_claim_3 n k F₀ hF₀sub
  have hnu : matchNum F ≤ s := le_trans hFnu hF₀nu
  set F_out := F.filter (fun A => n ∉ A)
  set F_in := (F.filter (fun A => n ∈ A)).image (fun A => A.erase n)
  have hcard_split : F.card = F_out.card + F_in.card := by
    have hpart : (F.filter (fun A => n ∈ A)).card + (F.filter (fun A => n ∉ A)).card = F.card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      trans ∑ _A ∈ F, 1
      · apply Finset.sum_congr rfl; intro A _; by_cases h : n ∈ A <;> simp [h]
      · simp
    have hin_card : F_in.card = (F.filter (fun A => n ∈ A)).card := by
      apply Finset.card_image_of_injOn
      intro A hA B hB hEq
      dsimp only at hEq
      have hnA := (Finset.mem_filter.mp hA).2
      have hnB := (Finset.mem_filter.mp hB).2
      rw [← Finset.insert_erase hnA, ← Finset.insert_erase hnB, hEq]
    have hout_card : F_out.card = (F.filter (fun A => n ∉ A)).card := rfl
    omega
  have hFout_sub : F_out ⊆ kSubsets (n - 1) k := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAF, hnA⟩
    have hAk := mem_kSubsets.mp (hFinit.1 hAF)
    refine mem_kSubsets.mpr ⟨?_, hAk.2⟩
    intro x hx
    rcases Finset.mem_Icc.mp (hAk.1 hx) with ⟨hx1, hxn⟩
    have hxne : x ≠ n := fun h => hnA (h ▸ hx)
    exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
  have hFout_nu : matchNum F_out < s + 1 := by
    have hle : matchNum F_out ≤ matchNum F := matchNum_le_iff.mpr (fun M hM =>
      card_le_matchNum ⟨Finset.Subset.trans hM.1 (Finset.filter_subset _ F), hM.2⟩)
    omega
  have hFin_sub : F_in ⊆ kSubsets (n - 1) (k - 1) := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hAf, rfl⟩
    rcases Finset.mem_filter.mp hAf with ⟨hAF, hnA⟩
    have hAk := mem_kSubsets.mp (hFinit.1 hAF)
    refine mem_kSubsets.mpr ⟨?_, by rw [Finset.card_erase_of_mem hnA, hAk.2]⟩
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxne, hxA⟩
    rcases Finset.mem_Icc.mp (hAk.1 hxA) with ⟨hx1, hxn⟩
    exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
  have hFin_nu : matchNum F_in < s + 1 := by
    suffices h : matchNum F_in ≤ s by omega
    rw [matchNum_le_iff]
    intro M ⟨hMsub, hMdisj⟩
    by_contra hgt
    push_neg at hgt
    obtain ⟨M₀, hM₀sub, hM₀card⟩ := Finset.exists_subset_card_eq hgt
    -- Let U be the union of M₀; |U| = (s+1)*(k-1).
    -- Since n ≥ k*(s+1), |[1, n-1] \ U| ≥ n - 1 - (s+1)*(k-1) ≥ s!
    set U := M₀.biUnion id
    have hUcard : U.card ≤ (s + 1) * (k - 1) := by
      calc U.card ≤ ∑ B ∈ M₀, B.card := Finset.card_biUnion_le
        _ = ∑ _B ∈ M₀, (k - 1) := Finset.sum_congr rfl (fun B hB => (mem_kSubsets.mp (hFin_sub (hMsub (hM₀sub hB)))).2)
        _ = M₀.card * (k - 1) := by simp
        _ = (s + 1) * (k - 1) := by rw [hM₀card]
    have hUsub : U ⊆ Finset.Icc 1 (n - 1) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨B, hBM₀, hxB⟩
      exact (mem_kSubsets.mp (hFin_sub (hMsub (hM₀sub hBM₀)))).1 hxB
    have hrem : s ≤ (Finset.Icc 1 (n - 1) \ U).card := by
      rw [Finset.card_sdiff_of_subset hUsub, Nat.card_Icc]
      have : (s + 1) * (k - 1) + (s + 1) = k * (s + 1) := by
        cases k with | zero => omega | succ k' => simp only [Nat.add_sub_cancel]; ring
      omega
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hrem
    -- Match the s+1 sets in M₀ with elements of insert n X (size s+1)!
    have hn_not_X : n ∉ X := by
      intro hmem
      have h1 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hXsub hmem)).1).2
      have : 1 ≤ n := by nlinarith
      omega
    set X' := insert n X
    have hX'card : X'.card = s + 1 := by rw [Finset.card_insert_of_notMem hn_not_X, hXcard]
    have hX'disjU : Disjoint X' U := by
      rw [Finset.disjoint_left]
      intro x hxX' hxU
      rcases Finset.mem_insert.mp hxX' with hxn | hxX
      · rw [hxn] at hxU
        have h1 := (Finset.mem_Icc.mp (hUsub hxU)).2
        have : 1 ≤ n := by nlinarith
        omega
      · exact (Finset.mem_sdiff.mp (hXsub hxX)).2 hxU
    let eM := M₀.equivFinOfCardEq hM₀card
    let eX := X'.equivFinOfCardEq hX'card
    let H : Fin (s + 1) → Finset ℕ := fun r => insert (eX.symm r).1 (eM.symm r).1
    have hHF : ∀ r, H r ∈ F := by
      intro r
      have hBin : (eM.symm r).1 ∈ F_in := hMsub (hM₀sub (eM.symm r).2)
      rcases Finset.mem_image.mp hBin with ⟨A, hAf, hAeq⟩
      rcases Finset.mem_filter.mp hAf with ⟨hAF, hnA⟩
      have hA_ins : insert n (eM.symm r).1 = A := by rw [← hAeq, Finset.insert_erase hnA]
      have hx_not_B : (eX.symm r).1 ∉ (eM.symm r).1 := by
        intro hmem
        have hxU : (eX.symm r).1 ∈ U := Finset.mem_biUnion.mpr ⟨(eM.symm r).1, (eM.symm r).2, hmem⟩
        exact Finset.disjoint_left.mp hX'disjU (eX.symm r).2 hxU
      have hx_le_n : (eX.symm r).1 ≤ n := by
        rcases Finset.mem_insert.mp (eX.symm r).2 with h | h
        · rw [h]
        · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hXsub h)).1).2; omega
      have hx_ge_1 : 1 ≤ (eX.symm r).1 := by
        rcases Finset.mem_insert.mp (eX.symm r).2 with h | h
        · rw [h]; nlinarith
        · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hXsub h)).1).1
      by_cases hxn : (eX.symm r).1 = n
      · simpa [H, hxn, hA_ins] using hAF
      · have hxlt : (eX.symm r).1 < n := lt_of_le_of_ne hx_le_n hxn
        have hn_not_B : n ∉ (eM.symm r).1 := by
          rw [← hAeq]; exact Finset.notMem_erase n A
        have hHr_eq : H r = insert (eX.symm r).1 (A.erase n) := by
          simp [H, ← hAeq]
        have hHr_sub : H r ⊆ Finset.Icc 1 n := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_Icc.mpr ⟨hx_ge_1, hx_le_n⟩
          · exact (mem_kSubsets.mp (hFinit.1 hAF)).1 (hA_ins ▸ Finset.mem_insert_of_mem hz')
        have hx_not_A : (eX.symm r).1 ∉ A := by
          rw [← hA_ins]; simp [Finset.mem_insert, hxn, hx_not_B]
        exact hFinit.2 (H r) A hAF hHr_sub (hHr_eq ▸ shiftLt_of_replace hnA hx_not_A hxlt)
    have hHdisj : ∀ r₁ r₂ : Fin (s + 1), r₁ ≠ r₂ → Disjoint (H r₁) (H r₂) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
      rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hne (eX.symm.injective (Subtype.ext h2))
      · exact Finset.disjoint_left.mp hX'disjU (eX.symm r₁).2
          (Finset.mem_biUnion.mpr ⟨(eM.symm r₂).1, (eM.symm r₂).2, hz2'⟩)
      · exact Finset.disjoint_left.mp hX'disjU (eX.symm r₂).2
          (Finset.mem_biUnion.mpr ⟨(eM.symm r₁).1, (eM.symm r₁).2, h2 ▸ hz1'⟩)
      · have hneB : (eM.symm r₁).1 ≠ (eM.symm r₂).1 := fun h => hne (eM.symm.injective (Subtype.ext h))
        exact Finset.disjoint_left.mp (hMdisj _ (hM₀sub (eM.symm r₁).2) _ (hM₀sub (eM.symm r₂).2) hneB) hz1' hz2'
    set M' := Finset.univ.image H
    have hM'match : isMatching F M' := by
      refine ⟨?_, ?_⟩
      · intro Y hY; rcases Finset.mem_image.mp hY with ⟨r, _, rfl⟩; exact hHF r
      · intro Y1 hY1 Y2 hY2 hYne
        rcases Finset.mem_image.mp hY1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hY2 with ⟨r₂, _, rfl⟩
        exact hHdisj r₁ r₂ (fun h => hYne (by rw [h]))
    have hM'card : M'.card = s + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hHdisj r₁ r₂ hne) (Finset.mem_insert_self _ _) (hEq ▸ Finset.mem_insert_self _ _)
    have := card_le_matchNum hM'match
    omega
  rw [← hF₀card, ← hFcard, hcard_split]
  exact Nat.add_le_add (card_le_emcMax hFout_sub hFout_nu) (card_le_emcMax hFin_sub hFin_nu)

-- Base case for Equation (4): n = k * (s + 1), proved via permutation double counting!
private theorem emcMax_mul_base (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    emcMax (k * (s + 1)) k s ≤ s * Nat.choose (k * (s + 1) - 1) (k - 1) := by
  set n := k * (s + 1) with hn
  have hlt_blk : ∀ (j : Fin (s + 1)) (r : Fin k), j.1 * k + r.1 < n := by
    intro j r; rw [hn]; nlinarith [j.2, r.2]
  obtain ⟨F, hFsub, hFnu, hFcard⟩ := exists_emcMax_family n k s
  -- For each permutation σ : Equiv.Perm (Fin n), the s+1 disjoint k-blocks are
  -- B(σ, j) = { (σ ⟨j*k + r, _⟩).1 + 1 : r : Fin k } for j : Fin (s + 1).
  let blk : Equiv.Perm (Fin n) → Fin (s + 1) → Finset ℕ := fun σ j =>
    Finset.univ.image (fun r : Fin k => (σ ⟨j.1 * k + r.1, hlt_blk j r⟩).1 + 1)
  -- For each σ, at most s blocks lie in F (they are pairwise disjoint!)
  have hblk_disj : ∀ σ : Equiv.Perm (Fin n), ∀ j₁ j₂ : Fin (s + 1), j₁ ≠ j₂ → Disjoint (blk σ j₁) (blk σ j₂) := by
    intro σ j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨r₂, _, hEq⟩
    have hfin : (⟨j₁.1 * k + r₁.1, hlt_blk j₁ r₁⟩ : Fin n) =
        ⟨j₂.1 * k + r₂.1, hlt_blk j₂ r₂⟩ :=
      σ.injective (Fin.ext (by omega))
    have hval : j₁.1 * k + r₁.1 = j₂.1 * k + r₂.1 := congrArg Fin.val hfin
    have hdiv : (k * j₁.1 + r₁.1) / k = (k * j₂.1 + r₂.1) / k := by
      rw [mul_comm k j₁.1, mul_comm k j₂.1, hval]
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt r₁.2, Nat.div_eq_of_lt r₂.2] at hdiv
    exact hne (Fin.ext (by omega))
  have hper_perm : ∀ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun j : Fin (s + 1) => blk σ j ∈ F)).card ≤ s := by
    intro σ
    set J := Finset.univ.filter (fun j : Fin (s + 1) => blk σ j ∈ F)
    set M := J.image (blk σ)
    have hMmatch : isMatching F M := by
      refine ⟨?_, ?_⟩
      · intro X hX; rcases Finset.mem_image.mp hX with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨j₂, _, rfl⟩
        exact hblk_disj σ j₁ j₂ (fun h => hXY (by rw [h]))
    have hMcard : M.card = J.card := by
      apply Finset.card_image_of_injOn
      intro j₁ _ j₂ _ hEq
      by_contra hne
      have hpos : (blk σ j₁).Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      rcases hpos with ⟨x, hx⟩
      exact Finset.disjoint_left.mp (hblk_disj σ j₁ j₂ hne) hx (hEq ▸ hx)
    rw [← hMcard]
    exact le_trans (card_le_matchNum hMmatch) hFnu
  -- Double count: ∑ σ, #{j | blk σ j ∈ F} = ∑ j, ∑ A ∈ F, #{σ | blk σ j = A}
  -- Better yet: by transitivity of Perm (Fin n) on k-subsets, #{σ | blk σ j = A} = #{σ | blk σ 0 = A₀}
  -- Wait: for fixed j and A ∈ kSubsets n k, count {σ | blk σ j = A} = k! * (n - k)!
  have hcount_fixed : ∀ j : Fin (s + 1), ∀ A ∈ kSubsets n k,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => blk σ j = A)).card =
        Nat.factorial k * Nat.factorial (n - k) := by
    intro j A hAk
    rcases mem_kSubsets.mp hAk with ⟨hAsub, hAcard⟩
    -- Define the domain block D_j ⊆ Fin n of size k, and target block T_A ⊆ Fin n of size k
    set D : Finset (Fin n) := Finset.univ.image (fun r : Fin k => ⟨j.1 * k + r.1, hlt_blk j r⟩)
    set T : Finset (Fin n) := A.attach.image (fun ⟨x, hx⟩ => ⟨x - 1, by
      rcases Finset.mem_Icc.mp (hAsub hx) with ⟨h1, h2⟩; omega⟩)
    have hDcard : D.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq
        have hv : j.1 * k + r₁.1 = j.1 * k + r₂.1 := congrArg Fin.val hEq
        exact Fin.ext (by omega)
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective]
      · simp [hAcard]
      · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
        have h1 := (Finset.mem_Icc.mp (hAsub hx₁)).1
        have h2 := (Finset.mem_Icc.mp (hAsub hx₂)).1
        have hv : x₁ - 1 = x₂ - 1 := by simpa using congrArg Fin.val hEq
        have hx : x₁ = x₂ := by omega
        exact Subtype.ext hx
    have hblk_iff : ∀ σ : Equiv.Perm (Fin n), blk σ j = A ↔ D.image σ = T := by
      intro σ
      constructor
      · intro hEq
        ext y
        simp only [Finset.mem_image, D, T, Finset.mem_univ, true_and, Finset.mem_attach]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
          have hmem : (σ ⟨j.1 * k + r.1, hlt_blk j r⟩).1 + 1 ∈ A := by
            rw [← hEq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
          exact ⟨⟨_, hmem⟩, Fin.ext (by simp)⟩
        · rintro ⟨⟨x, hxA⟩, rfl⟩
          have hx1 := (Finset.mem_Icc.mp (hAsub hxA)).1
          rw [← hEq] at hxA
          rcases Finset.mem_image.mp hxA with ⟨r, _, hrEq⟩
          exact ⟨⟨j.1 * k + r.1, hlt_blk j r⟩, ⟨r, rfl⟩, Fin.ext (by simp only; omega)⟩
      · intro hEq
        ext x
        simp only [blk, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          have hmem : σ ⟨j.1 * k + r.1, hlt_blk j r⟩ ∈ T := by
            rw [← hEq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨⟨z, hzA⟩, _, hzEq⟩
          have hz1 := (Finset.mem_Icc.mp (hAsub hzA)).1
          have hv : z - 1 = (σ ⟨j.1 * k + r.1, hlt_blk j r⟩).1 := congrArg Fin.val hzEq
          have : z = (σ ⟨j.1 * k + r.1, hlt_blk j r⟩).1 + 1 := by omega
          rwa [← this]
        · intro hxA
          have hmem : (⟨x - 1, by rcases Finset.mem_Icc.mp (hAsub hxA) with ⟨h1, h2⟩; omega⟩ : Fin n) ∈ D.image σ := by
            rw [hEq]; exact Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_attach _ _, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨u, huD, huEq⟩
          rcases Finset.mem_image.mp huD with ⟨r, _, rfl⟩
          have hx1 := (Finset.mem_Icc.mp (hAsub hxA)).1
          have hv := congrArg Fin.val huEq; dsimp at hv
          exact ⟨r, by omega⟩
    simp_rw [hblk_iff]
    -- Biject {σ : Perm (Fin n) | D.image σ = T} with (D ≃ T) × ((Dᶜ) ≃ (Tᶜ))!
    let mkPerm : (↥D ≃ ↥T) × (↥(Dᶜ) ≃ ↥(Tᶜ)) → Equiv.Perm (Fin n) := fun ⟨e1, e2⟩ =>
      { toFun := fun x => if h : x ∈ D then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr h⟩).1
        invFun := fun y => if h : y ∈ T then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr h⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ D
          · simp only [dif_pos hx, (e1 ⟨x, hx⟩).2, dif_pos, Subtype.coe_eta, Equiv.symm_apply_apply]
          · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ T :=
              Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp only [dif_neg hx, dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun y => by
          by_cases hy : y ∈ T
          · simp only [dif_pos hy, (e1.symm ⟨y, hy⟩).2, dif_pos, Subtype.coe_eta, Equiv.apply_symm_apply]
          · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ D :=
              Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp only [dif_neg hy, dif_neg hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hmk_mem : ∀ p, mkPerm p ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => D.image σ = T) := by
      rintro ⟨e1, e2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hxD, rfl⟩
        change (if h : x ∈ D then (e1 ⟨x, h⟩).1 else _) ∈ T
        rw [dif_pos hxD]; exact (e1 ⟨x, hxD⟩).2
      · intro hyT
        refine ⟨(e1.symm ⟨y, hyT⟩).1, (e1.symm ⟨y, hyT⟩).2, ?_⟩
        change (if h : (e1.symm ⟨y, hyT⟩).1 ∈ D then (e1 ⟨_, h⟩).1 else _) = y
        rw [dif_pos (e1.symm ⟨y, hyT⟩).2]; simp
    have hmk_inj : Function.Injective mkPerm := by
      rintro ⟨e1, e2⟩ ⟨e1', e2'⟩ hEq
      ext x
      · have h1 := Equiv.congr_fun hEq x.1
        change (if h : x.1 ∈ D then (e1 ⟨x.1, h⟩).1 else _) =
          (if h : x.1 ∈ D then (e1' ⟨x.1, h⟩).1 else _) at h1
        rw [dif_pos x.2, dif_pos x.2] at h1
        exact congrArg Fin.val h1
      · have h1 := Equiv.congr_fun hEq x.1
        have hnot : x.1 ∉ D := Finset.mem_compl.mp x.2
        change (if h : x.1 ∈ D then _ else (e2 ⟨x.1, _⟩).1) =
          (if h : x.1 ∈ D then _ else (e2' ⟨x.1, _⟩).1) at h1
        rw [dif_neg hnot, dif_neg hnot] at h1
        exact congrArg Fin.val h1
    have hmk_surj : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => D.image σ = T),
        ∃ p, mkPerm p = σ := by
      intro σ hσ
      have himg : D.image σ = T := (Finset.mem_filter.mp hσ).2
      have hD_to_T : ∀ x : ↥D, σ x.1 ∈ T := fun x => himg ▸ Finset.mem_image_of_mem σ x.2
      have hT_to_D : ∀ y : ↥T, σ.symm y.1 ∈ D := by
        intro y
        have hy : y.1 ∈ D.image σ := himg.symm ▸ y.2
        rcases Finset.mem_image.mp hy with ⟨x, hxD, hxEq⟩
        have : σ.symm y.1 = x := by rw [← hxEq, Equiv.symm_apply_apply]
        rwa [this]
      have hDc_to_Tc : ∀ x : ↥(Dᶜ), σ x.1 ∈ Tᶜ := by
        intro x
        rw [Finset.mem_compl]
        intro hmem
        have := hT_to_D ⟨σ x.1, hmem⟩
        rw [Equiv.symm_apply_apply] at this
        exact Finset.mem_compl.mp x.2 this
      have hTc_to_Dc : ∀ y : ↥(Tᶜ), σ.symm y.1 ∈ Dᶜ := by
        intro y
        rw [Finset.mem_compl]
        intro hmem
        have := hD_to_T ⟨σ.symm y.1, hmem⟩
        rw [Equiv.apply_symm_apply] at this
        exact Finset.mem_compl.mp y.2 this
      let e1 : ↥D ≃ ↥T :=
        { toFun := fun x => ⟨σ x.1, hD_to_T x⟩
          invFun := fun y => ⟨σ.symm y.1, hT_to_D y⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
          right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) }
      let e2 : ↥(Dᶜ) ≃ ↥(Tᶜ) :=
        { toFun := fun x => ⟨σ x.1, hDc_to_Tc x⟩
          invFun := fun y => ⟨σ.symm y.1, hTc_to_Dc y⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
          right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) }
      refine ⟨⟨e1, e2⟩, ?_⟩
      apply Equiv.ext
      intro x
      change (if h : x ∈ D then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr h⟩).1) = σ x
      by_cases hx : x ∈ D
      · rw [dif_pos hx]; rfl
      · rw [dif_neg hx]; rfl
    have hfilt_eq : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => D.image σ = T) = Finset.univ.image mkPerm := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hmk_surj σ, fun ⟨p, hp⟩ => hp ▸ hmk_mem p⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod]
    have hc1 : Fintype.card (↥D ≃ ↥T) = Nat.factorial k := by
      have hDT : Fintype.card ↥D = Fintype.card ↥T := by simp [hDcard, hTcard]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hDT)]
      simp [hDcard]
    have hc2 : Fintype.card (↥(Dᶜ) ≃ ↥(Tᶜ)) = Nat.factorial (n - k) := by
      have hDc : (Dᶜ).card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hDcard]
      have hTc : (Tᶜ).card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hTcard]
      have hDTc : Fintype.card ↥(Dᶜ) = Fintype.card ↥(Tᶜ) := by rw [Fintype.card_coe, Fintype.card_coe, hDc, hTc]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hDTc), Fintype.card_coe, hDc]
    rw [hc1, hc2]
  -- Now double count!
  have hdouble : (s + 1) * F.card * (Nat.factorial k * Nat.factorial (n - k)) ≤ s * Nat.factorial n := by
    have hsum_le : ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun j : Fin (s + 1) => blk σ j ∈ F)).card ≤
        s * Nat.factorial n := by
      calc ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun j : Fin (s + 1) => blk σ j ∈ F)).card
          ≤ ∑ _σ : Equiv.Perm (Fin n), s := Finset.sum_le_sum (fun σ _ => hper_perm σ)
        _ = Fintype.card (Equiv.Perm (Fin n)) * s := by simp
        _ = s * Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin, mul_comm]
    have hsum_eq : ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun j : Fin (s + 1) => blk σ j ∈ F)).card =
        (s + 1) * F.card * (Nat.factorial k * Nat.factorial (n - k)) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (s + 1),
          ∑ σ : Equiv.Perm (Fin n), (if blk σ j ∈ F then 1 else 0) =
            F.card * (Nat.factorial k * Nat.factorial (n - k)) := by
        intro j
        have hstep : ∑ σ : Equiv.Perm (Fin n), (if blk σ j ∈ F then 1 else 0) =
            ∑ A ∈ F, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => blk σ j = A)).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro σ _
          by_cases hmem : blk σ j ∈ F
          · rw [if_pos hmem, Finset.sum_ite_eq F (blk σ j), if_pos hmem]
          · rw [if_neg hmem, Finset.sum_ite_eq F (blk σ j), if_neg hmem]
        rw [hstep]
        calc ∑ A ∈ F, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => blk σ j = A)).card
            = ∑ _A ∈ F, (Nat.factorial k * Nat.factorial (n - k)) :=
              Finset.sum_congr rfl (fun A hA => hcount_fixed j A (hFsub hA))
          _ = F.card * (Nat.factorial k * Nat.factorial (n - k)) := by simp
      simp_rw [hinner]
      simp [mul_assoc]
    omega
  -- Cancel (s+1) * k! * (n-k)! against n! using C(n, k) * k! * (n-k)! = n! and n * C(n-1, k-1) = k * C(n, k)
  rw [← hFcard]
  have hfact_pos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
  have hbinom_fact : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n := by
    have hle : k ≤ n := by rw [hn]; nlinarith
    have := Nat.choose_mul_factorial_mul_factorial hle
    linarith
  have hle1 : (s + 1) * F.card ≤ s * Nat.choose n k := by
    apply Nat.le_of_mul_le_mul_right _ hfact_pos
    calc (s + 1) * F.card * (Nat.factorial k * Nat.factorial (n - k))
        ≤ s * Nat.factorial n := hdouble
      _ = s * (Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k))) := by rw [hbinom_fact]
      _ = s * Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) := by ring
  have hchoose_id : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
    have hn_pos : 1 ≤ n := by rw [hn]; nlinarith
    cases hne : n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have := Nat.add_one_mul_choose_eq n' k'
        linarith
  have hEq_choose : (s + 1) * Nat.choose (n - 1) (k - 1) = Nat.choose n k := by
    have hmul : k * ((s + 1) * Nat.choose (n - 1) (k - 1)) = k * Nat.choose n k := by
      have : k * ((s + 1) * Nat.choose (n - 1) (k - 1)) = n * Nat.choose (n - 1) (k - 1) := by
        dsimp [n]; ring
      rw [this, hchoose_id]
    exact Nat.eq_of_mul_eq_mul_left hk hmul
  have hle2 : (s + 1) * F.card ≤ (s + 1) * (s * Nat.choose (n - 1) (k - 1)) := by
    calc (s + 1) * F.card ≤ s * Nat.choose n k := hle1
      _ = s * ((s + 1) * Nat.choose (n - 1) (k - 1)) := by rw [← hEq_choose]
      _ = (s + 1) * (s * Nat.choose (n - 1) (k - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hle2 (by omega)

theorem prove_claim_26 : claim_26 := by
  intro n
  induction n with
  | zero => intro k s hk hs hnk; exfalso; nlinarith
  | succ n' ih =>
    intro k s hk hs hnk
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨F, hFsub, hFnu, hFcard⟩ := exists_emcMax_family (n' + 1) 1 s
      have hmatch : isMatching F F := by
        refine ⟨Finset.Subset.refl F, ?_⟩
        intro A hA B hB hAB
        rcases Finset.card_eq_one.mp (mem_kSubsets.mp (hFsub hA)).2 with ⟨a, rfl⟩
        rcases Finset.card_eq_one.mp (mem_kSubsets.mp (hFsub hB)).2 with ⟨b, rfl⟩
        rw [Finset.disjoint_singleton]
        intro h; exact hAB (by rw [h])
      have := le_trans (card_le_matchNum hmatch) hFnu
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, mul_one]
      omega
    · by_cases hbase : n' + 1 = k * (s + 1)
      · rw [hbase]; exact emcMax_mul_base k s hk hs
      · have hgt : k * (s + 1) ≤ n' := by omega
        have hgt2 : (k - 1) * (s + 1) ≤ n' := by
          have : (k - 1) * (s + 1) ≤ k * (s + 1) := Nat.mul_le_mul_right _ (Nat.sub_le k 1)
          omega
        have hrec := prove_claim_27 (n' + 1) k s hk hs hnk
        simp only [Nat.add_sub_cancel] at hrec
        have h1 := ih k s hk hs hgt
        have h2 := ih (k - 1) s (by omega) hs hgt2
        have hpascal : Nat.choose n' (k - 1) = Nat.choose (n' - 1) (k - 1) + Nat.choose (n' - 1) (k - 2) := by
          cases n' with
          | zero => exfalso; nlinarith
          | succ n'' =>
            cases k with
            | zero => omega
            | succ k' =>
              cases k' with
              | zero => omega
              | succ k'' =>
                change Nat.choose (n'' + 1) (k'' + 1) = Nat.choose n'' (k'' + 1) + Nat.choose n'' k''
                rw [Nat.choose_succ_succ n'' k'', Nat.succ_eq_add_one, add_comm]
        simp only [Nat.add_sub_cancel]
        have : s * Nat.choose n' (k - 1) =
            s * Nat.choose (n' - 1) (k - 1) + s * Nat.choose (n' - 1) (k - 2) := by
          rw [hpascal, mul_add]
        have hk2 : k - 1 - 1 = k - 2 := by omega
        rw [hk2] at h2
        omega

-- ==================== EQ. (1)-(3) AND LEMMA 18 ====================

private theorem sum_choose_telescope (n k s : ℕ) (hk : 1 ≤ k) (hsn : s ≤ n) :
    Nat.choose n k - Nat.choose (n - s) k = ∑ j ∈ Finset.Icc 1 s, Nat.choose (n - j) (k - 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsn' : s ≤ n := by omega
    have hstep : Nat.choose (n - s) k = Nat.choose (n - (s + 1)) k + Nat.choose (n - (s + 1)) (k - 1) := by
      have hsub : n - s = (n - (s + 1)) + 1 := by omega
      rw [hsub]
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, add_comm]
    have hmono : Nat.choose (n - s) k ≤ Nat.choose n k :=
      Nat.choose_le_choose k (Nat.sub_le n s)
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [hIcc, Finset.sum_insert hnot, ← ih hsn']
    omega

theorem prove_claim_25 : claim_25 := by
  intro n k s hk hs hnk
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- matchNum (extremalFam n k s i) = s for 1 ≤ i ≤ k
    intro i hi hik
    apply le_antisymm
    · -- Upper bound ≤ s
      rw [matchNum_le_iff]
      intro M ⟨hMF, hdisj⟩
      set P := Finset.Icc 1 (i * (s + 1) - 1)
      have hsum_le : M.card * i ≤ ∑ A ∈ M, (A ∩ P).card := by
        calc M.card * i = ∑ _A ∈ M, i := by simp
          _ ≤ ∑ A ∈ M, (A ∩ P).card := by
            apply Finset.sum_le_sum
            intro A hA
            exact (Finset.mem_filter.mp (hMF hA)).2
      have hpw : (M : Set (Finset ℕ)).PairwiseDisjoint (fun A => A ∩ P) := by
        intro A hA B hB hAB
        exact (hdisj A (Finset.mem_coe.mp hA) B (Finset.mem_coe.mp hB) hAB).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hbi : (M.biUnion (fun A => A ∩ P)).card = ∑ A ∈ M, (A ∩ P).card :=
        Finset.card_biUnion (fun A hA B hB hAB => hpw (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hAB)
      have hsubP : M.biUnion (fun A => A ∩ P) ⊆ P := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨A, _, hxAP⟩
        exact (Finset.mem_inter.mp hxAP).2
      have hPcard : P.card = i * (s + 1) - 1 := by
        simp [P]
      have hbound : M.card * i ≤ i * (s + 1) - 1 := by
        have h1 := Finset.card_le_card hsubP
        omega
      have hipos : 1 ≤ i * (s + 1) := by nlinarith
      have hcomm : i * (s + 1) = (s + 1) * i := mul_comm i (s + 1)
      have hlt : M.card * i < (s + 1) * i := by omega
      have hlt2 : M.card < s + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · -- Lower bound s ≤ matchNum (extremalFam n k s i)
      let blk : Fin s → Finset ℕ := fun r =>
        Finset.Icc (r.1 * i + 1) ((r.1 + 1) * i) ∪
          Finset.Icc (i * s + r.1 * (k - i) + 1) (i * s + (r.1 + 1) * (k - i))
      have hblk_disj : ∀ r1 r2 : Fin s, r1 ≠ r2 → Disjoint (blk r1) (blk r2) := by
        intro r1 r2 hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hne' : r1.1 ≠ r2.1 := fun h => hne (Fin.ext h)
        rcases Finset.mem_union.mp hx1 with h1 | h1 <;>
        rcases Finset.mem_union.mp hx2 with h2 | h2
        · rw [Finset.mem_Icc] at h1 h2
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have : (r1.1 + 1) * i ≤ r2.1 * i := Nat.mul_le_mul_right i hlt
            omega
          · have : (r2.1 + 1) * i ≤ r1.1 * i := Nat.mul_le_mul_right i hgt
            omega
        · rw [Finset.mem_Icc] at h1 h2
          have : (r1.1 + 1) * i ≤ i * s := by nlinarith [r1.2]
          omega
        · rw [Finset.mem_Icc] at h1 h2
          have : (r2.1 + 1) * i ≤ i * s := by nlinarith [r2.2]
          omega
        · rw [Finset.mem_Icc] at h1 h2
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have : (r1.1 + 1) * (k - i) ≤ r2.1 * (k - i) := Nat.mul_le_mul_right (k - i) hlt
            omega
          · have : (r2.1 + 1) * (k - i) ≤ r1.1 * (k - i) := Nat.mul_le_mul_right (k - i) hgt
            omega
      have hblk_inj : Function.Injective blk := by
        intro r1 r2 heq
        by_contra hne
        have hmem : r1.1 * i + 1 ∈ blk r1 := by
          apply Finset.mem_union_left
          rw [Finset.mem_Icc]
          exact ⟨le_rfl, by nlinarith⟩
        exact Finset.disjoint_left.mp (hblk_disj r1 r2 hne) hmem (heq ▸ hmem)
      have hblk_mem : ∀ r : Fin s, blk r ∈ extremalFam n k s i := by
        intro r
        rw [extremalFam, Finset.mem_filter, mem_kSubsets]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rw [Finset.mem_Icc]
          rcases Finset.mem_union.mp hx with h1 | h2
          · rw [Finset.mem_Icc] at h1
            have : (r.1 + 1) * i ≤ k * (s + 1) := by nlinarith [r.2]
            omega
          · rw [Finset.mem_Icc] at h2
            have : i * s + (r.1 + 1) * (k - i) ≤ k * s := by
              have h1 : (r.1 + 1) * (k - i) ≤ s * (k - i) := Nat.mul_le_mul_right (k - i) r.2
              have h2' : i * s + s * (k - i) = k * s := by
                have := Nat.add_sub_of_le hik
                nlinarith
              omega
            have : k * s ≤ k * (s + 1) := by nlinarith
            omega
        · have hd : Disjoint (Finset.Icc (r.1 * i + 1) ((r.1 + 1) * i))
              (Finset.Icc (i * s + r.1 * (k - i) + 1) (i * s + (r.1 + 1) * (k - i))) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            rw [Finset.mem_Icc] at h1 h2
            have : (r.1 + 1) * i ≤ i * s := by nlinarith [r.2]
            omega
          rw [Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Icc]
          have hc1 : (r.1 + 1) * i + 1 - (r.1 * i + 1) = i := by
            have : (r.1 + 1) * i = r.1 * i + i := by ring
            omega
          have hc2 : i * s + (r.1 + 1) * (k - i) + 1 - (i * s + r.1 * (k - i) + 1) = k - i := by
            have : (r.1 + 1) * (k - i) = r.1 * (k - i) + (k - i) := by ring
            omega
          omega
        · have hsub : Finset.Icc (r.1 * i + 1) ((r.1 + 1) * i) ⊆ blk r ∩ Finset.Icc 1 (i * (s + 1) - 1) := by
            intro x hx
            rw [Finset.mem_inter]
            refine ⟨Finset.mem_union_left _ hx, ?_⟩
            rw [Finset.mem_Icc] at hx ⊢
            have : (r.1 + 1) * i ≤ i * s := by nlinarith [r.2]
            have : i * s ≤ i * (s + 1) - 1 := by
              have : i * (s + 1) = i * s + i := by ring
              omega
            omega
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hc
          have : (r.1 + 1) * i + 1 - (r.1 * i + 1) = i := by
            have : (r.1 + 1) * i = r.1 * i + i := by ring
            omega
          omega
      set M := Finset.univ.image blk
      have hM : isMatching (extremalFam n k s i) M := by
        refine ⟨?_, ?_⟩
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨r, _, rfl⟩
          exact hblk_mem r
        · intro A hA B hB hAB
          rcases Finset.mem_image.mp hA with ⟨r1, _, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨r2, _, rfl⟩
          exact hblk_disj r1 r2 (fun h => hAB (by rw [h]))
      have hMcard : M.card = s := by
        rw [Finset.card_image_of_injective _ hblk_inj, Finset.card_univ, Fintype.card_fin]
      calc s = M.card := hMcard.symm
        _ ≤ matchNum (extremalFam n k s i) := card_le_matchNum hM
  · -- |A_1| = C(n, k) - C(n - s, k)
    have hcomp : extremalFam n k s 1 = kSubsets n k \ (Finset.Icc (s + 1) n).powersetCard k := by
      ext A
      simp only [extremalFam, Finset.mem_filter, Finset.mem_sdiff, mem_kSubsets, Finset.mem_powersetCard]
      have h1s : 1 * (s + 1) - 1 = s := by omega
      rw [h1s]
      constructor
      · rintro ⟨⟨hAsub, hAcard⟩, hpos⟩
        refine ⟨⟨hAsub, hAcard⟩, ?_⟩
        rintro ⟨hAs, _⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ Finset.Icc 1 s).card)
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxs⟩
        have h1 := Finset.mem_Icc.mp hxs
        have h2 := Finset.mem_Icc.mp (hAs hxA)
        omega
      · rintro ⟨⟨hAsub, hAcard⟩, hnot⟩
        refine ⟨⟨hAsub, hAcard⟩, ?_⟩
        by_contra hlt
        have hzero : (A ∩ Finset.Icc 1 s).card = 0 := by omega
        apply hnot
        refine ⟨?_, hAcard⟩
        intro x hxA
        have hxIcc := Finset.mem_Icc.mp (hAsub hxA)
        rw [Finset.mem_Icc]
        refine ⟨?_, hxIcc.2⟩
        by_contra hle
        have hxint : x ∈ A ∩ Finset.Icc 1 s :=
          Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨hxIcc.1, by omega⟩⟩
        have := Finset.card_pos.mpr ⟨x, hxint⟩
        omega
    have hsub : (Finset.Icc (s + 1) n).powersetCard k ⊆ kSubsets n k := by
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAs, hAc⟩
      exact mem_kSubsets.mpr ⟨fun x hx => by
        have := Finset.mem_Icc.mp (hAs hx)
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩, hAc⟩
    rw [hcomp, Finset.card_sdiff_of_subset hsub]
    have hc1 : (kSubsets n k).card = Nat.choose n k := by
      simp [kSubsets, Finset.card_powersetCard]
    have hc2 : ((Finset.Icc (s + 1) n).powersetCard k).card = Nat.choose (n - s) k := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      have : n + 1 - (s + 1) = n - s := by omega
      rw [this]
    rw [hc1, hc2]
  · -- |A_1| = ∑_{j=1}^s C(n - j, k - 1)
    have hcomp : extremalFam n k s 1 = kSubsets n k \ (Finset.Icc (s + 1) n).powersetCard k := by
      ext A
      simp only [extremalFam, Finset.mem_filter, Finset.mem_sdiff, mem_kSubsets, Finset.mem_powersetCard]
      have h1s : 1 * (s + 1) - 1 = s := by omega
      rw [h1s]
      constructor
      · rintro ⟨⟨hAsub, hAcard⟩, hpos⟩
        refine ⟨⟨hAsub, hAcard⟩, ?_⟩
        rintro ⟨hAs, _⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ Finset.Icc 1 s).card)
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxs⟩
        have h1 := Finset.mem_Icc.mp hxs
        have h2 := Finset.mem_Icc.mp (hAs hxA)
        omega
      · rintro ⟨⟨hAsub, hAcard⟩, hnot⟩
        refine ⟨⟨hAsub, hAcard⟩, ?_⟩
        by_contra hlt
        have hzero : (A ∩ Finset.Icc 1 s).card = 0 := by omega
        apply hnot
        refine ⟨?_, hAcard⟩
        intro x hxA
        have hxIcc := Finset.mem_Icc.mp (hAsub hxA)
        rw [Finset.mem_Icc]
        refine ⟨?_, hxIcc.2⟩
        by_contra hle
        have hxint : x ∈ A ∩ Finset.Icc 1 s :=
          Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨hxIcc.1, by omega⟩⟩
        have := Finset.card_pos.mpr ⟨x, hxint⟩
        omega
    have hsub : (Finset.Icc (s + 1) n).powersetCard k ⊆ kSubsets n k := by
      intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAs, hAc⟩
      exact mem_kSubsets.mpr ⟨fun x hx => by
        have := Finset.mem_Icc.mp (hAs hx)
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩, hAc⟩
    rw [hcomp, Finset.card_sdiff_of_subset hsub]
    have hc1 : (kSubsets n k).card = Nat.choose n k := by
      simp [kSubsets, Finset.card_powersetCard]
    have hc2 : ((Finset.Icc (s + 1) n).powersetCard k).card = Nat.choose (n - s) k := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      have : n + 1 - (s + 1) = n - s := by omega
      rw [this]
    rw [hc1, hc2]
    exact sum_choose_telescope n k s hk (by nlinarith)
  · -- |A_k| = C(k(s+1) - 1, k)
    have heq : extremalFam n k s k = (Finset.Icc 1 (k * (s + 1) - 1)).powersetCard k := by
      ext A
      simp only [extremalFam, Finset.mem_filter, mem_kSubsets, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hAcard⟩, hle⟩
        refine ⟨?_, hAcard⟩
        have hsub : A ∩ Finset.Icc 1 (k * (s + 1) - 1) ⊆ A := Finset.inter_subset_left
        have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← hEq]
        exact Finset.inter_subset_right
      · rintro ⟨hAsub, hAcard⟩
        refine ⟨⟨?_, hAcard⟩, ?_⟩
        · intro x hx
          have := Finset.mem_Icc.mp (hAsub hx)
          exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
        · rw [Finset.inter_eq_left.mpr hAsub, hAcard]
    rw [heq, Finset.card_powersetCard, Nat.card_Icc]
    have : k * (s + 1) - 1 + 1 - 1 = k * (s + 1) - 1 := by
      have : 1 ≤ k * (s + 1) := by nlinarith
      omega
    rw [this]

private theorem exists_small_inter_of_crossDep_nested {s : ℕ}
    {F : Fin (s + 1) → Finset (Finset ℕ)} {B : Finset (Finset ℕ)}
    (hcross : isCrossDependent F)
    (hBdisj : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C) :
    ∃ r : Fin (s + 1), (B ∩ F r).card ≤ s - r.1 := by
  by_contra h
  push Not at h
  -- Build a greedy injective selection hsel : Fin m → Finset ℕ for every m ≤ s + 1
  have hbuild : ∀ m : ℕ, m ≤ s + 1 →
      ∃ g : Fin m → Finset ℕ, Function.Injective g ∧
        ∀ j : Fin m, g j ∈ B ∩ F ⟨s - j.1, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      obtain ⟨g, hginj, hgmem⟩ := ih (by omega)
      set r0 : Fin (s + 1) := ⟨s - m, by omega⟩
      have hcard_gt : s - r0.1 < (B ∩ F r0).card := h r0
      have hcard_ge : m + 1 ≤ (B ∩ F r0).card := by
        have : s - r0.1 = m := by dsimp [r0]; omega
        omega
      set used := Finset.univ.image g
      have hused_card : used.card ≤ m := by
        calc used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := by simp
      have hdiff_ne : ((B ∩ F r0) \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : B ∩ F r0 ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨b, hb⟩ := hdiff_ne
      rcases Finset.mem_sdiff.mp hb with ⟨hbBF, hbnot⟩
      let g' : Fin (m + 1) → Finset ℕ := fun j =>
        if hj : j.1 < m then g ⟨j.1, hj⟩ else b
      refine ⟨g', ?_, ?_⟩
      · intro j1 j2 heq
        dsimp only [g'] at heq
        by_cases h1 : j1.1 < m <;> by_cases h2 : j2.1 < m
        · rw [dif_pos h1, dif_pos h2] at heq
          have hmk := hginj heq
          exact Fin.ext (Fin.mk.inj hmk)
        · rw [dif_pos h1, dif_neg h2] at heq
          exfalso
          apply hbnot
          rw [← heq]
          exact Finset.mem_image_of_mem g (Finset.mem_univ _)
        · rw [dif_neg h1, dif_pos h2] at heq
          exfalso
          apply hbnot
          rw [heq]
          exact Finset.mem_image_of_mem g (Finset.mem_univ _)
        · exact Fin.ext (by omega)
      · intro j
        dsimp only [g']
        by_cases hj : j.1 < m
        · rw [dif_pos hj]
          exact hgmem ⟨j.1, hj⟩
        · rw [dif_neg hj]
          have hjm : j.1 = m := by omega
          have hr : (⟨s - j.1, by omega⟩ : Fin (s + 1)) = r0 := Fin.ext (by dsimp [r0]; omega)
          rw [hr]
          exact hbBF
  obtain ⟨g, hginj, hgmem⟩ := hbuild (s + 1) le_rfl
  let f : Fin (s + 1) → Finset ℕ := fun i => g ⟨s - i.1, by omega⟩
  apply hcross
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hmem := hgmem ⟨s - i.1, by omega⟩
    have hidx : (⟨s - (s - i.1), by omega⟩ : Fin (s + 1)) = i :=
      Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2))
    rw [hidx] at hmem
    exact (Finset.mem_inter.mp hmem).2
  · intro i j hij
    have hiB : f i ∈ B := (Finset.mem_inter.mp (hgmem ⟨s - i.1, by omega⟩)).1
    have hjB : f j ∈ B := (Finset.mem_inter.mp (hgmem ⟨s - j.1, by omega⟩)).1
    have hne : f i ≠ f j := by
      intro heq
      have h1 := hginj heq
      have h2 : s - i.1 = s - j.1 := Fin.mk.inj h1
      have hi2 := i.2
      have hj2 := j.2
      exact hij (Fin.ext (by omega))
    exact hBdisj (f i) hiB (f j) hjB hne

theorem prove_claim_16 : claim_16 := by
  intro s l t x q Y F B hx1 hxs hq1 hqs ht _hY _hFsub hcross hnest _hBsub hBcard hBdisj
  obtain ⟨r, hr⟩ := exists_small_inter_of_crossDep_nested hcross hBdisj
  set q2 : ℕ := (B ∩ F (Fin.last s)).card
  set z : ℕ := s - r.1
  have hz_le : z ≤ s := Nat.sub_le s r.1
  have hq2_le_z : q2 ≤ z := by
    have hsub : B ∩ F (Fin.last s) ⊆ B ∩ F r :=
      Finset.inter_subset_inter_left (hnest r (Fin.last s) (Fin.le_last r))
    exact le_trans (Finset.card_le_card hsub) hr
  -- Bound the sum ∑_{i : Fin s} |B ∩ F_i| ≤ r.1 * t + z * z
  have hsum_nat : ∑ i : Fin s, (B ∩ F i.castSucc).card ≤ r.1 * t + z * z := by
    have hsplit : ∑ i : Fin s, (B ∩ F i.castSucc).card =
        (∑ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < r.1), (B ∩ F i.castSucc).card) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin s => ¬ i.1 < r.1), (B ∩ F i.castSucc).card) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hr2 := r.2
    have hc1 : (Finset.univ.filter (fun i : Fin s => i.1 < r.1)).card = r.1 := by
      have hbij : (Finset.univ.filter (fun i : Fin s => i.1 < r.1)).image Fin.val = Finset.range r.1 := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
      calc (Finset.univ.filter (fun i : Fin s => i.1 < r.1)).card
          = ((Finset.univ.filter (fun i : Fin s => i.1 < r.1)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ = (Finset.range r.1).card := congrArg Finset.card hbij
        _ = r.1 := Finset.card_range r.1
    have hc2 : (Finset.univ.filter (fun i : Fin s => ¬ i.1 < r.1)).card = z := by
      have htot : (Finset.univ.filter (fun i : Fin s => i.1 < r.1)).card +
          (Finset.univ.filter (fun i : Fin s => ¬ i.1 < r.1)).card = s := by
        simp_rw [Finset.card_filter]
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin s, (if i.1 < r.1 then 1 else 0) + (if ¬ i.1 < r.1 then 1 else 0) = 1 := by
          intro i; by_cases h : i.1 < r.1 <;> simp [h]
        rw [Finset.sum_congr rfl (fun i _ => h1 i)]
        simp
      omega
    have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < r.1), (B ∩ F i.castSucc).card ≤ r.1 * t := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < r.1), (B ∩ F i.castSucc).card
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin s => i.1 < r.1), t := by
            apply Finset.sum_le_sum
            intro i _
            rw [← hBcard]
            exact Finset.card_le_card Finset.inter_subset_left
        _ = r.1 * t := by rw [Finset.sum_const, hc1, smul_eq_mul]
    have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin s => ¬ i.1 < r.1), (B ∩ F i.castSucc).card ≤ z * z := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin s => ¬ i.1 < r.1), (B ∩ F i.castSucc).card
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin s => ¬ i.1 < r.1), z := by
            apply Finset.sum_le_sum
            intro i hi
            have hge : r.1 ≤ i.1 := by
              have := (Finset.mem_filter.mp hi).2; omega
            have hle_fin : r ≤ i.castSucc := hge
            have hsub : B ∩ F i.castSucc ⊆ B ∩ F r :=
              Finset.inter_subset_inter_left (hnest r i.castSucc hle_fin)
            exact le_trans (Finset.card_le_card hsub) hr
        _ = z * z := by rw [Finset.sum_const, hc2, smul_eq_mul]
    omega
  -- Cast to ℝ and apply t ≥ s + x + 1
  have hsum_real : (∑ i : Fin s, ((B ∩ F i.castSucc).card : ℝ)) ≤
      (s : ℝ) * (t : ℝ) - (z : ℝ) * ((s : ℝ) + x + 1 - (z : ℝ)) := by
    have hcast : (∑ i : Fin s, ((B ∩ F i.castSucc).card : ℝ)) ≤ (r.1 : ℝ) * (t : ℝ) + (z : ℝ) * (z : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hsum_nat
      push_cast at this
      exact this
    have hr2 := r.2
    have hrz : (r.1 : ℝ) + (z : ℝ) = (s : ℝ) := by
      have : r.1 + z = s := by omega
      exact_mod_cast this
    have hz_nn : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
    nlinarith
  have hq2_le_zR : (q2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hq2_le_z
  have hz_le_sR : (z : ℝ) ≤ (s : ℝ) := by exact_mod_cast hz_le
  have hq2_nn : (0 : ℝ) ≤ (q2 : ℝ) := Nat.cast_nonneg q2
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  constructor
  · -- Case 1: x ≤ q2
    intro hxq2
    have hkey : (s : ℝ) * x ≤ (z : ℝ) * ((s : ℝ) + x + 1 - (z : ℝ)) := by
      have h1 : 0 ≤ ((z : ℝ) - x) * ((s : ℝ) + 1 - (z : ℝ)) := by nlinarith
      nlinarith
    linarith
  · -- Case 2: q2 ≤ x
    intro hq2x
    have hstep1 : (q2 : ℝ) * ((s : ℝ) + x + 1 - (q2 : ℝ)) ≤ (z : ℝ) * ((s : ℝ) + x + 1 - (z : ℝ)) := by
      have h1 : 0 ≤ ((z : ℝ) - (q2 : ℝ)) * ((s : ℝ) + x + 1 - (z : ℝ) - (q2 : ℝ)) := by nlinarith
      nlinarith
    have hsp1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
    have hstep2 : (q2 : ℝ) * (x - q * (q2 : ℝ) / ((s : ℝ) + 1)) + q * (q2 : ℝ) ≤
        (q2 : ℝ) * ((s : ℝ) + x + 1 - (q2 : ℝ)) := by
      have hnum : 0 ≤ (q2 : ℝ) * ((s : ℝ) + 1 - q) * ((s : ℝ) + 1 - (q2 : ℝ)) := by
        have h1 : 0 ≤ (q2 : ℝ) * ((s : ℝ) + 1 - q) := by nlinarith
        nlinarith
      have hdiv : 0 ≤ (q2 : ℝ) * ((s : ℝ) + 1 - q) * ((s : ℝ) + 1 - (q2 : ℝ)) / ((s : ℝ) + 1) :=
        div_nonneg hnum (le_of_lt hsp1_pos)
      have hid : (q2 : ℝ) * ((s : ℝ) + x + 1 - (q2 : ℝ)) -
          ((q2 : ℝ) * (x - q * (q2 : ℝ) / ((s : ℝ) + 1)) + q * (q2 : ℝ)) =
          (q2 : ℝ) * ((s : ℝ) + 1 - q) * ((s : ℝ) + 1 - (q2 : ℝ)) / ((s : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

-- ==================== KNESER GRAPH EIGENVALUES, PROP 11, LEMMA 10 ====================

private abbrev KIdx (m l : ℕ) := {A : Finset ℕ // A ∈ kSubsets m l}
private abbrev KEuc (m l : ℕ) := EuclideanSpace ℝ (KIdx m l)

private noncomputable def toKEuc {m l : ℕ} (f : KIdx m l → ℝ) : KEuc m l :=
  (EuclideanSpace.equiv (KIdx m l) ℝ).symm f

private theorem toKEuc_apply {m l : ℕ} (f : KIdx m l → ℝ) (A : KIdx m l) :
    toKEuc f A = f A := rfl

private theorem inner_kEuc {m l : ℕ} (u v : KEuc m l) :
    inner ℝ u v = ∑ A : KIdx m l, u A * v A := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro A _
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private noncomputable def kneserOp (m l : ℕ) : KEuc m l →ₗ[ℝ] KEuc m l where
  toFun u := toKEuc (fun A => ∑ B : KIdx m l, if Disjoint A.1 B.1 then u B else 0)
  map_add' u v := by
    ext A
    simp only [toKEuc_apply, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    split_ifs <;> ring
  map_smul' c u := by
    ext A
    simp only [toKEuc_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    split_ifs <;> ring

private theorem kneserOp_apply {m l : ℕ} (u : KEuc m l) (A : KIdx m l) :
    kneserOp m l u A = ∑ B : KIdx m l, if Disjoint A.1 B.1 then u B else 0 := rfl

private theorem kneserOp_symm {m l : ℕ} (u v : KEuc m l) :
    inner ℝ (kneserOp m l u) v = inner ℝ u (kneserOp m l v) := by
  rw [inner_kEuc, inner_kEuc]
  simp_rw [kneserOp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : Disjoint A.1 B.1
  · rw [if_pos h, if_pos h.symm]
  · have h' : ¬ Disjoint B.1 A.1 := fun hs => h hs.symm
    rw [if_neg h, if_neg h']; ring

private noncomputable def indSup (m l : ℕ) (R : Finset ℕ) : KEuc m l :=
  toKEuc (fun A => if R ⊆ A.1 then (1 : ℝ) else 0)

private noncomputable def jSub (m l r : ℕ) : Submodule ℝ (KEuc m l) :=
  Submodule.span ℝ (Set.range (fun R : {R : Finset ℕ // R ∈ kSubsets m r} => indSup m l R.1))

private theorem indSup_mem_jSub {m l r : ℕ} {R : Finset ℕ} (hR : R ∈ kSubsets m r) :
    indSup m l R ∈ jSub m l r :=
  Submodule.subset_span ⟨⟨R, hR⟩, rfl⟩

private theorem jSub_mono_step {m l r : ℕ} (hrl : r < l) :
    jSub m l r ≤ jSub m l (r + 1) := by
  rw [jSub, Submodule.span_le]
  rintro _ ⟨⟨R, hR⟩, rfl⟩
  have hRk := mem_kSubsets.mp hR
  have hsum_eq : ((l - r : ℕ) : ℝ) • indSup m l R =
      ∑ x ∈ Finset.Icc 1 m \ R, indSup m l (insert x R) := by
    ext A
    simp only [PiLp.smul_apply, smul_eq_mul, indSup, toKEuc_apply]
    have hA_eval : (∑ x ∈ Finset.Icc 1 m \ R, toKEuc (m := m) (l := l) (fun B => if insert x R ⊆ B.1 then (1 : ℝ) else 0)) A =
        ∑ x ∈ Finset.Icc 1 m \ R, (if insert x R ⊆ A.1 then (1 : ℝ) else 0) := by
      have hev : ∀ s : Finset ℕ, (∑ x ∈ s, toKEuc (m := m) (l := l) (fun B => if insert x R ⊆ B.1 then (1 : ℝ) else 0)) A =
          ∑ x ∈ s, (if insert x R ⊆ A.1 then (1 : ℝ) else 0) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [Finset.sum_cons, ih, toKEuc_apply]
      exact hev _
    rw [hA_eval]
    have hAk := mem_kSubsets.mp A.2
    by_cases hRA : R ⊆ A.1
    · rw [if_pos hRA, mul_one]
      have hfilt : (Finset.Icc 1 m \ R).filter (fun x => insert x R ⊆ A.1) = A.1 \ R := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.insert_subset_iff]
        exact ⟨fun ⟨⟨_, hxR⟩, hxA, _⟩ => ⟨hxA, hxR⟩,
               fun ⟨hxA, hxR⟩ => ⟨⟨hAk.1 hxA, hxR⟩, hxA, hRA⟩⟩
      have hsum_c : ∑ x ∈ Finset.Icc 1 m \ R, (if insert x R ⊆ A.1 then (1 : ℝ) else 0) =
          (((Finset.Icc 1 m \ R).filter (fun x => insert x R ⊆ A.1)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hsum_c, hfilt, Finset.card_sdiff_of_subset hRA, hAk.2, hRk.2]
    · rw [if_neg hRA, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (fun h => hRA (Finset.Subset.trans (Finset.subset_insert x R) h))]
  have hmem_sum : (∑ x ∈ Finset.Icc 1 m \ R, indSup m l (insert x R)) ∈ jSub m l (r + 1) := by
    apply Submodule.sum_mem
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxIcc, hxR⟩
    apply indSup_mem_jSub
    rw [mem_kSubsets]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hxIcc, hRk.1⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hxR, hRk.2]
  have hne : ((l - r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show l - r ≠ 0 by omega)
  have hsmul : ((l - r : ℕ) : ℝ)⁻¹ • (((l - r : ℕ) : ℝ) • indSup m l R) ∈ jSub m l (r + 1) :=
    Submodule.smul_mem _ _ (hsum_eq ▸ hmem_sum)
  simpa [smul_smul, inv_mul_cancel₀ hne] using hsmul

private theorem jSub_mono {m l r1 r2 : ℕ} (h12 : r1 ≤ r2) (h2l : r2 ≤ l) :
    jSub m l r1 ≤ jSub m l r2 := by
  induction h12 with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact le_trans (ih (by omega)) (jSub_mono_step (by omega))

private theorem jSub_top (m l : ℕ) : jSub m l l = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : u = ∑ A : KIdx m l, (u A) • indSup m l A.1 := by
    ext B
    have hev : ∀ s : Finset (KIdx m l), (∑ A ∈ s, (u A) • indSup m l A.1) B =
        ∑ A ∈ s, u A * (if A.1 ⊆ B.1 then (1 : ℝ) else 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [Finset.sum_cons, ih, indSup, toKEuc_apply]
    rw [hev]
    have hiff : ∀ A : KIdx m l, (A.1 ⊆ B.1) ↔ A = B := by
      intro A
      constructor
      · intro hsub
        have hAc := (mem_kSubsets.mp A.2).2
        have hBc := (mem_kSubsets.mp B.2).2
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))
      · rintro rfl; exact Finset.Subset.refl _
    have hstep : ∑ A : KIdx m l, u A * (if A.1 ⊆ B.1 then (1 : ℝ) else 0) =
        ∑ A : KIdx m l, if A = B then u A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : A = B
      · rw [if_pos ((hiff A).mpr h), if_pos h, mul_one]
      · rw [if_neg (fun hs => h ((hiff A).mp hs)), if_neg h, mul_zero]
    rw [hstep, Finset.sum_ite_eq']
    simp
  rw [hu]
  exact Submodule.sum_mem _ (fun A _ => Submodule.smul_mem _ _ (indSup_mem_jSub A.2))

private theorem sum_powerset_neg_one_pow (T : Finset ℕ) :
    ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ S ∈ T.powerset.image (insert a), (-1 : ℝ) ^ S.card =
          - ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem haS, pow_succ]
          ring
        · intro S1 hS1 S2 hS2 hEq
          have ha1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hS1) h)
          have ha2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hS2) h)
          have h1 := congrArg (fun X => Finset.erase X a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
      rw [himg, add_neg_cancel, if_neg (Finset.insert_ne_empty a T)]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

private theorem ind_disjoint_inc_exc (A R : Finset ℕ) :
    (if Disjoint A R then (1 : ℝ) else 0) =
      ∑ S ∈ R.powerset, (-1 : ℝ) ^ S.card * (if S ⊆ A then (1 : ℝ) else 0) := by
  have hstep : ∑ S ∈ R.powerset, (-1 : ℝ) ^ S.card * (if S ⊆ A then (1 : ℝ) else 0) =
      ∑ S ∈ (A ∩ R).powerset, (-1 : ℝ) ^ S.card := by
    have hmul : ∀ S ∈ R.powerset, (-1 : ℝ) ^ S.card * (if S ⊆ A then (1 : ℝ) else 0) =
        if S ⊆ A then (-1 : ℝ) ^ S.card else 0 := by
      intro S _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_filter]
    have hfilt : R.powerset.filter (fun S => S ⊆ A) = (A ∩ R).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff, and_comm]
    rw [hfilt]
  rw [hstep, sum_powerset_neg_one_pow]
  by_cases hd : Disjoint A R
  · rw [if_pos hd, if_pos (Finset.disjoint_iff_inter_eq_empty.mp hd)]
  · rw [if_neg hd, if_neg (fun h => hd (Finset.disjoint_iff_inter_eq_empty.mpr h))]

private theorem kneserOp_indSup_apply {m l r : ℕ} {R : Finset ℕ}
    (hR : R ∈ kSubsets m r) (hrl : r ≤ l) (A : KIdx m l) :
    kneserOp m l (indSup m l R) A =
      if Disjoint A.1 R then (Nat.choose (m - l - r) (l - r) : ℝ) else 0 := by
  rw [kneserOp_apply]
  have hsum_filt : (∑ B : KIdx m l, if Disjoint A.1 B.1 then indSup m l R B else 0) =
      (((kSubsets m l).filter (fun B => Disjoint A.1 B ∧ R ⊆ B)).card : ℝ) := by
    have h1 : ∀ B : KIdx m l, (if Disjoint A.1 B.1 then indSup m l R B else 0) =
        if Disjoint A.1 B.1 ∧ R ⊆ B.1 then (1 : ℝ) else 0 := by
      intro B
      simp only [indSup, toKEuc_apply]
      by_cases hd : Disjoint A.1 B.1 <;> by_cases hs : R ⊆ B.1 <;> simp [hd, hs]
    simp_rw [h1]
    rw [Finset.sum_coe_sort (kSubsets m l) (fun B => if Disjoint A.1 B ∧ R ⊆ B then (1 : ℝ) else 0)]
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hsum_filt]
  by_cases hd : Disjoint A.1 R
  · rw [if_pos hd]
    have hAk := mem_kSubsets.mp A.2
    have hRk := mem_kSubsets.mp hR
    set U := Finset.Icc 1 m \ (A.1 ∪ R)
    have hUcard : U.card = m - l - r := by
      have hsub : A.1 ∪ R ⊆ Finset.Icc 1 m := Finset.union_subset hAk.1 hRk.1
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hd, hAk.2, hRk.2]
      simp [Nat.sub_sub]
    have hbij : (kSubsets m l).filter (fun B => Disjoint A.1 B ∧ R ⊆ B) =
        (U.powersetCard (l - r)).image (fun C => C ∪ R) := by
      ext B
      simp only [Finset.mem_filter, mem_kSubsets, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hBsub, hBcard⟩, hAB, hRB⟩
        refine ⟨B \ R, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hRB⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxR⟩
          refine Finset.mem_sdiff.mpr ⟨hBsub hxB, ?_⟩
          intro hAR
          rcases Finset.mem_union.mp hAR with hxA | hxR'
          · exact Finset.disjoint_left.mp hAB hxA hxB
          · exact hxR hxR'
        · rw [Finset.card_sdiff_of_subset hRB, hBcard, hRk.2]
      · rintro ⟨C, ⟨hCU, hCcard⟩, rfl⟩
        have hCR : Disjoint C R := by
          rw [Finset.disjoint_left]
          intro x hxC hxR
          exact (Finset.mem_sdiff.mp (hCU hxC)).2 (Finset.mem_union_right _ hxR)
        have hCA : Disjoint A.1 C := by
          rw [Finset.disjoint_left]
          intro x hxA hxC
          exact (Finset.mem_sdiff.mp (hCU hxC)).2 (Finset.mem_union_left _ hxA)
        refine ⟨⟨?_, ?_⟩, Finset.disjoint_union_right.mpr ⟨hCA, hd⟩, Finset.subset_union_right⟩
        · exact Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hCU hx)).1) hRk.1
        · rw [Finset.card_union_of_disjoint hCR, hCcard, hRk.2]
          omega
    have hinj : Set.InjOn (fun C => C ∪ R) (U.powersetCard (l - r)) := by
      intro C1 hC1 C2 hC2 hEq
      have h1 : Disjoint C1 R := by
        rw [Finset.disjoint_left]; intro x hx1 hxR
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hC1)).1 hx1)).2
          (Finset.mem_union_right _ hxR)
      have h2 : Disjoint C2 R := by
        rw [Finset.disjoint_left]; intro x hx2 hxR
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hC2)).1 hx2)).2
          (Finset.mem_union_right _ hxR)
      have := congrArg (fun X => X \ R) hEq
      simpa [Finset.union_sdiff_cancel_right h1, Finset.union_sdiff_cancel_right h2] using this
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hUcard]
  · rw [if_neg hd]
    have hemp : (kSubsets m l).filter (fun B => Disjoint A.1 B ∧ R ⊆ B) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B _ ⟨hAB, hRB⟩
      exact hd (hAB.mono_right hRB)
    simp [hemp]

private theorem kneserOp_jSub_zero (m l : ℕ) (v : KEuc m l) (hv : v ∈ jSub m l 0) :
    kneserOp m l v = (Nat.choose (m - l) l : ℝ) • v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨R, hR⟩, rfl⟩
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (mem_kSubsets.mp hR).2
    subst hR0
    ext A
    rw [kneserOp_indSup_apply hR (Nat.zero_le l) A]
    simp [indSup, toKEuc_apply]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

private theorem kneserOp_jSub_step {m l r : ℕ} (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (v : KEuc m l) (hv : v ∈ jSub m l r) :
    kneserOp m l v - ((-1 : ℝ) ^ r * (Nat.choose (m - l - r) (l - r) : ℝ)) • v ∈ jSub m l (r - 1) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨R, hR⟩, rfl⟩
    have hRk := mem_kSubsets.mp hR
    set lam : ℝ := (Nat.choose (m - l - r) (l - r) : ℝ)
    have hdiff : kneserOp m l (indSup m l R) - ((-1 : ℝ) ^ r * lam) • indSup m l R =
        lam • ∑ S ∈ R.powerset.erase R, (-1 : ℝ) ^ S.card • indSup m l S := by
      ext A
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [kneserOp_indSup_apply hR hrl A]
      have hev : ∀ s : Finset (Finset ℕ),
          (∑ S ∈ s, (-1 : ℝ) ^ S.card • indSup m l S) A =
            ∑ S ∈ s, (-1 : ℝ) ^ S.card * (if S ⊆ A.1 then (1 : ℝ) else 0) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [Finset.sum_cons, ih, indSup, toKEuc_apply]
      rw [hev]
      have hie := ind_disjoint_inc_exc A.1 R
      have hsplit := Finset.add_sum_erase R.powerset
        (fun S => (-1 : ℝ) ^ S.card * (if S ⊆ A.1 then (1 : ℝ) else 0)) (Finset.mem_powerset_self R)
      rw [hRk.2] at hsplit
      have hmul : (if Disjoint A.1 R then lam else 0) = lam * (if Disjoint A.1 R then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [hmul, hie, ← hsplit]
      simp only [indSup, toKEuc_apply]
      ring
    rw [hdiff]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro S hS
    rcases Finset.mem_erase.mp hS with ⟨hSR, hSpow⟩
    have hSsub : S ⊆ R := Finset.mem_powerset.mp hSpow
    have hScard_lt : S.card < r := by
      rw [← hRk.2]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hSR⟩)
    have hSk : S ∈ kSubsets m S.card :=
      mem_kSubsets.mpr ⟨Finset.Subset.trans hSsub hRk.1, rfl⟩
    exact Submodule.smul_mem _ _ (jSub_mono (by omega) (by omega) (indSup_mem_jSub hSk))
  | zero => simp
  | add x y _ _ hx hy =>
    have : kneserOp m l (x + y) - ((-1 : ℝ) ^ r * (Nat.choose (m - l - r) (l - r) : ℝ)) • (x + y) =
        (kneserOp m l x - ((-1 : ℝ) ^ r * (Nat.choose (m - l - r) (l - r) : ℝ)) • x) +
        (kneserOp m l y - ((-1 : ℝ) ^ r * (Nat.choose (m - l - r) (l - r) : ℝ)) • y) := by
      rw [map_add, smul_add]; abel
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : kneserOp m l (c • x) - ((-1 : ℝ) ^ r * (Nat.choose (m - l - r) (l - r) : ℝ)) • (c • x) =
        c • (kneserOp m l x - ((-1 : ℝ) ^ r * (Nat.choose (m - l - r) (l - r) : ℝ)) • x) := by
      rw [map_smul, smul_sub, smul_comm]
    rw [this]; exact Submodule.smul_mem _ _ hx

private theorem kneserOp_mapsTo_jSub {m l r : ℕ} (hrl : r ≤ l)
    {v : KEuc m l} (hv : v ∈ jSub m l r) : kneserOp m l v ∈ jSub m l r := by
  cases r with
  | zero =>
    rw [kneserOp_jSub_zero m l v hv]
    exact Submodule.smul_mem _ _ hv
  | succ r' =>
    have hstep := kneserOp_jSub_step (r := r' + 1) (by omega) hrl v hv
    set lam : ℝ := (-1 : ℝ) ^ (r' + 1) * (Nat.choose (m - l - (r' + 1)) (l - (r' + 1)) : ℝ)
    have h1 : kneserOp m l v - lam • v ∈ jSub m l (r' + 1) :=
      jSub_mono (by omega) hrl hstep
    have h2 := Submodule.add_mem (jSub m l (r' + 1)) h1 (Submodule.smul_mem (jSub m l (r' + 1)) lam hv)
    simpa [sub_add_cancel] using h2

private theorem choose_sub_le (a b d : ℕ) (hdb : d ≤ b) (hba : b ≤ a) :
    Nat.choose (a - d) (b - d) ≤ Nat.choose a b := by
  induction d generalizing a b with
  | zero => simp
  | succ d ih =>
    cases a with
    | zero => omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [Nat.succ_sub_succ_eq_sub]
        have h1 := ih a' b' (by omega) (by omega)
        have h2 : Nat.choose a' b' ≤ Nat.choose (a' + 1) (b' + 1) := by
          rw [Nat.choose_succ_succ]
          omega
        omega

private theorem kneser_spectral_bound {m l r : ℕ} (h2l : 2 * l ≤ m) (hrl : r ≤ l) :
    ∀ v : KEuc m l, v ∈ jSub m l r → v ∈ (jSub m l 0)ᗮ →
      |inner ℝ (kneserOp m l v) v| ≤ (Nat.choose (m - l - 1) (l - 1) : ℝ) * inner ℝ v v := by
  induction r with
  | zero =>
    intro v hv0 hvorth
    have hvv : inner ℝ v v = 0 := (Submodule.mem_orthogonal (jSub m l 0) v).mp hvorth v hv0
    have hvzero : v = 0 := inner_self_eq_zero.mp hvv
    subst hvzero
    simp
  | succ r ih =>
    intro v hvr1 hvorth0
    -- Orthogonal decomposition v = u + w with u ∈ jSub m l r, w ∈ (jSub m l r)ᗮ
    have htop : jSub m l r ⊔ (jSub m l r)ᗮ = ⊤ :=
      Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hmem : v ∈ jSub m l r ⊔ (jSub m l r)ᗮ := htop.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huv⟩
    have hsub_r : jSub m l r ≤ jSub m l (r + 1) := jSub_mono (by omega) hrl
    have hsub_0 : jSub m l 0 ≤ jSub m l r := jSub_mono (Nat.zero_le r) (by omega)
    have hw_in : w ∈ jSub m l (r + 1) := by
      have : w = v - u := by rw [← huv]; abel
      rw [this]
      exact Submodule.sub_mem _ hvr1 (hsub_r hu)
    have hu_orth0 : u ∈ (jSub m l 0)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro c hc0
      have hcw : inner ℝ c w = 0 := (Submodule.mem_orthogonal _ w).mp hw c (hsub_0 hc0)
      have hcv : inner ℝ c v = 0 := (Submodule.mem_orthogonal _ v).mp hvorth0 c hc0
      rw [← huv, inner_add_right, hcw, add_zero] at hcv
      exact hcv
    have huw : inner ℝ u w = 0 := (Submodule.mem_orthogonal _ w).mp hw u hu
    have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
    have hKu_w : inner ℝ (kneserOp m l u) w = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw (kneserOp m l u) (kneserOp_mapsTo_jSub (by omega) hu)
    have hKw_u : inner ℝ (kneserOp m l w) u = 0 := by
      rw [kneserOp_symm, real_inner_comm, hKu_w]
    set lam : ℝ := (-1 : ℝ) ^ (r + 1) * (Nat.choose (m - l - (r + 1)) (l - (r + 1)) : ℝ)
    have hKw_w : inner ℝ (kneserOp m l w) w = lam * inner ℝ w w := by
      have hrem := kneserOp_jSub_step (r := r + 1) (by omega) hrl w hw_in
      simp only [Nat.add_sub_cancel] at hrem
      have h0 : inner ℝ (kneserOp m l w - lam • w) w = 0 :=
        (Submodule.mem_orthogonal _ w).mp hw _ hrem
      rw [inner_sub_left, real_inner_smul_left] at h0
      linarith
    have hKv_v : inner ℝ (kneserOp m l v) v = inner ℝ (kneserOp m l u) u + lam * inner ℝ w w := by
      rw [← huv, map_add, inner_add_left, inner_add_right, inner_add_right, hKu_w, hKw_u, hKw_w]
      ring
    have hvv : inner ℝ v v = inner ℝ u u + inner ℝ w w := by
      rw [← huv, inner_add_left, inner_add_right, inner_add_right, huw, hwu]
      ring
    have hIH := ih (by omega) u hu hu_orth0
    have hlam_abs : |lam| ≤ (Nat.choose (m - l - 1) (l - 1) : ℝ) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hch : Nat.choose (m - l - (r + 1)) (l - (r + 1)) ≤ Nat.choose (m - l - 1) (l - 1) := by
        have h1 : m - l - (r + 1) = (m - l - 1) - r := by omega
        have h2 : l - (r + 1) = (l - 1) - r := by omega
        rw [h1, h2]
        exact choose_sub_le (m - l - 1) (l - 1) r (by omega) (by omega)
      exact_mod_cast hch
    have hww_nn : 0 ≤ inner ℝ w w := real_inner_self_nonneg
    calc |inner ℝ (kneserOp m l v) v|
        = |inner ℝ (kneserOp m l u) u + lam * inner ℝ w w| := by rw [hKv_v]
      _ ≤ |inner ℝ (kneserOp m l u) u| + |lam * inner ℝ w w| := abs_add_le _ _
      _ = |inner ℝ (kneserOp m l u) u| + |lam| * inner ℝ w w := by
          rw [abs_mul, abs_of_nonneg hww_nn]
      _ ≤ (Nat.choose (m - l - 1) (l - 1) : ℝ) * inner ℝ u u +
          (Nat.choose (m - l - 1) (l - 1) : ℝ) * inner ℝ w w := by
          have := mul_le_mul_of_nonneg_right hlam_abs hww_nn
          linarith
      _ = (Nat.choose (m - l - 1) (l - 1) : ℝ) * inner ℝ v v := by rw [hvv]; ring

private theorem kneser_alon_chung {m l : ℕ} (h2l : 2 * l ≤ m)
    (G : Finset (Finset ℕ)) (hG : G ⊆ kSubsets m l) :
    let M : ℝ := (Nat.choose m l : ℝ)
    let D : ℝ := (Nat.choose (m - l) l : ℝ)
    let lam : ℝ := (Nat.choose (m - l - 1) (l - 1) : ℝ)
    let α : ℝ := (G.card : ℝ) / M
    |(∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) - α ^ 2 * D * M| ≤
      lam * M * α * (1 - α) := by
  intro M D lam α
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast Nat.choose_pos (by omega : l ≤ m)
  have hcard_idx : (Fintype.card (KIdx m l) : ℝ) = M := by
    rw [Fintype.card_coe]
    dsimp [M]
    simp [kSubsets, Finset.card_powersetCard]
  let oneV : KEuc m l := indSup m l ∅
  let gV : KEuc m l := toKEuc (fun A => if A.1 ∈ G then (1 : ℝ) else 0)
  let v : KEuc m l := gV - α • oneV
  have hone_apply : ∀ A : KIdx m l, oneV A = 1 := fun A => by simp [oneV, indSup, toKEuc_apply]
  have hone_in : oneV ∈ jSub m l 0 := indSup_mem_jSub (by simp [mem_kSubsets])
  have hKone : kneserOp m l oneV = D • oneV := kneserOp_jSub_zero m l oneV hone_in
  have hsum_g : ∑ A : KIdx m l, gV A = (G.card : ℝ) := by
    simp only [gV, toKEuc_apply]
    rw [Finset.sum_coe_sort (kSubsets m l) (fun A => if A ∈ G then (1 : ℝ) else 0)]
    rw [← Finset.sum_subset hG (fun A _ hAG => by simp [hAG])]
    have h1 : ∑ A ∈ G, (if A ∈ G then (1 : ℝ) else 0) = ∑ _A ∈ G, (1 : ℝ) :=
      Finset.sum_congr rfl (fun A hA => if_pos hA)
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hone_v : inner ℝ oneV v = 0 := by
    rw [inner_kEuc]
    have hstep : ∑ A : KIdx m l, oneV A * v A = (∑ A : KIdx m l, gV A) - α * (Fintype.card (KIdx m l) : ℝ) := by
      simp_rw [hone_apply, one_mul]
      have hsub : ∀ A : KIdx m l, v A = gV A - α := fun A => by
        simp [v, hone_apply]
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [hstep, hsum_g, hcard_idx]
    dsimp [α]
    field_simp
    ring
  have hv_orth0 : v ∈ (jSub m l 0)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨R, hR⟩, rfl⟩
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (mem_kSubsets.mp hR).2
      subst hR0
      exact hone_v
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hv_in : v ∈ jSub m l l := by rw [jSub_top]; exact Submodule.mem_top
  have hspec := kneser_spectral_bound h2l le_rfl v hv_in hv_orth0
  -- Compute inner ℝ v v = M * α * (1 - α)
  have hvv : inner ℝ v v = M * α * (1 - α) := by
    rw [inner_kEuc]
    have hterm : ∀ A : KIdx m l, v A * v A = (1 - 2 * α) * gV A + α ^ 2 := by
      intro A
      have hvA : v A = gV A - α := by simp [v, hone_apply]
      rw [hvA]
      dsimp only [gV, toKEuc_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_g, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard_idx]
    have hGeq : (G.card : ℝ) = α * M := by
      dsimp [α]; field_simp
    rw [hGeq]; ring
  -- Compute inner ℝ (kneserOp m l v) v = inner ℝ (kneserOp m l gV) gV - α^2 * D * M
  have hKvv : inner ℝ (kneserOp m l v) v =
      (∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) - α ^ 2 * D * M := by
    have hone_one : inner ℝ oneV oneV = M := by
      rw [inner_kEuc]
      simp_rw [hone_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_idx]
    have hKgg : inner ℝ (kneserOp m l gV) gV = ∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0 := by
      rw [inner_kEuc]
      simp_rw [kneserOp_apply, Finset.sum_mul]
      have hrewrite : ∀ A : KIdx m l, ∑ B : KIdx m l, (if Disjoint A.1 B.1 then gV B else 0) * gV A =
          ∑ B : KIdx m l, (if Disjoint A.1 B.1 then gV B else 0) * (if A.1 ∈ G then (1 : ℝ) else 0) :=
        fun _ => rfl
      simp_rw [hrewrite]
      rw [Finset.sum_coe_sort (kSubsets m l) (fun A => ∑ B : KIdx m l, (if Disjoint A B.1 then gV B else 0) * (if A ∈ G then (1 : ℝ) else 0))]
      have hstep1 : ∑ A ∈ kSubsets m l, ∑ B : KIdx m l,
          (if Disjoint A B.1 then gV B else 0) * (if A ∈ G then (1 : ℝ) else 0) =
          ∑ A ∈ G, ∑ B : KIdx m l, if Disjoint A B.1 then gV B else 0 := by
        rw [← Finset.sum_subset hG]
        · apply Finset.sum_congr rfl; intro A hA; simp [hA]
        · intro A _ hAG; apply Finset.sum_eq_zero; intro B _; simp [hAG]
      rw [hstep1]
      apply Finset.sum_congr rfl
      intro A _
      have hrewriteB : ∀ B : KIdx m l, (if Disjoint A B.1 then gV B else 0) =
          if Disjoint A B.1 then (if B.1 ∈ G then (1 : ℝ) else 0) else 0 :=
        fun _ => rfl
      simp_rw [hrewriteB]
      rw [Finset.sum_coe_sort (kSubsets m l) (fun B => if Disjoint A B then (if B ∈ G then (1 : ℝ) else 0) else 0)]
      rw [← Finset.sum_subset hG]
      · apply Finset.sum_congr rfl; intro B hB; simp [hB]
      · intro B _ hBG; simp [hBG]
    have hg_eq : gV = v + α • oneV := by dsimp [v]; abel
    have hKv_one : inner ℝ (kneserOp m l v) oneV = 0 := by
      rw [kneserOp_symm, hKone, real_inner_smul_right, real_inner_comm, hone_v, mul_zero]
    have hKone_v : inner ℝ (kneserOp m l oneV) v = 0 := by
      rw [hKone, real_inner_smul_left, hone_v, mul_zero]
    have hexp : inner ℝ (kneserOp m l gV) gV =
        inner ℝ (kneserOp m l v) v + α ^ 2 * D * M := by
      rw [hg_eq, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hKv_one, hKone_v, hKone, real_inner_smul_left, hone_one]
      ring
    linarith
  rw [← hKvv]
  calc |inner ℝ (kneserOp m l v) v|
      ≤ lam * inner ℝ v v := hspec
    _ = lam * (M * α * (1 - α)) := by rw [hvv]
    _ = lam * M * α * (1 - α) := by ring

-- Permutation helpers for uniform t-matching marginals
private theorem exists_perm_map_one {m l : ℕ} {A1 A2 : Finset ℕ}
    (h1 : A1 ∈ kSubsets m l) (h2 : A2 ∈ kSubsets m l) :
    ∃ σ : Equiv.Perm ℕ, (∀ x, x ∈ Finset.Icc 1 m ↔ σ x ∈ Finset.Icc 1 m) ∧ A1.image σ = A2 := by
  have h1k := mem_kSubsets.mp h1
  have h2k := mem_kSubsets.mp h2
  set C1 := Finset.Icc 1 m \ A1
  set C2 := Finset.Icc 1 m \ A2
  have hcA : Fintype.card ↥A1 = Fintype.card ↥A2 := by simp [h1k.2, h2k.2]
  have hcC : Fintype.card ↥C1 = Fintype.card ↥C2 := by
    simp only [Fintype.card_coe, C1, C2, Finset.card_sdiff_of_subset h1k.1,
      Finset.card_sdiff_of_subset h2k.1, h1k.2, h2k.2]
  let eA : ↥A1 ≃ ↥A2 := Fintype.equivOfCardEq hcA
  let eC : ↥C1 ≃ ↥C2 := Fintype.equivOfCardEq hcC
  let f : ℕ → ℕ := fun x =>
    if hA : x ∈ A1 then (eA ⟨x, hA⟩).1
    else if hC : x ∈ C1 then (eC ⟨x, hC⟩).1
    else x
  let g : ℕ → ℕ := fun y =>
    if hA : y ∈ A2 then (eA.symm ⟨y, hA⟩).1
    else if hC : y ∈ C2 then (eC.symm ⟨y, hC⟩).1
    else y
  have hfg : Function.LeftInverse g f := by
    intro x
    dsimp only [f, g]
    by_cases hA : x ∈ A1
    · rw [dif_pos hA, dif_pos (eA ⟨x, hA⟩).2]; simp
    · rw [dif_neg hA]
      by_cases hC : x ∈ C1
      · rw [dif_pos hC]
        have hnotA2 : (eC ⟨x, hC⟩).1 ∉ A2 := (Finset.mem_sdiff.mp (eC ⟨x, hC⟩).2).2
        rw [dif_neg hnotA2, dif_pos (eC ⟨x, hC⟩).2]; simp
      · rw [dif_neg hC]
        have hnotIcc : x ∉ Finset.Icc 1 m := fun hx => hC (Finset.mem_sdiff.mpr ⟨hx, hA⟩)
        have hnotA2 : x ∉ A2 := fun hx => hnotIcc (h2k.1 hx)
        have hnotC2 : x ∉ C2 := fun hx => hnotIcc (Finset.mem_sdiff.mp hx).1
        rw [dif_neg hnotA2, dif_neg hnotC2]
  have hgf : Function.RightInverse g f := by
    intro y
    dsimp only [f, g]
    by_cases hA : y ∈ A2
    · rw [dif_pos hA, dif_pos (eA.symm ⟨y, hA⟩).2]; simp
    · rw [dif_neg hA]
      by_cases hC : y ∈ C2
      · rw [dif_pos hC]
        have hnotA1 : (eC.symm ⟨y, hC⟩).1 ∉ A1 := (Finset.mem_sdiff.mp (eC.symm ⟨y, hC⟩).2).2
        rw [dif_neg hnotA1, dif_pos (eC.symm ⟨y, hC⟩).2]; simp
      · rw [dif_neg hC]
        have hnotIcc : y ∉ Finset.Icc 1 m := fun hy => hC (Finset.mem_sdiff.mpr ⟨hy, hA⟩)
        have hnotA1 : y ∉ A1 := fun hy => hnotIcc (h1k.1 hy)
        have hnotC1 : y ∉ C1 := fun hy => hnotIcc (Finset.mem_sdiff.mp hy).1
        rw [dif_neg hnotA1, dif_neg hnotC1]
  let σ : Equiv.Perm ℕ := ⟨f, g, hfg, hgf⟩
  refine ⟨σ, ?_, ?_⟩
  · intro x
    change x ∈ Finset.Icc 1 m ↔ f x ∈ Finset.Icc 1 m
    dsimp only [f]
    by_cases hA : x ∈ A1
    · rw [dif_pos hA]; exact ⟨fun _ => h2k.1 (eA ⟨x, hA⟩).2, fun _ => h1k.1 hA⟩
    · rw [dif_neg hA]
      by_cases hC : x ∈ C1
      · rw [dif_pos hC]
        exact ⟨fun _ => (Finset.mem_sdiff.mp (eC ⟨x, hC⟩).2).1, fun _ => (Finset.mem_sdiff.mp hC).1⟩
      · rw [dif_neg hC]
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA1, rfl⟩
      change f x ∈ A2
      dsimp only [f]; rw [dif_pos hxA1]; exact (eA ⟨x, hxA1⟩).2
    · intro hyA2
      refine ⟨(eA.symm ⟨y, hyA2⟩).1, (eA.symm ⟨y, hyA2⟩).2, ?_⟩
      change f (eA.symm ⟨y, hyA2⟩).1 = y
      dsimp only [f]; rw [dif_pos (eA.symm ⟨y, hyA2⟩).2]; simp

private theorem exists_perm_map_two {m l : ℕ} {A1 B1 A2 B2 : Finset ℕ}
    (hA1 : A1 ∈ kSubsets m l) (hB1 : B1 ∈ kSubsets m l) (hd1 : Disjoint A1 B1)
    (hA2 : A2 ∈ kSubsets m l) (hB2 : B2 ∈ kSubsets m l) (hd2 : Disjoint A2 B2) :
    ∃ σ : Equiv.Perm ℕ, (∀ x, x ∈ Finset.Icc 1 m ↔ σ x ∈ Finset.Icc 1 m) ∧
      A1.image σ = A2 ∧ B1.image σ = B2 := by
  have hA1k := mem_kSubsets.mp hA1
  have hB1k := mem_kSubsets.mp hB1
  have hA2k := mem_kSubsets.mp hA2
  have hB2k := mem_kSubsets.mp hB2
  set C1 := Finset.Icc 1 m \ (A1 ∪ B1)
  set C2 := Finset.Icc 1 m \ (A2 ∪ B2)
  have hcA : Fintype.card ↥A1 = Fintype.card ↥A2 := by simp [hA1k.2, hA2k.2]
  have hcB : Fintype.card ↥B1 = Fintype.card ↥B2 := by simp [hB1k.2, hB2k.2]
  have hcC : Fintype.card ↥C1 = Fintype.card ↥C2 := by
    simp only [Fintype.card_coe, C1, C2,
      Finset.card_sdiff_of_subset (Finset.union_subset hA1k.1 hB1k.1),
      Finset.card_sdiff_of_subset (Finset.union_subset hA2k.1 hB2k.1),
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hA1k.2, hB1k.2, hA2k.2, hB2k.2]
  let eA : ↥A1 ≃ ↥A2 := Fintype.equivOfCardEq hcA
  let eB : ↥B1 ≃ ↥B2 := Fintype.equivOfCardEq hcB
  let eC : ↥C1 ≃ ↥C2 := Fintype.equivOfCardEq hcC
  let f : ℕ → ℕ := fun x =>
    if hA : x ∈ A1 then (eA ⟨x, hA⟩).1
    else if hB : x ∈ B1 then (eB ⟨x, hB⟩).1
    else if hC : x ∈ C1 then (eC ⟨x, hC⟩).1
    else x
  let g : ℕ → ℕ := fun y =>
    if hA : y ∈ A2 then (eA.symm ⟨y, hA⟩).1
    else if hB : y ∈ B2 then (eB.symm ⟨y, hB⟩).1
    else if hC : y ∈ C2 then (eC.symm ⟨y, hC⟩).1
    else y
  have hfg : Function.LeftInverse g f := by
    intro x
    dsimp only [f, g]
    by_cases hA : x ∈ A1
    · rw [dif_pos hA, dif_pos (eA ⟨x, hA⟩).2]; simp
    · rw [dif_neg hA]
      by_cases hB : x ∈ B1
      · rw [dif_pos hB]
        have hnotA2 : (eB ⟨x, hB⟩).1 ∉ A2 := Finset.disjoint_right.mp hd2 (eB ⟨x, hB⟩).2
        rw [dif_neg hnotA2, dif_pos (eB ⟨x, hB⟩).2]; simp
      · rw [dif_neg hB]
        by_cases hC : x ∈ C1
        · rw [dif_pos hC]
          have hnotU : (eC ⟨x, hC⟩).1 ∉ A2 ∪ B2 := (Finset.mem_sdiff.mp (eC ⟨x, hC⟩).2).2
          have hnotA2 : (eC ⟨x, hC⟩).1 ∉ A2 := fun h => hnotU (Finset.mem_union_left _ h)
          have hnotB2 : (eC ⟨x, hC⟩).1 ∉ B2 := fun h => hnotU (Finset.mem_union_right _ h)
          rw [dif_neg hnotA2, dif_neg hnotB2, dif_pos (eC ⟨x, hC⟩).2]; simp
        · rw [dif_neg hC]
          have hnotIcc : x ∉ Finset.Icc 1 m := fun hx =>
            hC (Finset.mem_sdiff.mpr ⟨hx, fun hu => by rcases Finset.mem_union.mp hu with h | h; exact hA h; exact hB h⟩)
          have hnotA2 : x ∉ A2 := fun hx => hnotIcc (hA2k.1 hx)
          have hnotB2 : x ∉ B2 := fun hx => hnotIcc (hB2k.1 hx)
          have hnotC2 : x ∉ C2 := fun hx => hnotIcc (Finset.mem_sdiff.mp hx).1
          rw [dif_neg hnotA2, dif_neg hnotB2, dif_neg hnotC2]
  have hgf : Function.RightInverse g f := by
    intro y
    dsimp only [f, g]
    by_cases hA : y ∈ A2
    · rw [dif_pos hA, dif_pos (eA.symm ⟨y, hA⟩).2]; simp
    · rw [dif_neg hA]
      by_cases hB : y ∈ B2
      · rw [dif_pos hB]
        have hnotA1 : (eB.symm ⟨y, hB⟩).1 ∉ A1 := Finset.disjoint_right.mp hd1 (eB.symm ⟨y, hB⟩).2
        rw [dif_neg hnotA1, dif_pos (eB.symm ⟨y, hB⟩).2]; simp
      · rw [dif_neg hB]
        by_cases hC : y ∈ C2
        · rw [dif_pos hC]
          have hnotU : (eC.symm ⟨y, hC⟩).1 ∉ A1 ∪ B1 := (Finset.mem_sdiff.mp (eC.symm ⟨y, hC⟩).2).2
          have hnotA1 : (eC.symm ⟨y, hC⟩).1 ∉ A1 := fun h => hnotU (Finset.mem_union_left _ h)
          have hnotB1 : (eC.symm ⟨y, hC⟩).1 ∉ B1 := fun h => hnotU (Finset.mem_union_right _ h)
          rw [dif_neg hnotA1, dif_neg hnotB1, dif_pos (eC.symm ⟨y, hC⟩).2]; simp
        · rw [dif_neg hC]
          have hnotIcc : y ∉ Finset.Icc 1 m := fun hy =>
            hC (Finset.mem_sdiff.mpr ⟨hy, fun hu => by rcases Finset.mem_union.mp hu with h | h; exact hA h; exact hB h⟩)
          have hnotA1 : y ∉ A1 := fun hy => hnotIcc (hA1k.1 hy)
          have hnotB1 : y ∉ B1 := fun hy => hnotIcc (hB1k.1 hy)
          have hnotC1 : y ∉ C1 := fun hy => hnotIcc (Finset.mem_sdiff.mp hy).1
          rw [dif_neg hnotA1, dif_neg hnotB1, dif_neg hnotC1]
  let σ : Equiv.Perm ℕ := ⟨f, g, hfg, hgf⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro x
    change x ∈ Finset.Icc 1 m ↔ f x ∈ Finset.Icc 1 m
    dsimp only [f]
    by_cases hA : x ∈ A1
    · rw [dif_pos hA]; exact ⟨fun _ => hA2k.1 (eA ⟨x, hA⟩).2, fun _ => hA1k.1 hA⟩
    · rw [dif_neg hA]
      by_cases hB : x ∈ B1
      · rw [dif_pos hB]; exact ⟨fun _ => hB2k.1 (eB ⟨x, hB⟩).2, fun _ => hB1k.1 hB⟩
      · rw [dif_neg hB]
        by_cases hC : x ∈ C1
        · rw [dif_pos hC]
          exact ⟨fun _ => (Finset.mem_sdiff.mp (eC ⟨x, hC⟩).2).1, fun _ => (Finset.mem_sdiff.mp hC).1⟩
        · rw [dif_neg hC]
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA1, rfl⟩
      change f x ∈ A2
      dsimp only [f]; rw [dif_pos hxA1]; exact (eA ⟨x, hxA1⟩).2
    · intro hyA2
      refine ⟨(eA.symm ⟨y, hyA2⟩).1, (eA.symm ⟨y, hyA2⟩).2, ?_⟩
      change f (eA.symm ⟨y, hyA2⟩).1 = y
      dsimp only [f]; rw [dif_pos (eA.symm ⟨y, hyA2⟩).2]; simp
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxB1, rfl⟩
      change f x ∈ B2
      have hnotA1 : x ∉ A1 := Finset.disjoint_right.mp hd1 hxB1
      dsimp only [f]; rw [dif_neg hnotA1, dif_pos hxB1]; exact (eB ⟨x, hxB1⟩).2
    · intro hyB2
      refine ⟨(eB.symm ⟨y, hyB2⟩).1, (eB.symm ⟨y, hyB2⟩).2, ?_⟩
      change f (eB.symm ⟨y, hyB2⟩).1 = y
      have hnotA1 : (eB.symm ⟨y, hyB2⟩).1 ∉ A1 := Finset.disjoint_right.mp hd1 (eB.symm ⟨y, hyB2⟩).2
      dsimp only [f]; rw [dif_neg hnotA1, dif_pos (eB.symm ⟨y, hyB2⟩).2]; simp

private theorem map_perm_mem_tMatchingSpace {m l t : ℕ} {σ : Equiv.Perm ℕ}
    (hσ : ∀ x, x ∈ Finset.Icc 1 m ↔ σ x ∈ Finset.Icc 1 m)
    {T : Fin t → Finset ℕ} (hT : T ∈ tMatchingSpace m l t) :
    (fun r => (T r).image σ) ∈ tMatchingSpace m l t := by
  rcases Finset.mem_filter.mp hT with ⟨hpi, hdisj⟩
  rw [tMatchingSpace, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨?_, ?_⟩
  · intro r
    have hr := mem_kSubsets.mp (Fintype.mem_piFinset.mp hpi r)
    rw [mem_kSubsets]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ σ.injective, hr.2]⟩
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (hσ x).mp (hr.1 hx)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    rcases Finset.mem_image.mp hyi with ⟨xi, hxi, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨xj, hxj, heq⟩
    have hxeq : xj = xi := σ.injective heq
    exact Finset.disjoint_left.mp (hdisj i j hij) hxi (hxeq ▸ hxj)

private theorem tMatchingSpace_nonempty {m l t : ℕ} (htm : t * l ≤ m) :
    (tMatchingSpace m l t).Nonempty := by
  let T : Fin t → Finset ℕ := fun r => Finset.Icc (r.1 * l + 1) ((r.1 + 1) * l)
  refine ⟨T, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
  · intro r
    rw [mem_kSubsets]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      have : (r.1 + 1) * l ≤ t * l := Nat.mul_le_mul_right l r.2
      omega
    · rw [Nat.card_Icc]
      have : (r.1 + 1) * l = r.1 * l + l := by ring
      omega
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_Icc] at hxi hxj
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.1 + 1) * l ≤ j.1 * l := Nat.mul_le_mul_right l hlt
      omega
    · have : (j.1 + 1) * l ≤ i.1 * l := Nat.mul_le_mul_right l hgt
      omega

private theorem tMatchingSpace_fiber1_eq {m l t : ℕ} (i : Fin t)
    {A1 A2 : Finset ℕ} (h1 : A1 ∈ kSubsets m l) (h2 : A2 ∈ kSubsets m l) :
    ((tMatchingSpace m l t).filter (fun T => T i = A1)).card =
      ((tMatchingSpace m l t).filter (fun T => T i = A2)).card := by
  obtain ⟨σ, hσ, hmap⟩ := exists_perm_map_one h1 h2
  have hbij : ((tMatchingSpace m l t).filter (fun T => T i = A1)).image (fun T r => (T r).image σ) =
      (tMatchingSpace m l t).filter (fun T => T i = A2) := by
    ext T'
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨T, ⟨hT, hTi⟩, rfl⟩
      exact ⟨map_perm_mem_tMatchingSpace hσ hT, by dsimp only; rw [hTi, hmap]⟩
    · rintro ⟨hT', hT'i⟩
      have hσinv : ∀ x, x ∈ Finset.Icc 1 m ↔ σ.symm x ∈ Finset.Icc 1 m := by
        intro x; have := hσ (σ.symm x); simpa using this.symm
      refine ⟨fun r => (T' r).image σ.symm, ⟨map_perm_mem_tMatchingSpace hσinv hT', ?_⟩, ?_⟩
      · dsimp only; rw [hT'i, ← hmap]
        ext x; simp only [Finset.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ => by rw [← hy, Equiv.symm_apply_apply] at hx; exact hx ▸ hz,
               fun hx => ⟨σ x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply σ x⟩⟩
      · funext r; ext y; simp only [Finset.mem_image]
        exact ⟨fun ⟨x, ⟨z, hz, hx⟩, hy⟩ => by rw [← hx, Equiv.apply_symm_apply] at hy; exact hy ▸ hz,
               fun hy => ⟨σ.symm y, ⟨y, hy, rfl⟩, Equiv.apply_symm_apply σ y⟩⟩
  have hinj : Function.Injective (fun (T : Fin t → Finset ℕ) r => (T r).image σ) := by
    intro T1 T2 heq
    funext r
    have hr := congrFun heq r
    ext x
    have h1 := Finset.ext_iff.mp hr (σ x)
    simp only [Finset.mem_image, σ.injective.eq_iff, exists_eq_right] at h1
    exact h1
  rw [← hbij, Finset.card_image_of_injective _ hinj]

private theorem tMatchingSpace_fiber2_eq {m l t : ℕ} {i j : Fin t}
    {A1 B1 A2 B2 : Finset ℕ}
    (hA1 : A1 ∈ kSubsets m l) (hB1 : B1 ∈ kSubsets m l) (hd1 : Disjoint A1 B1)
    (hA2 : A2 ∈ kSubsets m l) (hB2 : B2 ∈ kSubsets m l) (hd2 : Disjoint A2 B2) :
    ((tMatchingSpace m l t).filter (fun T => T i = A1 ∧ T j = B1)).card =
      ((tMatchingSpace m l t).filter (fun T => T i = A2 ∧ T j = B2)).card := by
  obtain ⟨σ, hσ, hmapA, hmapB⟩ := exists_perm_map_two hA1 hB1 hd1 hA2 hB2 hd2
  have hbij : ((tMatchingSpace m l t).filter (fun T => T i = A1 ∧ T j = B1)).image (fun T r => (T r).image σ) =
      (tMatchingSpace m l t).filter (fun T => T i = A2 ∧ T j = B2) := by
    ext T'
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨T, ⟨hT, hTi, hTj⟩, rfl⟩
      exact ⟨map_perm_mem_tMatchingSpace hσ hT, by dsimp only; rw [hTi, hmapA], by dsimp only; rw [hTj, hmapB]⟩
    · rintro ⟨hT', hT'i, hT'j⟩
      have hσinv : ∀ x, x ∈ Finset.Icc 1 m ↔ σ.symm x ∈ Finset.Icc 1 m := by
        intro x; have := hσ (σ.symm x); simpa using this.symm
      refine ⟨fun r => (T' r).image σ.symm, ⟨map_perm_mem_tMatchingSpace hσinv hT', ?_, ?_⟩, ?_⟩
      · dsimp only; rw [hT'i, ← hmapA]
        ext x; simp only [Finset.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ => by rw [← hy, Equiv.symm_apply_apply] at hx; exact hx ▸ hz,
               fun hx => ⟨σ x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply σ x⟩⟩
      · dsimp only; rw [hT'j, ← hmapB]
        ext x; simp only [Finset.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ => by rw [← hy, Equiv.symm_apply_apply] at hx; exact hx ▸ hz,
               fun hx => ⟨σ x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply σ x⟩⟩
      · funext r; ext y; simp only [Finset.mem_image]
        exact ⟨fun ⟨x, ⟨z, hz, hx⟩, hy⟩ => by rw [← hx, Equiv.apply_symm_apply] at hy; exact hy ▸ hz,
               fun hy => ⟨σ.symm y, ⟨y, hy, rfl⟩, Equiv.apply_symm_apply σ y⟩⟩
  have hinj : Function.Injective (fun (T : Fin t → Finset ℕ) r => (T r).image σ) := by
    intro T1 T2 heq
    funext r
    have hr := congrFun heq r
    ext x
    have h1 := Finset.ext_iff.mp hr (σ x)
    simp only [Finset.mem_image, σ.injective.eq_iff, exists_eq_right] at h1
    exact h1
  rw [← hbij, Finset.card_image_of_injective _ hinj]

private theorem unifExp_etaInd {m l t : ℕ} (htm : t * l ≤ m)
    {G : Finset (Finset ℕ)} (hG : G ⊆ kSubsets m l) (i : Fin t) :
    unifExp (tMatchingSpace m l t) (etaInd G i) =
      (G.card : ℝ) / ((Nat.choose m l : ℕ) : ℝ) := by
  set Ω := tMatchingSpace m l t
  have hne : Ω.Nonempty := tMatchingSpace_nonempty htm
  obtain ⟨T0, hT0⟩ := hne
  set A0 := T0 i
  have hA0 : A0 ∈ kSubsets m l := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT0).1 i
  set c := (Ω.filter (fun T => T i = A0)).card
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨T0, Finset.mem_filter.mpr ⟨hT0, rfl⟩⟩
  have hsum_part : ∀ S : Finset (Finset ℕ), S ⊆ kSubsets m l →
      (Ω.filter (fun T => T i ∈ S)).card = S.card * c := by
    intro S hS
    have hbi : Ω.filter (fun T => T i ∈ S) = S.biUnion (fun A => Ω.filter (fun T => T i = A)) := by
      ext T; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hT, hTS⟩ => ⟨T i, hTS, hT, rfl⟩, fun ⟨A, hAS, hT, hTi⟩ => ⟨hT, hTi ▸ hAS⟩⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ A ∈ S, (Ω.filter (fun T => T i = A)).card
          = ∑ _A ∈ S, c := Finset.sum_congr rfl (fun A hA => tMatchingSpace_fiber1_eq i (hS hA) hA0)
        _ = S.card * c := by rw [Finset.sum_const, smul_eq_mul]
    · intro A hA B hB hAB
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hTA hTB
      exact hAB ((Finset.mem_filter.mp hTA).2.symm.trans (Finset.mem_filter.mp hTB).2)
  have hΩcard : Ω.card = Nat.choose m l * c := by
    have hall : Ω.filter (fun T => T i ∈ kSubsets m l) = Ω := by
      rw [Finset.filter_eq_self]
      intro T hT; exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 i
    rw [← hall, hsum_part (kSubsets m l) (Finset.Subset.refl _)]
    simp [kSubsets, Finset.card_powersetCard]
  have hGcard : (Ω.filter (fun T => T i ∈ G)).card = G.card * c := hsum_part G hG
  have hnum : ∑ T ∈ Ω, etaInd G i T = ((Ω.filter (fun T => T i ∈ G)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  unfold unifExp
  rw [hnum, hGcard, hΩcard]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hc_pos)
  push_cast
  field_simp

private theorem unifExp_etaInd_mul {m l t : ℕ} (htm : t * l ≤ m)
    {G : Finset (Finset ℕ)} (hG : G ⊆ kSubsets m l) {i j : Fin t} (hij : i ≠ j) :
    unifExp (tMatchingSpace m l t) (fun T => etaInd G i T * etaInd G j T) =
      (∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) /
        ((Nat.choose (m - l) l : ℝ) * (Nat.choose m l : ℝ)) := by
  set Ω := tMatchingSpace m l t
  have hne : Ω.Nonempty := tMatchingSpace_nonempty htm
  obtain ⟨T0, hT0⟩ := hne
  set A0 := T0 i
  set B0 := T0 j
  have hA0 : A0 ∈ kSubsets m l := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT0).1 i
  have hB0 : B0 ∈ kSubsets m l := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT0).1 j
  have hd0 : Disjoint A0 B0 := (Finset.mem_filter.mp hT0).2 i j hij
  set c := (Ω.filter (fun T => T i = A0 ∧ T j = B0)).card
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨T0, Finset.mem_filter.mpr ⟨hT0, rfl, rfl⟩⟩
  have hsum_part : ∀ S : Finset (Finset ℕ), S ⊆ kSubsets m l →
      (Ω.filter (fun T => T i ∈ S ∧ T j ∈ S)).card =
        ((S ×ˢ S).filter (fun p => Disjoint p.1 p.2)).card * c := by
    intro S hS
    set P := (S ×ˢ S).filter (fun p => Disjoint p.1 p.2)
    have hbi : Ω.filter (fun T => T i ∈ S ∧ T j ∈ S) =
        P.biUnion (fun p => Ω.filter (fun T => T i = p.1 ∧ T j = p.2)) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_biUnion, P, Finset.mem_product]
      constructor
      · rintro ⟨hT, hTi, hTj⟩
        have hdisj : Disjoint (T i) (T j) := (Finset.mem_filter.mp hT).2 i j hij
        exact ⟨(T i, T j), ⟨⟨hTi, hTj⟩, hdisj⟩, hT, rfl, rfl⟩
      · rintro ⟨⟨A, B⟩, ⟨⟨hAS, hBS⟩, _⟩, hT, hTi, hTj⟩
        exact ⟨hT, hTi ▸ hAS, hTj ▸ hBS⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ p ∈ P, (Ω.filter (fun T => T i = p.1 ∧ T j = p.2)).card
          = ∑ _p ∈ P, c := Finset.sum_congr rfl (fun p hp => by
              rcases Finset.mem_filter.mp hp with ⟨hprod, hdisj⟩
              rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
              exact tMatchingSpace_fiber2_eq (hS hp1) (hS hp2) hdisj hA0 hB0 hd0)
        _ = P.card * c := by rw [Finset.sum_const, smul_eq_mul]
    · intro p1 _ p2 _ hpne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_filter.mp hT1 with ⟨_, h1i, h1j⟩
      rcases Finset.mem_filter.mp hT2 with ⟨_, h2i, h2j⟩
      exact hpne (Prod.ext (h1i.symm.trans h2i) (h1j.symm.trans h2j))
  have hPfull : ((kSubsets m l ×ˢ kSubsets m l).filter (fun p => Disjoint p.1 p.2)).card =
      Nat.choose m l * Nat.choose (m - l) l := by
    have hbi : (kSubsets m l ×ˢ kSubsets m l).filter (fun p => Disjoint p.1 p.2) =
        (kSubsets m l).biUnion (fun A => ((Finset.Icc 1 m \ A).powersetCard l).image (fun B => (A, B))) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        mem_kSubsets, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨hAsub, hAc⟩, ⟨hBsub, hBc⟩⟩, hdisj⟩
        refine ⟨A, ⟨hAsub, hAc⟩, B, ⟨?_, hBc⟩, rfl⟩
        intro x hxB
        exact Finset.mem_sdiff.mpr ⟨hBsub hxB, Finset.disjoint_right.mp hdisj hxB⟩
      · rintro ⟨A', ⟨hAsub, hAc⟩, B', ⟨hBsub, hBc⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        refine ⟨⟨⟨hAsub, hAc⟩, ⟨fun x hx => (Finset.mem_sdiff.mp (hBsub hx)).1, hBc⟩⟩, ?_⟩
        rw [Finset.disjoint_right]
        intro x hxB; exact (Finset.mem_sdiff.mp (hBsub hxB)).2
    rw [hbi, Finset.card_biUnion]
    · calc ∑ A ∈ kSubsets m l, (((Finset.Icc 1 m \ A).powersetCard l).image (fun B => (A, B))).card
          = ∑ A ∈ kSubsets m l, Nat.choose (m - l) l := by
            apply Finset.sum_congr rfl
            intro A hA
            have hAk := mem_kSubsets.mp hA
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              Finset.card_powersetCard, Finset.card_sdiff_of_subset hAk.1, hAk.2]
            simp
        _ = Nat.choose m l * Nat.choose (m - l) l := by
            rw [Finset.sum_const, smul_eq_mul]; simp [kSubsets, Finset.card_powersetCard]
    · intro A1 _ A2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hΩcard : Ω.card = (Nat.choose m l * Nat.choose (m - l) l) * c := by
    have hall : Ω.filter (fun T => T i ∈ kSubsets m l ∧ T j ∈ kSubsets m l) = Ω := by
      rw [Finset.filter_eq_self]
      intro T hT
      exact ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 i,
             Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 j⟩
    rw [← hall, hsum_part (kSubsets m l) (Finset.Subset.refl _), hPfull]
  have hGcard : (Ω.filter (fun T => T i ∈ G ∧ T j ∈ G)).card =
      ((G ×ˢ G).filter (fun p => Disjoint p.1 p.2)).card * c := hsum_part G hG
  have hPG_sum : (((G ×ˢ G).filter (fun p => Disjoint p.1 p.2)).card : ℝ) =
      ∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast; rfl
  have hnum : ∑ T ∈ Ω, etaInd G i T * etaInd G j T =
      ((Ω.filter (fun T => T i ∈ G ∧ T j ∈ G)).card : ℝ) := by
    have hpt : ∀ T ∈ Ω, etaInd G i T * etaInd G j T = if T i ∈ G ∧ T j ∈ G then (1 : ℝ) else 0 := by
      intro T _; dsimp only [etaInd]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hpt, Finset.card_filter]
    push_cast; rfl
  unfold unifExp
  rw [hnum, hGcard, hΩcard]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hc_pos)
  push_cast
  rw [hPG_sum]
  field_simp

private theorem unifCov_eq_exp_mul_sub {α : Type*} (Ω : Finset α) (hne : Ω.Nonempty) (X Y : α → ℝ) :
    unifCov Ω X Y = unifExp Ω (fun ω => X ω * Y ω) - unifExp Ω X * unifExp Ω Y := by
  unfold unifCov unifExp
  have hcard : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Finset.card_pos.mpr hne))
  set mx := (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)
  set my := (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)
  have hsumX : ∑ ω ∈ Ω, X ω = mx * (Ω.card : ℝ) := by dsimp [mx]; field_simp
  have hsumY : ∑ ω ∈ Ω, Y ω = my * (Ω.card : ℝ) := by dsimp [my]; field_simp
  have hexp : ∑ ω ∈ Ω, (X ω - mx) * (Y ω - my) =
      (∑ ω ∈ Ω, X ω * Y ω) - mx * (∑ ω ∈ Ω, Y ω) - my * (∑ ω ∈ Ω, X ω) + mx * my * (Ω.card : ℝ) := by
    have hpt : ∀ ω ∈ Ω, (X ω - mx) * (Y ω - my) = X ω * Y ω - mx * Y ω - my * X ω + mx * my :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, hsumX, hsumY]
  field_simp
  ring

theorem prove_claim_11 : claim_11 := by
  intro m l t htm G hG Ω α i j hij
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have hi := i.2
    have hj := j.2
    exact hij (Fin.ext (by omega))
  have hne : Ω.Nonempty := tMatchingSpace_nonempty htm
  rw [unifCov_eq_exp_mul_sub Ω hne, unifExp_etaInd htm hG i, unifExp_etaInd htm hG j,
    unifExp_etaInd_mul htm hG hij]
  -- Handle l = 0 separately
  by_cases hl0 : l = 0
  · subst hl0
    have hM1 : (Nat.choose m 0 : ℝ) = 1 := by simp
    have hD1 : (Nat.choose (m - 0) 0 : ℝ) = 1 := by simp
    have hGcard_le : G.card ≤ 1 := by
      calc G.card ≤ (kSubsets m 0).card := Finset.card_le_card hG
        _ = 1 := by simp [kSubsets, Finset.card_powersetCard]
    have hcases : G.card = 0 ∨ G.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hGe : G = ∅ := Finset.card_eq_zero.mp h0
      subst hGe
      simp [α]
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (mem_kSubsets.mp (hG (Finset.mem_singleton_self A))).2
      subst hA0
      simp [α, hM1, hD1]
  · have hl1 : 1 ≤ l := by omega
    have h2l : 2 * l ≤ m := by nlinarith
    have hAC := kneser_alon_chung h2l G hG
    set M : ℝ := (Nat.choose m l : ℝ)
    set D : ℝ := (Nat.choose (m - l) l : ℝ)
    set lam : ℝ := (Nat.choose (m - l - 1) (l - 1) : ℝ)
    have hMpos : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos (by omega : l ≤ m)
    have hDpos : 0 < D := by dsimp [D]; exact_mod_cast Nat.choose_pos (by omega : l ≤ m - l)
    have hDMpos : 0 < D * M := mul_pos hDpos hMpos
    have hα_eq : (G.card : ℝ) / ((Nat.choose m l : ℕ) : ℝ) = α := rfl
    have hstep1 : |(∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) / (D * M) - α * α| ≤
        (lam / D) * (α * (1 - α)) := by
      have hrewrite : (∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) / (D * M) - α * α =
          ((∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) - α ^ 2 * D * M) / (D * M) := by
        field_simp
      rw [hrewrite, abs_div, abs_of_pos hDMpos]
      rw [div_le_iff₀ hDMpos]
      have hAC' : |(∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) - α ^ 2 * D * M| ≤
          lam * M * α * (1 - α) := hAC
      have heqR : lam / D * (α * (1 - α)) * (D * M) = lam * M * α * (1 - α) := by
        field_simp
      linarith
    -- Show lam / D = l / (m - l) ≤ 1 / (t - 1)
    have hlamD : lam / D ≤ 1 / ((t : ℝ) - 1) := by
      have hid_nat : (m - l) * Nat.choose (m - l - 1) (l - 1) = l * Nat.choose (m - l) l := by
        cases hml : m - l with
        | zero => omega
        | succ a =>
          cases l with
          | zero => omega
          | succ l' =>
            simp only [Nat.add_sub_cancel]
            have := Nat.add_one_mul_choose_eq a l'
            linarith
      have hid : ((m - l : ℕ) : ℝ) * lam = (l : ℝ) * D := by dsimp [lam, D]; exact_mod_cast hid_nat
      have hml_pos : (0 : ℝ) < ((m - l : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - l by omega)
      have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have hlam_eq : lam / D = (l : ℝ) / ((m - l : ℕ) : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hDpos) (ne_of_gt hml_pos)]
        linarith
      rw [hlam_eq, div_le_div_iff₀ hml_pos ht1_pos]
      have hnat : (t - 1) * l ≤ m - l := by
        have : (t - 1) * l + l = t * l := by
          cases t with
          | zero => omega
          | succ t' => simp only [Nat.add_sub_cancel]; ring
        omega
      have hcast : ((t - 1 : ℕ) : ℝ) * (l : ℝ) ≤ ((m - l : ℕ) : ℝ) := by exact_mod_cast hnat
      have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      rw [ht1_cast] at hcast
      linarith
    have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos)
    have hα_le1 : α ≤ 1 := by
      dsimp [α]
      rw [div_le_one hMpos]
      have hle : G.card ≤ Nat.choose m l := by
        calc G.card ≤ (kSubsets m l).card := Finset.card_le_card hG
          _ = Nat.choose m l := by simp [kSubsets, Finset.card_powersetCard]
      dsimp [M]; exact_mod_cast hle
    have hα1α : 0 ≤ α * (1 - α) := mul_nonneg hα_nn (by linarith)
    calc |(∑ A ∈ G, ∑ B ∈ G, if Disjoint A B then (1 : ℝ) else 0) / (D * M) - α * α|
        ≤ (lam / D) * (α * (1 - α)) := hstep1
      _ ≤ (1 / ((t : ℝ) - 1)) * (α * (1 - α)) := mul_le_mul_of_nonneg_right hlamD hα1α
      _ = α * (1 - α) / ((t : ℝ) - 1) := by ring

private theorem etaRV_eq_sum_etaInd {m l t : ℕ} (hl : 1 ≤ l)
    (G : Finset (Finset ℕ)) {T : Fin t → Finset ℕ} (hT : T ∈ tMatchingSpace m l t) :
    etaRV G T = ∑ i : Fin t, etaInd G i T := by
  have hTinj : Function.Injective T := by
    intro i j heq
    by_contra hij
    have hdisj : Disjoint (T i) (T j) := (Finset.mem_filter.mp hT).2 i j hij
    have hcard : (T i).card = l := (mem_kSubsets.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hT).1 i)).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (T i).card)
    exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
  have hbij : G ∩ Finset.univ.image T = (Finset.univ.filter (fun i : Fin t => T i ∈ G)).image T := by
    ext A
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hAG, i, rfl⟩; exact ⟨i, hAG, rfl⟩
    · rintro ⟨i, hAG, rfl⟩; exact ⟨hAG, i, rfl⟩
  unfold etaRV etaInd
  rw [hbij, Finset.card_image_of_injective _ hTinj, Finset.card_filter]
  push_cast; rfl

theorem prove_claim_10 : claim_10 := by
  intro m l t hl ht htm G hG Ω α
  have hne : Ω.Nonempty := tMatchingSpace_nonempty htm
  have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hMpos : (0 : ℝ) < ((Nat.choose m l : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by nlinarith : l ≤ m)
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos)
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hMpos]
    have hle : G.card ≤ Nat.choose m l := by
      calc G.card ≤ (kSubsets m l).card := Finset.card_le_card hG
        _ = Nat.choose m l := by simp [kSubsets, Finset.card_powersetCard]
    exact_mod_cast hle
  have hα1α : 0 ≤ α * (1 - α) := mul_nonneg hα_nn (by linarith)
  -- Part 1: E[eta] = alpha * t
  have hmean : unifExp Ω (etaRV G) = α * (t : ℝ) := by
    unfold unifExp
    have hsum : ∑ T ∈ Ω, etaRV G T = ∑ i : Fin t, ∑ T ∈ Ω, etaInd G i T := by
      rw [Finset.sum_congr rfl (fun T hT => etaRV_eq_sum_etaInd hl G hT), Finset.sum_comm]
    rw [hsum, Finset.sum_div]
    have hterm : ∀ i : Fin t, (∑ T ∈ Ω, etaInd G i T) / (Ω.card : ℝ) = α :=
      fun i => unifExp_etaInd htm hG i
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine ⟨hmean, ?_⟩
  -- Part 2: Chebyshev bound using Var[eta] ≤ 2 * t * alpha * (1 - alpha)
  intro β hβ
  have hvar : unifExp Ω (fun T => (etaRV G T - α * (t : ℝ)) ^ 2) ≤ 2 * (t : ℝ) * (α * (1 - α)) := by
    have hpt : ∀ T ∈ Ω, (etaRV G T - α * (t : ℝ)) ^ 2 =
        ∑ i : Fin t, ∑ j : Fin t, (etaInd G i T - α) * (etaInd G j T - α) := by
      intro T hT
      have hdiff : etaRV G T - α * (t : ℝ) = ∑ i : Fin t, (etaInd G i T - α) := by
        rw [etaRV_eq_sum_etaInd hl G hT, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rw [hdiff, sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _; rw [Finset.mul_sum]
    have hvar_eq : unifExp Ω (fun T => (etaRV G T - α * (t : ℝ)) ^ 2) =
        ∑ i : Fin t, ∑ j : Fin t, unifCov Ω (etaInd G i) (etaInd G j) := by
      unfold unifExp
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      unfold unifCov
      dsimp only [Ω]
      rw [unifExp_etaInd htm hG i, unifExp_etaInd htm hG j]
      rfl
    rw [hvar_eq]
    have hdiag : ∀ i : Fin t, unifCov Ω (etaInd G i) (etaInd G i) = α * (1 - α) := by
      intro i
      rw [unifCov_eq_exp_mul_sub Ω hne, unifExp_etaInd htm hG i]
      have hsq : (fun T => etaInd G i T * etaInd G i T) = etaInd G i := by
        funext T; dsimp only [etaInd]; split_ifs <;> ring
      rw [hsq, unifExp_etaInd htm hG i]; ring
    by_cases ht1 : t = 1
    · subst ht1
      have h1 : ∑ i : Fin 1, ∑ j : Fin 1, unifCov Ω (etaInd G i) (etaInd G j) = α * (1 - α) := by
        simp [hdiag]
      rw [h1]; push_cast; linarith
    · have ht2 : 2 ≤ t := by omega
      have hinner : ∀ i : Fin t, ∑ j : Fin t, unifCov Ω (etaInd G i) (etaInd G j) ≤ 2 * (α * (1 - α)) := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i]
        have hoff : ∑ j ∈ Finset.univ.erase i, unifCov Ω (etaInd G i) (etaInd G j) ≤ α * (1 - α) := by
          calc ∑ j ∈ Finset.univ.erase i, unifCov Ω (etaInd G i) (etaInd G j)
              ≤ ∑ _j ∈ Finset.univ.erase i, (α * (1 - α) / ((t : ℝ) - 1)) := by
                apply Finset.sum_le_sum
                intro j hj
                have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
                exact (abs_le.mp (prove_claim_11 m l t htm G hG i j hji)).2
            _ = (((Finset.univ.erase i).card : ℕ) : ℝ) * (α * (1 - α) / ((t : ℝ) - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = α * (1 - α) := by
                have hc : (Finset.univ.erase i).card = t - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
                rw [hc, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
                have ht1_ne : (t : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
                  linarith
                field_simp
        linarith
      calc ∑ i : Fin t, ∑ j : Fin t, unifCov Ω (etaInd G i) (etaInd G j)
          ≤ ∑ _i : Fin t, (2 * (α * (1 - α))) := Finset.sum_le_sum (fun i _ => hinner i)
        _ = 2 * (t : ℝ) * (α * (1 - α)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Markov's inequality on (eta - alpha * t)^2
  set E := @Finset.filter _ (fun B => β * (t : ℝ) ≤ |etaRV G B - α * (t : ℝ)|)
    (Classical.decPred _) Ω
  have hmarkov : (β * (t : ℝ)) ^ 2 * (E.card : ℝ) ≤ ∑ T ∈ Ω, (etaRV G T - α * (t : ℝ)) ^ 2 := by
    calc (β * (t : ℝ)) ^ 2 * (E.card : ℝ)
        = ∑ _T ∈ E, (β * (t : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ T ∈ E, (etaRV G T - α * (t : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro T hT
          have hge : β * (t : ℝ) ≤ |etaRV G T - α * (t : ℝ)| := (Finset.mem_filter.mp hT).2
          have hnn : 0 ≤ β * (t : ℝ) := mul_nonneg (le_of_lt hβ) (Nat.cast_nonneg t)
          have hsq := mul_self_le_mul_self hnn hge
          rw [← sq, ← sq, sq_abs] at hsq
          exact hsq
      _ ≤ ∑ T ∈ Ω, (etaRV G T - α * (t : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hbt_pos : 0 < (β * (t : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hβ htpos)
  unfold unifProb
  have hdiv : (E.card : ℝ) / (Ω.card : ℝ) ≤
      unifExp Ω (fun T => (etaRV G T - α * (t : ℝ)) ^ 2) / (β * (t : ℝ)) ^ 2 := by
    unfold unifExp
    rw [div_div, div_le_div_iff₀ hΩpos (mul_pos hΩpos hbt_pos)]
    nlinarith
  calc (E.card : ℝ) / (Ω.card : ℝ)
      ≤ unifExp Ω (fun T => (etaRV G T - α * (t : ℝ)) ^ 2) / (β * (t : ℝ)) ^ 2 := hdiv
    _ ≤ (2 * (t : ℝ) * (α * (1 - α))) / (β * (t : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hvar (le_of_lt hbt_pos)
    _ = 2 * α * (1 - α) / (β ^ 2 * (t : ℝ)) := by
        have hβne : β ≠ 0 := ne_of_gt hβ
        have htne : (t : ℝ) ≠ 0 := ne_of_gt htpos
        field_simp

-- ==================== LP DUALITY, PROP 20, COR 23 (REFUTED), LEMMA 30 ====================

private theorem isFracMatching_zero (n : ℕ) (F : Finset (Finset ℕ)) :
    isFracMatching n F (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, fun i _ => ?_⟩
  simp

private theorem fracMatchNum_set_nonempty (n : ℕ) (F : Finset (Finset ℕ)) :
    {t : ℝ | ∃ w, isFracMatching n F w ∧ t = ∑ A ∈ F, w A}.Nonempty :=
  ⟨0, fun _ => 0, isFracMatching_zero n F, by simp⟩

private theorem fracMatchNum_set_bddAbove (n : ℕ) (F : Finset (Finset ℕ)) :
    BddAbove {t : ℝ | ∃ w, isFracMatching n F w ∧ t = ∑ A ∈ F, w A} := by
  refine ⟨(F.card : ℝ), ?_⟩
  rintro t ⟨w, hw, rfl⟩
  calc ∑ A ∈ F, w A ≤ ∑ _A ∈ F, (1 : ℝ) := Finset.sum_le_sum (fun A hA => (hw.1 A hA).2)
    _ = (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem sum_le_fracMatchNum {n : ℕ} {F : Finset (Finset ℕ)} {w : Finset ℕ → ℝ}
    (hw : isFracMatching n F w) : ∑ A ∈ F, w A ≤ fracMatchNum n F :=
  le_csSup (fracMatchNum_set_bddAbove n F) ⟨w, hw, rfl⟩

private theorem fracMatchNum_nonneg (n : ℕ) (F : Finset (Finset ℕ)) :
    0 ≤ fracMatchNum n F := by
  have h := sum_le_fracMatchNum (isFracMatching_zero n F)
  simpa using h

private theorem fracMatchNum_le_of_cover {n : ℕ} {F : Finset (Finset ℕ)}
    (hFsub : ∀ A ∈ F, A ⊆ Finset.Icc 1 n)
    {y : ℕ → ℝ} (hy0 : ∀ i ∈ Finset.Icc 1 n, 0 ≤ y i)
    (hycov : ∀ A ∈ F, 1 ≤ ∑ i ∈ A, y i) :
    fracMatchNum n F ≤ ∑ i ∈ Finset.Icc 1 n, y i := by
  apply csSup_le (fracMatchNum_set_nonempty n F)
  rintro t ⟨w, hw, rfl⟩
  have h1 : ∑ A ∈ F, w A ≤ ∑ A ∈ F, w A * (∑ i ∈ A, y i) := by
    apply Finset.sum_le_sum
    intro A hA
    have hnn : 0 ≤ w A := (hw.1 A hA).1
    nlinarith [hycov A hA]
  have hswap : ∑ A ∈ F, w A * (∑ i ∈ A, y i) =
      ∑ i ∈ Finset.Icc 1 n, y i * (∑ A ∈ F.filter (fun A => i ∈ A), w A) := by
    have hA_eq : ∀ A ∈ F, w A * (∑ i ∈ A, y i) =
        ∑ i ∈ Finset.Icc 1 n, if i ∈ A then y i * w A else 0 := by
      intro A hA
      rw [Finset.mul_sum, ← Finset.sum_subset (hFsub A hA) (fun i _ hiA => if_neg hiA)]
      apply Finset.sum_congr rfl
      intro i hiA; rw [if_pos hiA]; ring
    rw [Finset.sum_congr rfl hA_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_filter]
  have h2 : ∑ i ∈ Finset.Icc 1 n, y i * (∑ A ∈ F.filter (fun A => i ∈ A), w A) ≤
      ∑ i ∈ Finset.Icc 1 n, y i := by
    apply Finset.sum_le_sum
    intro i hi
    have hload := hw.2.2 i hi
    have hyn := hy0 i hi
    nlinarith
  linarith

/-- Finite LP duality via Hahn-Banach separation: nu*(F) < t implies a fractional vertex cover of total weight < t. -/
private theorem exists_fracVertexCover_of_fracMatchNum_lt {n : ℕ} {F : Finset (Finset ℕ)}
    (hFsub : ∀ A ∈ F, A ⊆ Finset.Icc 1 n ∧ A.Nonempty)
    {t : ℝ} (ht : fracMatchNum n F < t) :
    ∃ y : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 n, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ A ∈ F, 1 ≤ ∑ i ∈ A, y i) ∧
      (∑ i ∈ Finset.Icc 1 n, y i) < t := by
  have htpos : 0 < t := lt_of_le_of_lt (fracMatchNum_nonneg n F) ht
  by_cases hFe : F = ∅
  · subst hFe
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, fun A hA => (Finset.notMem_empty A hA).elim, ?_⟩
    simpa using htpos
  · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
    -- Work in Fin n → ℝ directly
    let L : (↥F → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w i => ∑ e : ↥F, if (i.1 + 1) ∈ e.1 then w e else 0
        map_add' := fun w1 w2 => by
          ext i; simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
        map_smul' := fun c w => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring }
    let Δ : Set (↥F → ℝ) := {w | (∀ e : ↥F, 0 ≤ w e) ∧ ∑ e : ↥F, w e = t}
    let K : Set (Fin n → ℝ) := L '' Δ
    let Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i : Fin n, x i ≤ 1}
    have hΔ_conv : Convex ℝ Δ := by
      intro w1 hw1 w2 hw2 a b ha hb hab
      refine ⟨fun e => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hw1.1 e, hw2.1 e], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hw1.2, hw2.2]
      nlinarith
    have hΔ_compact : IsCompact Δ := by
      have hbox : IsCompact (Set.pi Set.univ (fun _ : ↥F => Set.Icc (0 : ℝ) t)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hsub : Δ ⊆ Set.pi Set.univ (fun _ : ↥F => Set.Icc (0 : ℝ) t) := by
        intro w hw e _
        refine ⟨hw.1 e, ?_⟩
        have hle : w e ≤ ∑ e' : ↥F, w e' :=
          Finset.single_le_sum (fun e' _ => hw.1 e') (Finset.mem_univ e)
        linarith [hw.2]
      have hclosed : IsClosed Δ := by
        have h1 : IsClosed {w : ↥F → ℝ | ∀ e : ↥F, 0 ≤ w e} := by
          rw [show {w : ↥F → ℝ | ∀ e : ↥F, 0 ≤ w e} = ⋂ e : ↥F, {w | 0 ≤ w e} by ext; simp]
          exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
        have hsum_cont : Continuous (fun w : ↥F → ℝ => ∑ e : ↥F, w e) := by
          have hgen : ∀ s : Finset ↥F, Continuous (fun w : ↥F → ℝ => ∑ e ∈ s, w e) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simpa using continuous_const
            | cons a s ha ih =>
              simp_rw [Finset.sum_cons]
              exact (continuous_apply a).add ih
          exact hgen Finset.univ
        have h2 : IsClosed {w : ↥F → ℝ | ∑ e : ↥F, w e = t} :=
          isClosed_eq hsum_cont continuous_const
        exact h1.inter h2
      exact hbox.of_isClosed_subset hclosed hsub
    have hL_cont : Continuous L := L.continuous_of_finiteDimensional
    have hK_conv : Convex ℝ K := hΔ_conv.linear_image L
    have hK_compact : IsCompact K := hΔ_compact.image hL_cont
    have hQ_conv : Convex ℝ Q := by
      intro x hx y hy a b ha hb hab i
      dsimp only [Q] at hx hy ⊢
      change a * x i + b * y i ≤ 1
      nlinarith [hx i, hy i]
    have hQ_closed : IsClosed Q := by
      rw [show Q = ⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ 1} by ext; simp [Q]]
      exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
    have hdisj : Disjoint K Q := by
      rw [Set.disjoint_left]
      rintro x ⟨w, hwΔ, rfl⟩ hxQ
      let wf : Finset ℕ → ℝ := fun A => if hA : A ∈ F then w ⟨A, hA⟩ else 0
      have hwf_sum : ∑ A ∈ F, wf A = t := by
        have h1 : ∑ A ∈ F, wf A = ∑ e : ↥F, w e := by
          rw [← Finset.sum_coe_sort F wf]
          apply Finset.sum_congr rfl
          intro e _; simp [wf, e.2]
        rw [h1, hwΔ.2]
      have hwf_load : ∀ i ∈ Finset.Icc 1 n, (∑ A ∈ F.filter (fun A => i ∈ A), wf A) ≤ 1 := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        let idx : Fin n := ⟨i - 1, by omega⟩
        have hidx_eq : idx.1 + 1 = i := by dsimp [idx]; omega
        have hEq : ∑ A ∈ F.filter (fun A => i ∈ A), wf A = L w idx := by
          rw [Finset.sum_filter, ← Finset.sum_coe_sort F]
          apply Finset.sum_congr rfl
          intro e _
          dsimp only [wf]
          rw [dif_pos e.2, hidx_eq]
        rw [hEq]
        exact hxQ idx
      have hwf_match : isFracMatching n F wf := by
        refine ⟨?_, fun A hA => dif_neg hA, hwf_load⟩
        intro A hA
        have hnn : 0 ≤ wf A := by simp [wf, hA, hwΔ.1 ⟨A, hA⟩]
        obtain ⟨a, haA⟩ := (hFsub A hA).2
        have haIcc : a ∈ Finset.Icc 1 n := (hFsub A hA).1 haA
        have hle1 : wf A ≤ ∑ B ∈ F.filter (fun B => a ∈ B), wf B :=
          Finset.single_le_sum (fun B hB => by
            have hBF := (Finset.mem_filter.mp hB).1
            simp [wf, hBF, hwΔ.1 ⟨B, hBF⟩]) (Finset.mem_filter.mpr ⟨hA, haA⟩)
        exact ⟨hnn, le_trans hle1 (hwf_load a haIcc)⟩
      have hle_sup := sum_le_fracMatchNum hwf_match
      linarith
    obtain ⟨f, u, v, hfK, huv, hfQ⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_compact hQ_conv hQ_closed hdisj
    -- Extract coordinates y0 i = - f (Pi.single i 1)
    let y0 : Fin n → ℝ := fun i => - f (Pi.single i (1 : ℝ))
    have hf_eval : ∀ x : Fin n → ℝ, f x = - ∑ i : Fin n, y0 i * x i := by
      intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [y0]; ring
    have hy0_nn : ∀ i : Fin n, 0 ≤ y0 i := by
      intro i
      by_contra hneg
      push Not at hneg
      have hMpos : 0 < (|v| + 1) / (- y0 i) := div_pos (by positivity) (by linarith)
      let M : ℝ := (|v| + 1) / (- y0 i)
      let x : Fin n → ℝ := (-M) • Pi.single i (1 : ℝ)
      have hMpos' : 0 < M := hMpos
      have hxQ : x ∈ Q := by
        intro j
        change ((-M) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j ≤ 1
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp [Pi.single_eq_same]; linarith
        · simp [Pi.single_eq_of_ne hji]
      have hgt := hfQ x hxQ
      rw [hf_eval] at hgt
      have hsum : ∑ j : Fin n, y0 j * x j = - M * y0 i := by
        have hpt : ∀ j : Fin n, y0 j * x j = if j = i then - M * y0 i else 0 := by
          intro j
          change y0 j * (((-M) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j) = _
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp [Pi.single_eq_same]; ring
          · simp [Pi.single_eq_of_ne hji, hji]
        simp [hpt]
      rw [hsum] at hgt
      have hcalc : M * y0 i = -(|v| + 1) := by
        dsimp only [M]
        have hne : y0 i ≠ 0 := by linarith
        field_simp
      have hle : -|v| ≤ v := neg_abs_le v
      have hnegM : - (- M * y0 i) = M * y0 i := by ring
      linarith
    -- All-ones vector is in Q => ∑ y0 i < -v < -u
    have honesQ : (fun _ : Fin n => (1 : ℝ)) ∈ Q := fun _ => le_rfl
    have hsum_y0_lt : ∑ i : Fin n, y0 i < -v := by
      have hgt := hfQ (fun _ => 1) honesQ
      rw [hf_eval] at hgt
      simp only [mul_one] at hgt
      linarith
    have hnegv_pos : 0 < -v := by
      have hnn : 0 ≤ ∑ i : Fin n, y0 i := Finset.sum_nonneg (fun i _ => hy0_nn i)
      linarith
    have hnegu_pos : 0 < -u := by linarith
    -- For every A ∈ F, putting weight t on A gives -u < t * ∑_{i ∈ A} y0
    have hedge_gt : ∀ A ∈ F, -u < t * ∑ i : Fin n, if (i.1 + 1) ∈ A then y0 i else 0 := by
      intro A hA
      let wA : ↥F → ℝ := fun e => if e = ⟨A, hA⟩ then t else 0
      have hwA : wA ∈ Δ := by
        refine ⟨fun e => by dsimp only [wA]; split_ifs <;> linarith, ?_⟩
        dsimp only [wA]; simp
      have hlt := hfK (L wA) ⟨wA, hwA, rfl⟩
      rw [hf_eval] at hlt
      have hLw : ∀ i : Fin n, L wA i = if (i.1 + 1) ∈ A then t else 0 := by
        intro i
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, wA]
        have hpt : ∀ e : ↥F, (if i.1 + 1 ∈ e.1 then (if e = ⟨A, hA⟩ then t else 0) else 0) =
            if e = ⟨A, hA⟩ then (if i.1 + 1 ∈ A then t else 0) else 0 := by
          intro e
          by_cases he : e = ⟨A, hA⟩
          · subst he; simp
          · simp [he]
        simp [hpt]
      have hsum_eq : ∑ i : Fin n, y0 i * L wA i =
          t * ∑ i : Fin n, if (i.1 + 1) ∈ A then y0 i else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; rw [hLw i]; split_ifs <;> ring
      rw [hsum_eq] at hlt
      linarith
    -- Rescale and cap at 1 via yRaw
    let yRaw : ℕ → ℝ := fun j =>
      if hj : 1 ≤ j ∧ j ≤ n then (t / (-u)) * y0 ⟨j - 1, by omega⟩ else 0
    have hyRaw_nn : ∀ j, 0 ≤ yRaw j := by
      intro j; dsimp only [yRaw]
      split_ifs with hj
      · exact mul_nonneg (div_nonneg (le_of_lt htpos) (le_of_lt hnegu_pos)) (hy0_nn _)
      · exact le_rfl
    let y : ℕ → ℝ := fun j => min (yRaw j) 1
    have hyRaw_eval : ∀ i : Fin n, yRaw (i.1 + 1) = (t / (-u)) * y0 i := by
      intro i
      have hcond : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by have := i.2; omega⟩
      dsimp only [yRaw]
      rw [dif_pos hcond]
      have hfin : (⟨i.1 + 1 - 1, by have := i.2; omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel i.1 1)
      rw [hfin]
    refine ⟨y, ?_, ?_, ?_⟩
    · intro j _
      exact ⟨le_min (hyRaw_nn j) zero_le_one, min_le_right _ _⟩
    · intro A hA
      by_cases hex : ∃ j ∈ A, 1 ≤ yRaw j
      · rcases hex with ⟨j, hjA, hjge⟩
        have h1 : y j = 1 := min_eq_right hjge
        have hle : y j ≤ ∑ i ∈ A, y i :=
          Finset.single_le_sum (fun i _ => le_min (hyRaw_nn i) zero_le_one) hjA
        linarith
      · push Not at hex
        have hsum_y : ∑ j ∈ A, y j = (t / (-u)) * ∑ i : Fin n, if (i.1 + 1) ∈ A then y0 i else 0 := by
          have hA_eq : ∑ j ∈ A, y j = ∑ j ∈ Finset.Icc 1 n, if j ∈ A then yRaw j else 0 := by
            rw [← Finset.sum_subset (hFsub A hA).1 (fun j _ hjA => if_neg hjA)]
            apply Finset.sum_congr rfl
            intro j hjA
            rw [if_pos hjA]
            exact min_eq_left (le_of_lt (hex j hjA))
          have hbij : (∑ j ∈ Finset.Icc 1 n, if j ∈ A then yRaw j else 0) =
              ∑ i : Fin n, if (i.1 + 1) ∈ A then (t / (-u)) * y0 i else 0 := by
            symm
            refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
            · intro i1 _ i2 _ hEq; exact Fin.ext (by omega)
            · intro j hj
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
              exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hj1⟩
            · intro i _
              rw [hyRaw_eval i]
          rw [hA_eq, hbij, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _; split_ifs <;> ring
        rw [hsum_y]
        have hg := hedge_gt A hA
        have hstep : (t / (-u)) * ∑ i : Fin n, (if i.1 + 1 ∈ A then y0 i else 0) =
            (t * ∑ i : Fin n, (if i.1 + 1 ∈ A then y0 i else 0)) / (-u) := by ring
        rw [hstep, le_div_iff₀ hnegu_pos]
        linarith
    · have hle_raw : ∑ j ∈ Finset.Icc 1 n, y j ≤ (t / (-u)) * ∑ i : Fin n, y0 i := by
        have hbij : (∑ i : Fin n, (t / (-u)) * y0 i) = ∑ j ∈ Finset.Icc 1 n, yRaw j := by
          refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
          · intro i1 _ i2 _ hEq; exact Fin.ext (by omega)
          · intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hj1⟩
          · intro i _; exact (hyRaw_eval i).symm
        rw [Finset.mul_sum, hbij]
        exact Finset.sum_le_sum (fun j _ => min_le_left _ _)
      have hlt_t : (t / (-u)) * ∑ i : Fin n, y0 i < t := by
        have h1 : (t / (-u)) * ∑ i : Fin n, y0 i < (t / (-u)) * (-u) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos htpos hnegu_pos)
        have hu_ne : u ≠ 0 := by linarith
        have h2 : (t / (-u)) * (-u) = t := by field_simp
        linarith
      linarith

private theorem minDeg_le_deg {n d : ℕ} {F : Finset (Finset ℕ)} {S : Finset ℕ}
    (hS : S ∈ kSubsets n d) :
    minDeg n d F ≤ (F.filter (fun A => S ⊆ A)).card := by
  unfold minDeg
  have hne : (kSubsets n d).Nonempty := ⟨S, hS⟩
  rw [dif_pos hne]
  exact Finset.inf'_le _ hS

private theorem card_le_emcFracMaxR {n k : ℕ} {s : ℝ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ kSubsets n k) (hnu : fracMatchNum n F < s + 1) :
    F.card ≤ emcFracMaxR n k s := by
  unfold emcFracMaxR
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hnu⟩)

private theorem minDeg_le_diracFracMaxR {n k d : ℕ} {s : ℝ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ kSubsets n k) (hnu : fracMatchNum n F < s + 1) :
    minDeg n d F ≤ diracFracMaxR n k d s := by
  unfold diracFracMaxR
  exact Finset.le_sup (f := minDeg n d)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hnu⟩)

private theorem exists_diracFracMaxR_family {n k d : ℕ} {s : ℝ} (hs : -1 < s) :
    ∃ F : Finset (Finset ℕ), F ⊆ kSubsets n k ∧ fracMatchNum n F < s + 1 ∧
      minDeg n d F = diracFracMaxR n k d s := by
  set filt := @Finset.filter _ (fun F => fracMatchNum n F < s + 1) (Classical.decPred _)
    (kSubsets n k).powerset
  have hne : filt.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    have h0 : fracMatchNum n ∅ ≤ 0 := by
      have := fracMatchNum_le_of_cover (n := n) (F := ∅) (fun _ h => (Finset.notMem_empty _ h).elim)
        (y := fun _ => 0) (fun _ _ => le_rfl) (fun _ h => (Finset.notMem_empty _ h).elim)
      simpa using this
    linarith
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup filt hne (minDeg n d)
  rcases Finset.mem_filter.mp hFmem with ⟨hFsub, hFnu⟩
  exact ⟨F, Finset.mem_powerset.mp hFsub, hFnu, hFmax.symm⟩

private theorem exists_min_dSubset_avg {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (y : ℕ → ℝ) :
    ∃ S ∈ kSubsets n d,
      (∀ T ∈ kSubsets n d, ∑ i ∈ S, y i ≤ ∑ i ∈ T, y i) ∧
      (∀ u ∈ S, ∀ v ∈ Finset.Icc 1 n \ S, y u ≤ y v) ∧
      ((n : ℝ) * ∑ i ∈ S, y i ≤ (d : ℝ) * ∑ i ∈ Finset.Icc 1 n, y i) := by
  have hne : (kSubsets n d).Nonempty := by
    refine ⟨Finset.Icc 1 d, mem_kSubsets.mpr ⟨?_, by simp⟩⟩
    intro x hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image (kSubsets n d) (fun T => ∑ i ∈ T, y i) hne
  have hSk := mem_kSubsets.mp hSmem
  have huv : ∀ u ∈ S, ∀ v ∈ Finset.Icc 1 n \ S, y u ≤ y v := by
    intro u huS v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvIcc, hvS⟩
    let T := insert v (S.erase u)
    have hv_not : v ∉ S.erase u := fun h => hvS (Finset.mem_of_mem_erase h)
    have hTmem : T ∈ kSubsets n d := by
      rw [mem_kSubsets]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hvIcc, Finset.Subset.trans (Finset.erase_subset u S) hSk.1⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem huS, hSk.2]
      omega
    have hle := hSmin T hTmem
    have hsumT : ∑ i ∈ T, y i = y v + ∑ i ∈ S.erase u, y i := Finset.sum_insert hv_not
    have hsumS : y u + ∑ i ∈ S.erase u, y i = ∑ i ∈ S, y i := Finset.add_sum_erase S y huS
    linarith
  have havg : (n : ℝ) * ∑ i ∈ S, y i ≤ (d : ℝ) * ∑ i ∈ Finset.Icc 1 n, y i := by
    have hsplit : ∑ i ∈ Finset.Icc 1 n, y i = (∑ u ∈ S, y u) + ∑ v ∈ Finset.Icc 1 n \ S, y v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSk.1]
    have hcross : (n - d : ℕ) * ∑ u ∈ S, y u ≤ (d : ℝ) * ∑ v ∈ Finset.Icc 1 n \ S, y v := by
      have hcardC : (Finset.Icc 1 n \ S).card = n - d := by
        rw [Finset.card_sdiff_of_subset hSk.1, hSk.2]; simp
      calc ((n - d : ℕ) : ℝ) * ∑ u ∈ S, y u
          = ∑ _v ∈ Finset.Icc 1 n \ S, ∑ u ∈ S, y u := by
            rw [Finset.sum_const, hcardC, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Finset.Icc 1 n \ S, ∑ _u ∈ S, y v := by
            apply Finset.sum_le_sum
            intro v hv
            exact Finset.sum_le_sum (fun u hu => huv u hu v hv)
        _ = (d : ℝ) * ∑ v ∈ Finset.Icc 1 n \ S, y v := by
            simp_rw [Finset.sum_const, hSk.2, nsmul_eq_mul, ← Finset.mul_sum]
    have hnd : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hdn
    rw [hnd] at hcross
    rw [hsplit]
    nlinarith
  exact ⟨S, hSmem, hSmin, huv, havg⟩

/-- Generalized Proposition 20 for real threshold s ≥ 0 with k * (s + 1) ≤ n. -/
private theorem diracFracMaxR_le_emcFracMaxR {n k d : ℕ} {s : ℝ}
    (hk : 1 ≤ k) (hdk : d < k) (hs0 : 0 ≤ s) (hnk : (k : ℝ) * (s + 1) ≤ (n : ℝ)) :
    diracFracMaxR n k d s ≤ emcFracMaxR (n - d) (k - d) s := by
  obtain ⟨F, hFsub, hFnu, hFdeg⟩ := exists_diracFracMaxR_family (n := n) (k := k) (d := d) (by linarith : -1 < s)
  rw [← hFdeg]
  by_cases hd0 : d = 0
  · subst hd0
    have h0mem : (∅ : Finset ℕ) ∈ kSubsets n 0 := by simp [mem_kSubsets]
    have hdeg_le : minDeg n 0 F ≤ F.card := by
      calc minDeg n 0 F ≤ (F.filter (fun A => ∅ ⊆ A)).card := minDeg_le_deg h0mem
        _ = F.card := by simp
    simp only [Nat.sub_zero]
    exact le_trans hdeg_le (card_le_emcFracMaxR hFsub hFnu)
  · have hd1 : 1 ≤ d := by omega
    have hkn : k ≤ n := by
      have h1 : (k : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast h1
    have hFne : ∀ A ∈ F, A ⊆ Finset.Icc 1 n ∧ A.Nonempty := by
      intro A hA
      have hAk := mem_kSubsets.mp (hFsub hA)
      exact ⟨hAk.1, Finset.card_pos.mp (by omega)⟩
    obtain ⟨y, hy01, hycov, hysum⟩ := exists_fracVertexCover_of_fracMatchNum_lt hFne hFnu
    obtain ⟨S, hSmem, _, hSuv, hSavg⟩ := exists_min_dSubset_avg hd1 (by omega : d ≤ n) y
    have hSk := mem_kSubsets.mp hSmem
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    set a : ℝ := (∑ u ∈ S, y u) / (d : ℝ)
    have ha_nn : 0 ≤ a := div_nonneg (Finset.sum_nonneg (fun u hu => (hy01 u (hSk.1 hu)).1)) (le_of_lt hdpos)
    have hda : (d : ℝ) * a = ∑ u ∈ S, y u := by dsimp [a]; field_simp
    have hna_le : (n : ℝ) * a ≤ ∑ i ∈ Finset.Icc 1 n, y i := by
      have : (n : ℝ) * ((d : ℝ) * a) ≤ (d : ℝ) * ∑ i ∈ Finset.Icc 1 n, y i := by rw [hda]; exact hSavg
      nlinarith
    have hka_lt1 : (k : ℝ) * a < 1 := by
      have h1 : (k : ℝ) * (s + 1) * a ≤ (n : ℝ) * a := mul_le_mul_of_nonneg_right hnk ha_nn
      have h2 : (n : ℝ) * a < s + 1 := lt_of_le_of_lt hna_le hysum
      have hsp : (0 : ℝ) < s + 1 := by linarith
      nlinarith
    have hdenom_pos : 0 < 1 - (k : ℝ) * a := by linarith
    -- Relabel U := Icc 1 n \ S onto Icc 1 (n - d) via orderEmbOfFin
    set U := Finset.Icc 1 n \ S
    have hUcard : U.card = n - d := by
      rw [Finset.card_sdiff_of_subset hSk.1, hSk.2]; simp
    let emb : Fin (n - d) ↪o ℕ := U.orderEmbOfFin hUcard
    let linkF : Finset (Finset ℕ) := (F.filter (fun A => S ⊆ A)).image (fun A => A \ S)
    let mapSet : Finset ℕ → Finset ℕ := fun B =>
      (Finset.univ.filter (fun idx : Fin (n - d) => emb idx ∈ B)).image (fun idx => idx.1 + 1)
    let F' : Finset (Finset ℕ) := linkF.image mapSet
    have hmap_card_eq : ∀ B ⊆ U, (mapSet B).card = B.card ∧ mapSet B ⊆ Finset.Icc 1 (n - d) := by
      intro B hBU
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by omega))]
        refine Finset.card_bij (fun idx _ => emb idx) ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro i1 _ i2 _ hEq; exact emb.injective hEq
        · intro x hxB
          have hxU : x ∈ U := hBU hxB
          have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxU
          rcases hmem with ⟨idx, rfl⟩
          exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, rfl⟩
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨idx, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by have := idx.2; omega⟩
    have hF'sub : F' ⊆ kSubsets (n - d) (k - d) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨A, hAF, rfl⟩
      rcases Finset.mem_filter.mp hAF with ⟨hA, hSA⟩
      have hAk := mem_kSubsets.mp (hFsub hA)
      have hsubU : A \ S ⊆ U := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hAk.1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hm := hmap_card_eq (A \ S) hsubU
      rw [mem_kSubsets]
      refine ⟨hm.2, ?_⟩
      rw [hm.1, Finset.card_sdiff_of_subset hSA, hAk.2, hSk.2]
    -- Show |F'| = |(F.filter (S ⊆ ·))|
    have hlink_card : linkF.card = (F.filter (fun A => S ⊆ A)).card := by
      apply Finset.card_image_of_injOn
      intro A1 hA1 A2 hA2 hEq
      have hS1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA1)).2
      have hS2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA2)).2
      dsimp only at hEq
      rw [← Finset.sdiff_union_of_subset hS1, ← Finset.sdiff_union_of_subset hS2, hEq]
    have hF'card : F'.card = linkF.card := by
      apply Finset.card_image_of_injOn
      intro B1 hB1 B2 hB2 hEq
      have hB1U : B1 ⊆ U := by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB1) with ⟨A, hAF, rfl⟩
        intro x hx; exact Finset.mem_sdiff.mpr ⟨(mem_kSubsets.mp (hFsub (Finset.mem_filter.mp hAF).1)).1
          (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hB2U : B2 ⊆ U := by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB2) with ⟨A, hAF, rfl⟩
        intro x hx; exact Finset.mem_sdiff.mpr ⟨(mem_kSubsets.mp (hFsub (Finset.mem_filter.mp hAF).1)).1
          (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      ext x
      by_cases hxU : x ∈ U
      · have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxU
        rcases hmem with ⟨idx, rfl⟩
        have hiff := Finset.ext_iff.mp hEq (idx.1 + 1)
        simp only [mapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        constructor
        · intro hx1
          rcases hiff.mp ⟨idx, hx1, rfl⟩ with ⟨idx', hx2, heq'⟩
          have : idx' = idx := Fin.ext (by omega)
          rwa [← this]
        · intro hx2
          rcases hiff.mpr ⟨idx, hx2, rfl⟩ with ⟨idx', hx1, heq'⟩
          have : idx' = idx := Fin.ext (by omega)
          rwa [← this]
      · exact ⟨fun h => (hxU (hB1U h)).elim, fun h => (hxU (hB2U h)).elim⟩
    -- Fractional vertex cover z on [n - d] with total weight < s + 1
    -- First show a ≤ y v for all v ∈ U
    have ha_le_U : ∀ v ∈ U, a ≤ y v := by
      intro v hv
      have hsum_le : ∑ u ∈ S, y u ≤ (d : ℝ) * y v := by
        calc ∑ u ∈ S, y u ≤ ∑ _u ∈ S, y v := Finset.sum_le_sum (fun u hu => hSuv u hu v hv)
          _ = (d : ℝ) * y v := by rw [Finset.sum_const, hSk.2, nsmul_eq_mul]
      dsimp only [a]
      rwa [div_le_iff₀ hdpos, mul_comm]
    let z : ℕ → ℝ := fun j =>
      if hj : 1 ≤ j ∧ j ≤ n - d then (y (emb ⟨j - 1, by omega⟩) - a) / (1 - (k : ℝ) * a) else 0
    have hz_nn : ∀ j ∈ Finset.Icc 1 (n - d), 0 ≤ z j := by
      intro j hj
      have hjIcc := Finset.mem_Icc.mp hj
      dsimp only [z]; rw [dif_pos hjIcc]
      apply div_nonneg _ (le_of_lt hdenom_pos)
      have hmem : emb ⟨j - 1, by omega⟩ ∈ U := Finset.orderEmbOfFin_mem U hUcard _
      linarith [ha_le_U _ hmem]
    have hz_cov : ∀ C ∈ F', 1 ≤ ∑ j ∈ C, z j := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨A, hAF, rfl⟩
      rcases Finset.mem_filter.mp hAF with ⟨hA, hSA⟩
      have hAk := mem_kSubsets.mp (hFsub hA)
      have hsubU : A \ S ⊆ U := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hAk.1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hsum_eq : ∑ j ∈ mapSet (A \ S), z j =
          ((∑ x ∈ A \ S, y x) - ((k - d : ℕ) : ℝ) * a) / (1 - (k : ℝ) * a) := by
        have hbij : ∑ j ∈ mapSet (A \ S), z j =
            ∑ x ∈ A \ S, (y x - a) / (1 - (k : ℝ) * a) := by
          have hex : ∀ x ∈ A \ S, ∃ idx : Fin (n - d), emb idx = x := by
            intro x hx
            have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hsubU hx
            exact this
          symm
          refine Finset.sum_bij (fun x hx => (hex x hx).choose.1 + 1) ?_ ?_ ?_ ?_
          · intro x hx
            set idx := (hex x hx).choose
            have hidx : emb idx = x := (hex x hx).choose_spec
            exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.symm ▸ hx⟩, rfl⟩
          · intro x1 hx1 x2 hx2 hEq
            have h1 : emb (hex x1 hx1).choose = x1 := (hex x1 hx1).choose_spec
            have h2 : emb (hex x2 hx2).choose = x2 := (hex x2 hx2).choose_spec
            have hidx_eq : (hex x1 hx1).choose = (hex x2 hx2).choose := Fin.ext (by omega)
            rw [← h1, ← h2, hidx_eq]
          · intro j hj
            rcases Finset.mem_image.mp hj with ⟨idx, hidx, rfl⟩
            have hx : emb idx ∈ A \ S := (Finset.mem_filter.mp hidx).2
            refine ⟨emb idx, hx, ?_⟩
            have hspec : emb (hex (emb idx) hx).choose = emb idx := (hex (emb idx) hx).choose_spec
            have heq := emb.injective hspec
            exact congrArg (fun i : Fin (n - d) => i.1 + 1) heq
          · intro x hx
            set idx := (hex x hx).choose
            have hidx : emb idx = x := (hex x hx).choose_spec
            have hcond : 1 ≤ idx.1 + 1 ∧ idx.1 + 1 ≤ n - d := ⟨by omega, by have := idx.2; omega⟩
            dsimp only [z]; rw [dif_pos hcond]
            have hfin : (⟨idx.1 + 1 - 1, by have := idx.2; omega⟩ : Fin (n - d)) = idx :=
              Fin.ext (Nat.add_sub_cancel idx.1 1)
            rw [hfin, hidx]
        rw [hbij, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_sdiff_of_subset hSA, hAk.2, hSk.2, nsmul_eq_mul]
      rw [hsum_eq, one_le_div hdenom_pos]
      have hAsplit : ∑ x ∈ A, y x = (∑ u ∈ S, y u) + ∑ x ∈ A \ S, y x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSA]
      have hkd : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
      rw [hkd]
      linarith [hycov A hA]
    have hz_sum_lt : ∑ j ∈ Finset.Icc 1 (n - d), z j < s + 1 := by
      have hbij : ∑ j ∈ Finset.Icc 1 (n - d), z j =
          ∑ x ∈ U, (y x - a) / (1 - (k : ℝ) * a) := by
        refine Finset.sum_bij (fun j hj => emb ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.orderEmbOfFin_mem U hUcard _
        · intro j1 hj1 j2 hj2 hEq
          have h1 := Finset.mem_Icc.mp hj1
          have h2 := Finset.mem_Icc.mp hj2
          have := Fin.mk.inj (emb.injective hEq)
          omega
        · intro x hxU
          have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hxU
          rcases hmem with ⟨idx, rfl⟩
          refine ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by have := idx.2; omega⟩, ?_⟩
          have hfin : (⟨idx.1 + 1 - 1, by have := idx.2; omega⟩ : Fin (n - d)) = idx :=
            Fin.ext (Nat.add_sub_cancel idx.1 1)
          rw [hfin]
        · intro j hj
          have hjIcc := Finset.mem_Icc.mp hj
          dsimp only [z]; rw [dif_pos hjIcc]
      rw [hbij, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, hUcard, nsmul_eq_mul]
      rw [div_lt_iff₀ hdenom_pos]
      have hsplit : ∑ i ∈ Finset.Icc 1 n, y i = (∑ u ∈ S, y u) + ∑ x ∈ U, y x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSk.1]
      have hnd : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
      rw [hnd]
      nlinarith
    have hF'nu : fracMatchNum (n - d) F' < s + 1 := by
      have hle := fracMatchNum_le_of_cover (fun C hC => (mem_kSubsets.mp (hF'sub hC)).1) hz_nn hz_cov
      linarith
    calc minDeg n d F ≤ (F.filter (fun A => S ⊆ A)).card := minDeg_le_deg hSmem
      _ = F'.card := by rw [hF'card, hlink_card]
      _ ≤ emcFracMaxR (n - d) (k - d) s := card_le_emcFracMaxR hF'sub hF'nu

theorem prove_claim_17 : claim_17 := by
  intro n k d s hk hs hdk hnk
  unfold diracFracMax emcFracMax
  exact diracFracMaxR_le_emcFracMaxR hk hdk (Nat.cast_nonneg s) (by exact_mod_cast hnk)

-- Helper lemmas for Lemma 30 (monotonicity and continuity of cStar on [0, 1/k))
private theorem emcFracMaxR_le_const_weight {n k : ℕ} {s : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (hs : -1 < s) :
    (emcFracMaxR n k s : ℝ) ≤ (s + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) := by
  set filt := @Finset.filter _ (fun F => fracMatchNum n F < s + 1) (Classical.decPred _)
    (kSubsets n k).powerset
  have hne : filt.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    have h0 : fracMatchNum n ∅ ≤ 0 := by
      have := fracMatchNum_le_of_cover (n := n) (F := ∅) (fun _ h => (Finset.notMem_empty _ h).elim)
        (y := fun _ => 0) (fun _ _ => le_rfl) (fun _ h => (Finset.notMem_empty _ h).elim)
      simpa using this
    linarith
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup filt hne Finset.card
  rcases Finset.mem_filter.mp hFmem with ⟨hFpow, hFnu⟩
  have hFsub : F ⊆ kSubsets n k := Finset.mem_powerset.mp hFpow
  change ((filt.sup Finset.card : ℕ) : ℝ) ≤ (s + 1) * (Nat.choose (n - 1) (k - 1) : ℝ)
  rw [hFmax]
  set degMax : ℕ := Nat.choose (n - 1) (k - 1)
  have hdeg_pos : 0 < degMax := Nat.choose_pos (by omega)
  have hdegR_pos : (0 : ℝ) < (degMax : ℝ) := by exact_mod_cast hdeg_pos
  let w : Finset ℕ → ℝ := fun A => if A ∈ F then (1 : ℝ) / (degMax : ℝ) else 0
  have hw_match : isFracMatching n F w := by
    refine ⟨?_, fun A hA => if_neg hA, ?_⟩
    · intro A hA
      dsimp only [w]; rw [if_pos hA]
      refine ⟨div_nonneg zero_le_one (le_of_lt hdegR_pos), ?_⟩
      rw [div_le_one hdegR_pos]
      exact_mod_cast hdeg_pos
    · intro i hi
      have hsum : ∑ A ∈ F.filter (fun A => i ∈ A), w A =
          ((F.filter (fun A => i ∈ A)).card : ℝ) / (degMax : ℝ) := by
        have h1 : ∀ A ∈ F.filter (fun A => i ∈ A), w A = (1 : ℝ) / (degMax : ℝ) := by
          intro A hA; exact if_pos (Finset.mem_filter.mp hA).1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum, div_le_one hdegR_pos]
      have hcard_le : (F.filter (fun A => i ∈ A)).card ≤ degMax := by
        have hsub : (F.filter (fun A => i ∈ A)).image (fun A => A.erase i) ⊆
            ((Finset.Icc 1 n).erase i).powersetCard (k - 1) := by
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
          rcases Finset.mem_filter.mp hA with ⟨hAF, hiA⟩
          have hAk := mem_kSubsets.mp (hFsub hAF)
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
            hAk.1 (Finset.mem_of_mem_erase hx)⟩, by rw [Finset.card_erase_of_mem hiA, hAk.2]⟩
        have hinj : Set.InjOn (fun A : Finset ℕ => A.erase i) (F.filter (fun A => i ∈ A)) := by
          intro A1 hA1 A2 hA2 hEq
          dsimp only at hEq
          have hi1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA1)).2
          have hi2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA2)).2
          rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, hEq]
        calc (F.filter (fun A => i ∈ A)).card
            = ((F.filter (fun A => i ∈ A)).image (fun A => A.erase i)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (((Finset.Icc 1 n).erase i).powersetCard (k - 1)).card := Finset.card_le_card hsub
          _ = degMax := by
              rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi, Nat.card_Icc]
              have : n + 1 - 1 - 1 = n - 1 := by omega
              rw [this]
      exact_mod_cast hcard_le
  have hsum_w : ∑ A ∈ F, w A = (F.card : ℝ) / (degMax : ℝ) := by
    have h1 : ∀ A ∈ F, w A = (1 : ℝ) / (degMax : ℝ) := fun A hA => if_pos hA
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
  have hle_nu := sum_le_fracMatchNum hw_match
  rw [hsum_w] at hle_nu
  have hlt : (F.card : ℝ) / (degMax : ℝ) < s + 1 := lt_of_le_of_lt hle_nu hFnu
  exact le_of_lt ((div_lt_iff₀ hdegR_pos).mp hlt)

private theorem cStar_seq_bounds (k d : ℕ) (x : ℝ) (n : ℕ) :
    0 ≤ (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) ∧
    (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases h0 : Nat.choose (n - d) (k - d) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hle : diracFracMaxR n k d (x * (n : ℝ)) ≤ Nat.choose (n - d) (k - d) := by
      unfold diracFracMaxR
      rw [Finset.sup_le_iff]
      intro F hF
      have hFsub : F ⊆ kSubsets n k := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
      by_cases hdle : d ≤ n
      · have hSmem : Finset.Icc 1 d ∈ kSubsets n d :=
          mem_kSubsets.mpr ⟨fun a ha => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,
            by have := (Finset.mem_Icc.mp ha).2; omega⟩, by simp⟩
        calc minDeg n d F ≤ (F.filter (fun A => Finset.Icc 1 d ⊆ A)).card := minDeg_le_deg hSmem
          _ ≤ ((Finset.Icc 1 n \ Finset.Icc 1 d).powersetCard (k - d)).card := by
              have hsub : (F.filter (fun A => Finset.Icc 1 d ⊆ A)).image (fun A => A \ Finset.Icc 1 d) ⊆
                  (Finset.Icc 1 n \ Finset.Icc 1 d).powersetCard (k - d) := by
                intro B hB
                rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
                rcases Finset.mem_filter.mp hA with ⟨hAF, hSA⟩
                have hAk := mem_kSubsets.mp (hFsub hAF)
                rw [Finset.mem_powersetCard]
                refine ⟨fun a ha => Finset.mem_sdiff.mpr ⟨hAk.1 (Finset.mem_sdiff.mp ha).1,
                  (Finset.mem_sdiff.mp ha).2⟩, ?_⟩
                rw [Finset.card_sdiff_of_subset hSA, hAk.2]; simp
              have hinj : Set.InjOn (fun A => A \ Finset.Icc 1 d) (F.filter (fun A => Finset.Icc 1 d ⊆ A)) := by
                intro A1 hA1 A2 hA2 hEq
                dsimp only at hEq
                have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA1)).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA2)).2
                rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
              rw [← Finset.card_image_of_injOn hinj]
              exact Finset.card_le_card hsub
          _ = Nat.choose (n - d) (k - d) := by
              rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (mem_kSubsets.mp hSmem).1]
              simp
      · have hemp : kSubsets n d = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          have h1 := Finset.card_le_card (mem_kSubsets.mp hS).1
          have h2 := (mem_kSubsets.mp hS).2
          simp only [Nat.card_Icc] at h1
          omega
        unfold minDeg; simp [hemp]
    exact_mod_cast hle

private theorem limsup_bdd_le_add {a b : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1)
    (hle : ∀ᶠ n in Filter.atTop, a n ≤ b n + c) :
    Filter.limsup a Filter.atTop ≤ Filter.limsup b Filter.atTop + c := by
  have hba : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => (ha n).2))⟩
  have hca : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop a :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => (ha n).1)
  have hbb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop b :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => (hb n).2))⟩
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop b :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => (hb n).1)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hev_b : ∀ᶠ n in Filter.atTop, b n < Filter.limsup b Filter.atTop + ε :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hbb
  have hev_a : ∀ᶠ n in Filter.atTop, a n ≤ Filter.limsup b Filter.atTop + c + ε := by
    filter_upwards [hle, hev_b] with n h1 h2
    linarith
  exact Filter.limsup_le_of_le hca hev_a

private theorem cStar_mono (k d : ℕ) : Monotone (cStar k d) := by
  intro x y hxy
  unfold cStar
  apply Filter.limsup_le_limsup
  · apply Filter.Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hle : diracFracMaxR n k d (x * (n : ℝ)) ≤ diracFracMaxR n k d (y * (n : ℝ)) := by
      unfold diracFracMaxR
      apply Finset.sup_mono
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFp, hFnu⟩
      refine Finset.mem_filter.mpr ⟨hFp, ?_⟩
      have hxn : x * (n : ℝ) ≤ y * (n : ℝ) := mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n)
      linarith
    exact_mod_cast hle
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => (cStar_seq_bounds k d x n).1)
  · exact ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => (cStar_seq_bounds k d y n).2))⟩

private theorem cStar_zero_eq (k d : ℕ) (hk : 1 ≤ k) : cStar k d 0 = 0 := by
  unfold cStar
  have hseq : ∀ n : ℕ, (diracFracMaxR n k d (0 * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) = 0 := by
    intro n
    have h0 : diracFracMaxR n k d (0 * (n : ℝ)) = 0 := by
      rw [zero_mul]
      unfold diracFracMaxR
      apply Nat.eq_zero_of_le_zero
      rw [Finset.sup_le_iff]
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFp, hFnu⟩
      have hFe : F = ∅ := by
        by_contra hne
        obtain ⟨A, hAF⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        let w : Finset ℕ → ℝ := fun B => if B = A then 1 else 0
        have hw : isFracMatching n F w := by
          refine ⟨fun B _ => by dsimp only [w]; split_ifs <;> norm_num,
                  fun B hBF => by dsimp only [w]; exact if_neg (fun (h : B = A) => hBF (h.symm ▸ hAF)),
                  fun i _ => ?_⟩
          have hsum : ∑ B ∈ F.filter (fun B => i ∈ B), w B ≤ ∑ B ∈ F, w B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun B _ _ => by dsimp only [w]; split_ifs <;> norm_num)
          have htot : ∑ B ∈ F, w B = 1 := by
            dsimp only [w]; rw [Finset.sum_ite_eq', if_pos hAF]
          linarith
        have h1 := sum_le_fracMatchNum hw
        have htot : ∑ B ∈ F, w B = 1 := by dsimp only [w]; rw [Finset.sum_ite_eq', if_pos hAF]
        linarith
      subst hFe
      unfold minDeg
      split_ifs with h
      · have hle := Finset.inf'_le (fun S => ((∅ : Finset (Finset ℕ)).filter (fun A => S ⊆ A)).card) h.choose_spec
        exact hle.trans (by simp)
      · exact le_rfl
    rw [h0]
    simp
  simp_rw [hseq]
  exact Filter.limsup_const (0 : ℝ)

private theorem cStar_le_mul (k d : ℕ) (hk : 1 ≤ k) (hdk : d < k)
    {x : ℝ} (hx0 : 0 ≤ x) (hxk : x < 1 / (k : ℝ)) :
    0 ≤ cStar k d x ∧ cStar k d x ≤ ((k - d : ℕ) : ℝ) * x := by
  have h0le : 0 ≤ cStar k d x := by
    rw [← cStar_zero_eq k d hk]
    exact cStar_mono k d hx0
  refine ⟨h0le, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1kx : 0 < 1 - (k : ℝ) * x := by
    have : (k : ℝ) * x < 1 := by rwa [lt_div_iff₀ hkpos, mul_comm] at hxk
    linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) ≤
        ((k - d : ℕ) : ℝ) * x + ε := by
    obtain ⟨N1, hN1⟩ := exists_nat_gt ((k : ℝ) / (1 - (k : ℝ) * x))
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((((k - d : ℕ) : ℝ) * ((d : ℝ) * x + 1)) / ε + (d : ℝ))
    refine Filter.eventually_atTop.mpr ⟨max (max N1 N2) (k + d + 1), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnk_nat : k + d + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnk_real : (k : ℝ) * (x * (n : ℝ) + 1) ≤ (n : ℝ) := by
      have hgt : (k : ℝ) / (1 - (k : ℝ) * x) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
      have hmul := (div_lt_iff₀ h1kx).mp hgt
      linarith
    have hstep1 := diracFracMaxR_le_emcFracMaxR (n := n) (k := k) (d := d) (s := x * (n : ℝ))
      hk hdk (mul_nonneg hx0 (Nat.cast_nonneg n)) hnk_real
    have hstep2 := emcFracMaxR_le_const_weight (n := n - d) (k := k - d) (s := x * (n : ℝ))
      (by omega) (by omega) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hchoose_id : (n - d) * Nat.choose (n - d - 1) (k - d - 1) =
        (k - d) * Nat.choose (n - d) (k - d) := by
      cases hnd : n - d with
      | zero => omega
      | succ a =>
        cases hkd : k - d with
        | zero => omega
        | succ b =>
          simp only [Nat.add_sub_cancel]
          have := Nat.add_one_mul_choose_eq a b
          linarith
    have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - d by omega)
    have hch_pos : (0 : ℝ) < ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - d ≤ n - d)
    have hratio : ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) =
        ((k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hch_pos) (ne_of_gt hnd_pos)]
      have hcast : ((n - d : ℕ) : ℝ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) =
          ((k - d : ℕ) : ℝ) * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by exact_mod_cast hchoose_id
      linarith
    have hbound1 : (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) ≤
        (x * (n : ℝ) + 1) * (((k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ)) := by
      have h1 : (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) ≤ (emcFracMaxR (n - d) (k - d) (x * (n : ℝ)) : ℝ) := by
        exact_mod_cast hstep1
      have h2 : (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) ≤
          (x * (n : ℝ) + 1) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) := le_trans h1 hstep2
      calc (diracFracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ)
          ≤ ((x * (n : ℝ) + 1) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ)) /
              ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hch_pos)
        _ = (x * (n : ℝ) + 1) * (((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) /
              ((Nat.choose (n - d) (k - d) : ℕ) : ℝ)) := by ring
        _ = (x * (n : ℝ) + 1) * (((k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ)) := by rw [hratio]
    have hnd_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
    have hdiff : (x * (n : ℝ) + 1) * (((k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ)) - ((k - d : ℕ) : ℝ) * x =
        ((k - d : ℕ) : ℝ) * ((d : ℝ) * x + 1) / ((n - d : ℕ) : ℝ) := by
      have hne : ((n - d : ℕ) : ℝ) ≠ 0 := ne_of_gt hnd_pos
      field_simp
      rw [hnd_cast]; ring
    have hsmall : ((k - d : ℕ) : ℝ) * ((d : ℝ) * x + 1) / ((n - d : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ hnd_pos]
      have hN2_lt : (((k - d : ℕ) : ℝ) * ((d : ℝ) * x + 1)) / ε + (d : ℝ) < (n : ℝ) :=
        lt_of_lt_of_le hN2 (by exact_mod_cast hn2)
      have hN2_sub : (((k - d : ℕ) : ℝ) * ((d : ℝ) * x + 1)) / ε < (n : ℝ) - (d : ℝ) := by linarith
      have := (div_lt_iff₀ hε).mp hN2_sub
      rw [hnd_cast]; linarith
    linarith
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => (cStar_seq_bounds k d x n).1)) hev

set_option maxHeartbeats 400000 in
/-- Key Drop Lemma for Lemma 30: for y ∈ (0, 1/k) and ε ∈ (0, 1/2), cStar y - k*ε ≤ cStar (y - δ). -/
private theorem cStar_drop_lemma (k d : ℕ) (hk : 1 ≤ k) (hdk : d < k)
    {y ε : ℝ} (hy0 : 0 < y) (hyk : y < 1 / (k : ℝ)) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    let δ := ε * y * (1 / (k : ℝ) - y) / 8
    cStar k d y ≤ cStar k d (y - δ) + (k : ℝ) * ε := by
  intro δ
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgap : 0 < 1 / (k : ℝ) - y := by linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < y / 2 := by
    have h1 : 1 / (k : ℝ) - y < 1 := by
      have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (le_of_lt hkpos)
      linarith
    have h12 : ε * (1 / (k : ℝ) - y) < 1 / 2 := by nlinarith
    dsimp [δ]; nlinarith
  apply limsup_bdd_le_add (cStar_seq_bounds k d y) (cStar_seq_bounds k d (y - δ))
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((2 + (d : ℝ)) / (1 / (k : ℝ) - y))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / δ)
  refine Filter.eventually_atTop.mpr ⟨max (max N1 N2) (k + d + 2), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnk_nat : k + d + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hch_pos : (0 : ℝ) < ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - d ≤ n - d)
  have hyn_nn : 0 ≤ y * (n : ℝ) := mul_nonneg (le_of_lt hy0) (le_of_lt hnpos)
  obtain ⟨F, hFsub, hFnu, hFdeg⟩ := exists_diracFracMaxR_family (n := n) (k := k) (d := d)
    (s := y * (n : ℝ)) (by linarith)
  rw [← hFdeg]
  -- Case A: already nu*(F) < (y - δ) * n + 1
  by_cases hcase : fracMatchNum n F < (y - δ) * (n : ℝ) + 1
  · have hle : minDeg n d F ≤ diracFracMaxR n k d ((y - δ) * (n : ℝ)) :=
      minDeg_le_diracFracMaxR hFsub hcase
    have hdiv : (minDeg n d F : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) ≤
        (diracFracMaxR n k d ((y - δ) * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hch_pos)
    have hke : 0 ≤ (k : ℝ) * ε := mul_nonneg (le_of_lt hkpos) (le_of_lt hε0)
    linarith
  · -- Case B: (y - δ) * n + 1 ≤ nu*(F) < y * n + 1
    push Not at hcase
    have hFne : ∀ A ∈ F, A ⊆ Finset.Icc 1 n ∧ A.Nonempty := by
      intro A hA
      have hAk := mem_kSubsets.mp (hFsub hA)
      exact ⟨hAk.1, Finset.card_pos.mp (by omega)⟩
    obtain ⟨w, hw01, hwcov, hwsum⟩ := exists_fracVertexCover_of_fracMatchNum_lt hFne hFnu
    set H := (Finset.Icc 1 n).filter (fun i => 1 / (k : ℝ) ≤ w i)
    set s := H.card
    -- Lower bound s ≥ (y - δ) * n + 1 ≥ (y / 2) * n
    have hs_ge : (y / 2) * (n : ℝ) ≤ (s : ℝ) := by
      have hHcov : ∀ A ∈ F, 1 ≤ ∑ i ∈ A, (if i ∈ H then (1 : ℝ) else 0) := by
        intro A hA
        have hex : ∃ i ∈ A, i ∈ H := by
          by_contra hall
          push Not at hall
          have hlt1 : ∑ i ∈ A, w i < 1 := by
            have hAk := mem_kSubsets.mp (hFsub hA)
            have hlt_pt : ∀ i ∈ A, w i < 1 / (k : ℝ) := by
              intro i hiA
              have hnotH := hall i hiA
              have hiIcc := hAk.1 hiA
              by_contra hge; push Not at hge
              exact hnotH (Finset.mem_filter.mpr ⟨hiIcc, hge⟩)
            have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
            calc ∑ i ∈ A, w i < ∑ _i ∈ A, (1 / (k : ℝ)) :=
                  Finset.sum_lt_sum_of_nonempty hA_ne hlt_pt
              _ = 1 := by rw [Finset.sum_const, hAk.2, nsmul_eq_mul]; field_simp
          linarith [hwcov A hA]
        rcases hex with ⟨i, hiA, hiH⟩
        calc (1 : ℝ) = (if i ∈ H then (1 : ℝ) else 0) := (if_pos hiH).symm
          _ ≤ ∑ j ∈ A, (if j ∈ H then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun j => if j ∈ H then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) hiA
      have hnu_le_s := fracMatchNum_le_of_cover (fun A hA => (mem_kSubsets.mp (hFsub hA)).1)
        (y := fun i => if i ∈ H then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hHcov
      have hsumH : ∑ i ∈ Finset.Icc 1 n, (if i ∈ H then (1 : ℝ) else 0) = (s : ℝ) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 n).filter (fun i => i ∈ H) = H := by
          ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsumH] at hnu_le_s
      nlinarith
    -- Pick minimizing d-subset S (empty if d = 0) and average φ
    have hS_exists : ∃ S ∈ kSubsets n d, ∃ φ : ℝ,
        (0 ≤ φ) ∧
        (φ ≤ (∑ i ∈ Finset.Icc 1 n, w i) / (n : ℝ)) ∧
        (∑ u ∈ S, w u = (d : ℝ) * φ) ∧
        (∀ v ∈ Finset.Icc 1 n \ S, φ ≤ w v) ∧
        Disjoint S H := by
      have havg_lt : (∑ i ∈ Finset.Icc 1 n, w i) / (n : ℝ) < 1 / (k : ℝ) := by
        rw [div_lt_iff₀ hnpos]
        have h1 : (2 + (d : ℝ)) / (1 / (k : ℝ) - y) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
        have h2 := (div_lt_iff₀ hgap).mp h1
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨∅, by simp [mem_kSubsets], 0, le_rfl,
          div_nonneg (Finset.sum_nonneg (fun i hi => (hw01 i hi).1)) (le_of_lt hnpos),
          by simp, fun v hv => (hw01 v (Finset.mem_sdiff.mp hv).1).1, Finset.disjoint_empty_left H⟩
      · have hd1 : 1 ≤ d := by omega
        obtain ⟨S, hSmem, _, hSuv, hSavg⟩ := exists_min_dSubset_avg hd1 (by omega : d ≤ n) w
        have hSk := mem_kSubsets.mp hSmem
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        set φ : ℝ := (∑ u ∈ S, w u) / (d : ℝ)
        have hφ_nn : 0 ≤ φ := div_nonneg (Finset.sum_nonneg (fun u hu => (hw01 u (hSk.1 hu)).1)) (le_of_lt hdpos)
        have hφ_sum : ∑ u ∈ S, w u = (d : ℝ) * φ := by dsimp [φ]; field_simp
        have hφ_le_avg : φ ≤ (∑ i ∈ Finset.Icc 1 n, w i) / (n : ℝ) := by
          rw [div_le_div_iff₀ hdpos hnpos]
          linarith
        have hφ_le_v : ∀ v ∈ Finset.Icc 1 n \ S, φ ≤ w v := by
          intro v hv
          dsimp [φ]; rw [div_le_iff₀ hdpos]
          calc ∑ u ∈ S, w u ≤ ∑ _u ∈ S, w v := Finset.sum_le_sum (fun u hu => hSuv u hu v hv)
            _ = w v * (d : ℝ) := by rw [Finset.sum_const, hSk.2, nsmul_eq_mul, mul_comm]
        have hdisjSH : Disjoint S H := by
          rw [Finset.disjoint_left]
          intro u huS huH
          have hwu : 1 / (k : ℝ) ≤ w u := (Finset.mem_filter.mp huH).2
          have hsum_ge : ((n - d : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ ∑ i ∈ Finset.Icc 1 n, w i := by
            have hcardC : (Finset.Icc 1 n \ S).card = n - d := by
              rw [Finset.card_sdiff_of_subset hSk.1, hSk.2]; simp
            calc ((n - d : ℕ) : ℝ) * (1 / (k : ℝ))
                = ∑ _v ∈ Finset.Icc 1 n \ S, (1 / (k : ℝ)) := by rw [Finset.sum_const, hcardC, nsmul_eq_mul]
              _ ≤ ∑ v ∈ Finset.Icc 1 n \ S, w v := Finset.sum_le_sum (fun v hv => le_trans hwu (hSuv u huS v hv))
              _ ≤ ∑ i ∈ Finset.Icc 1 n, w i :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hi _ => (hw01 i hi).1)
          have hnd_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
          rw [hnd_cast] at hsum_ge
          have h1 : (2 + (d : ℝ)) / (1 / (k : ℝ) - y) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
          have h2 := (div_lt_iff₀ hgap).mp h1
          have hdk_le : (d : ℝ) * (1 / (k : ℝ)) ≤ (d : ℝ) := by
            have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (le_of_lt hkpos)
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          nlinarith
        exact ⟨S, hSmem, φ, hφ_nn, hφ_le_avg, hφ_sum, hφ_le_v, hdisjSH⟩
    obtain ⟨S, hSmem, φ, hφ_nn, hφ_le_avg, hφ_sum, hφ_le_v, hdisjSH⟩ := hS_exists
    have hSk := mem_kSubsets.mp hSmem
    have hφ_gap : (1 / (k : ℝ) - y) / 2 ≤ 1 / (k : ℝ) - φ := by
      have h1 : (2 + (d : ℝ)) / (1 / (k : ℝ) - y) < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
      have h2 : 1 / (n : ℝ) < (1 / (k : ℝ) - y) / 2 := by
        rw [div_lt_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 2)]
        have := (div_lt_iff₀ hgap).mp h1
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith
      have h3 : φ < y + 1 / (n : ℝ) := by
        have h4 : (∑ i ∈ Finset.Icc 1 n, w i) / (n : ℝ) < (y * (n : ℝ) + 1) / (n : ℝ) :=
          div_lt_div_of_pos_right hwsum hnpos
        have h5 : (y * (n : ℝ) + 1) / (n : ℝ) = y + 1 / (n : ℝ) := by field_simp
        linarith
      linarith
    -- Pick R ⊆ H of size r := min s ⌊ε * s⌋
    set r : ℕ := min s (Nat.floor (ε * (s : ℝ)))
    have hr_le_s : r ≤ H.card := min_le_left s _
    obtain ⟨R, hRH, hRcard⟩ := Finset.exists_subset_card_eq hr_le_s
    have hdisjSR : Disjoint S R := hdisjSH.mono_right hRH
    have hRsub : R ⊆ Finset.Icc 1 n := Finset.Subset.trans hRH (Finset.filter_subset _ _)
    -- Define w'
    let w' : ℕ → ℝ := fun i => if i ∈ R ∨ i ∈ S then φ else w i
    have hw'_ge_φ : ∀ i ∈ Finset.Icc 1 n, φ ≤ w' i := by
      intro i hi
      dsimp only [w']
      by_cases h : i ∈ R ∨ i ∈ S
      · rw [if_pos h]
      · rw [if_neg h]
        have hiS : i ∉ S := fun hs => h (Or.inr hs)
        exact hφ_le_v i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
    have hw'_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w' i := fun i hi => le_trans hφ_nn (hw'_ge_φ i hi)
    -- Total weight of w' is < (y - δ) * n + 1
    have hw'_sum_lt : ∑ i ∈ Finset.Icc 1 n, w' i < (y - δ) * (n : ℝ) + 1 := by
      have hdiff_eq : (∑ i ∈ Finset.Icc 1 n, w i) - (∑ i ∈ Finset.Icc 1 n, w' i) =
          ∑ i ∈ R, (w i - φ) := by
        rw [← Finset.sum_sub_distrib]
        have hpart : Finset.Icc 1 n = (R ∪ S) ∪ (Finset.Icc 1 n \ (R ∪ S)) :=
          (Finset.union_sdiff_of_subset (Finset.union_subset hRsub hSk.1)).symm
        conv_lhs => rw [hpart]
        rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hdisjSR.symm]
        have hrest : ∑ i ∈ Finset.Icc 1 n \ (R ∪ S), (w i - w' i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hnot : ¬ (i ∈ R ∨ i ∈ S) := by
            have := (Finset.mem_sdiff.mp hi).2
            rintro (h1 | h2)
            · exact this (Finset.mem_union_left _ h1)
            · exact this (Finset.mem_union_right _ h2)
          simp [w', hnot]
        have hSpart : ∑ i ∈ S, (w i - w' i) = 0 := by
          have h1 : ∀ i ∈ S, w' i = φ := fun i hi => if_pos (Or.inr hi)
          rw [Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_const, hSk.2, nsmul_eq_mul, hφ_sum, sub_self]
        have hRpart : ∑ i ∈ R, (w i - w' i) = ∑ i ∈ R, (w i - φ) :=
          Finset.sum_congr rfl (fun i hi => by simp [w', hi])
        rw [hrest, hSpart, hRpart, add_zero, add_zero]
      have hdrop_ge : (r : ℝ) * (1 / (k : ℝ) - φ) ≤ ∑ i ∈ R, (w i - φ) := by
        calc (r : ℝ) * (1 / (k : ℝ) - φ) = ∑ _i ∈ R, (1 / (k : ℝ) - φ) := by
              rw [Finset.sum_const, hRcard, nsmul_eq_mul]
          _ ≤ ∑ i ∈ R, (w i - φ) := Finset.sum_le_sum (fun i hi => by
              have hiH := hRH hi
              linarith [(Finset.mem_filter.mp hiH).2])
      have hr_ge : ε * (s : ℝ) - 1 ≤ (r : ℝ) := by
        have hfl_le : Nat.floor (ε * (s : ℝ)) ≤ s := by
          have h1 : ε * (s : ℝ) ≤ (s : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
          exact Nat.floor_le_of_le (by exact_mod_cast h1)
        have hreq : r = Nat.floor (ε * (s : ℝ)) := min_eq_right hfl_le
        rw [hreq]
        linarith [Nat.lt_floor_add_one (ε * (s : ℝ))]
      have h2δ : 2 * δ * (n : ℝ) - 1 ≤ (r : ℝ) * (1 / (k : ℝ) - φ) := by
        have h1 : 0 < 1 / (k : ℝ) - φ := by linarith
        have h2 : 1 / (k : ℝ) - φ ≤ 1 := by
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (le_of_lt hkpos)
          linarith
        have h3 : (ε * (s : ℝ) - 1) * (1 / (k : ℝ) - φ) ≤ (r : ℝ) * (1 / (k : ℝ) - φ) :=
          mul_le_mul_of_nonneg_right hr_ge (le_of_lt h1)
        have h4 : ε * ((y / 2) * (n : ℝ)) * ((1 / (k : ℝ) - y) / 2) ≤ ε * (s : ℝ) * (1 / (k : ℝ) - φ) := by
          have h5 : ε * ((y / 2) * (n : ℝ)) ≤ ε * (s : ℝ) := mul_le_mul_of_nonneg_left hs_ge (le_of_lt hε0)
          exact mul_le_mul h5 hφ_gap (by linarith) (mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg s))
        have h6 : ε * ((y / 2) * (n : ℝ)) * ((1 / (k : ℝ) - y) / 2) = 2 * δ * (n : ℝ) := by
          dsimp [δ]; ring
        have hexp : (ε * (s : ℝ) - 1) * (1 / (k : ℝ) - φ) =
            ε * (s : ℝ) * (1 / (k : ℝ) - φ) - (1 / (k : ℝ) - φ) := by ring
        linarith
      have hδn_gt1 : 1 < δ * (n : ℝ) := by
        have h1 : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN2 (by exact_mod_cast hn2)
        have := (div_lt_iff₀ hδpos).mp h1
        linarith
      linarith
    -- Define F' := {A ∈ kSubsets n k : 1 ≤ ∑ i ∈ A, w' i}
    set F' := @Finset.filter _ (fun A => 1 ≤ ∑ i ∈ A, w' i) (Classical.decPred _) (kSubsets n k)
    have hF'sub : F' ⊆ kSubsets n k := Finset.filter_subset _ _
    have hF'nu : fracMatchNum n F' < (y - δ) * (n : ℝ) + 1 := by
      have hle := fracMatchNum_le_of_cover (fun A hA => (mem_kSubsets.mp (hF'sub hA)).1)
        hw'_nn (fun A hA => (Finset.mem_filter.mp hA).2)
      linarith
    -- Show minDeg n d F' ≥ deg_{F'}(S) using involution swapping S \ T ↔ T \ S
    have hF'_min : (F'.filter (fun A => S ⊆ A)).card ≤ minDeg n d F' := by
      unfold minDeg
      have hne : (kSubsets n d).Nonempty := ⟨S, hSmem⟩
      rw [dif_pos hne, Finset.le_inf'_iff]
      intro T hTmem
      have hTk := mem_kSubsets.mp hTmem
      set S0 := S \ T
      set T0 := T \ S
      have hcard_ST : Fintype.card ↥S0 = Fintype.card ↥T0 := by
        simp only [Fintype.card_coe]
        have h1 : S0.card + (S ∩ T).card = d := by
          rw [Finset.card_sdiff_add_card_inter, hSk.2]
        have h2 : T0.card + (T ∩ S).card = d := by
          rw [Finset.card_sdiff_add_card_inter, hTk.2]
        rw [Finset.inter_comm] at h2
        omega
      let e : ↥S0 ≃ ↥T0 := Fintype.equivOfCardEq hcard_ST
      let πf : ℕ → ℕ := fun x =>
        if h1 : x ∈ S0 then (e ⟨x, h1⟩).1
        else if h2 : x ∈ T0 then (e.symm ⟨x, h2⟩).1
        else x
      have hdisj0 : Disjoint S0 T0 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      have hπ_inv : Function.Involutive πf := by
        intro x
        dsimp only [πf]
        by_cases h1 : x ∈ S0
        · rw [dif_pos h1]
          have h2 : (e ⟨x, h1⟩).1 ∈ T0 := (e ⟨x, h1⟩).2
          have hnot1 : (e ⟨x, h1⟩).1 ∉ S0 := Finset.disjoint_right.mp hdisj0 h2
          rw [dif_neg hnot1, dif_pos h2]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h1⟩)
        · rw [dif_neg h1]
          by_cases h2 : x ∈ T0
          · rw [dif_pos h2]
            have h1' : (e.symm ⟨x, h2⟩).1 ∈ S0 := (e.symm ⟨x, h2⟩).2
            rw [dif_pos h1']
            exact congrArg Subtype.val (e.apply_symm_apply ⟨x, h2⟩)
          · rw [dif_neg h2, dif_neg h1, dif_neg h2]
      have hπ_inj : Function.Injective πf := hπ_inv.injective
      have hmaps : (F'.filter (fun A => S ⊆ A)).image (fun A => A.image πf) ⊆
          F'.filter (fun A => T ⊆ A) := by
        intro A' hA'
        rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
        rcases Finset.mem_filter.mp hA with ⟨hAF', hSA⟩
        rcases Finset.mem_filter.mp hAF' with ⟨hAk_mem, hAw'⟩
        have hAk := mem_kSubsets.mp hAk_mem
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨mem_kSubsets.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hxA, rfl⟩
          dsimp only [πf]
          by_cases h1 : x ∈ S0
          · rw [dif_pos h1]; exact hTk.1 (Finset.mem_sdiff.mp (e ⟨x, h1⟩).2).1
          · rw [dif_neg h1]
            by_cases h2 : x ∈ T0
            · rw [dif_pos h2]; exact hSk.1 (Finset.mem_sdiff.mp (e.symm ⟨x, h2⟩).2).1
            · rw [dif_neg h2]; exact hAk.1 hxA
        · rw [Finset.card_image_of_injective _ hπ_inj, hAk.2]
        · -- Show ∑_{x ∈ A} w' x ≤ ∑_{x ∈ A} w' (πf x)
          rw [Finset.sum_image (fun _ _ _ _ h => hπ_inj h)]
          have hpt : ∀ x ∈ A, w' x ≤ w' (πf x) ∨ (x ∈ T0 ∧ πf x ∈ S0 ∧ πf x ∈ A) := by
            intro x hxA
            by_cases h1 : x ∈ S0
            · left
              have hxS : x ∈ S := (Finset.mem_sdiff.mp h1).1
              have hwx : w' x = φ := if_pos (Or.inr hxS)
              have hπIcc : πf x ∈ Finset.Icc 1 n := by
                dsimp only [πf]; rw [dif_pos h1]; exact hTk.1 (Finset.mem_sdiff.mp (e ⟨x, h1⟩).2).1
              rw [hwx]; exact hw'_ge_φ _ hπIcc
            · by_cases h2 : x ∈ T0
              · right
                have hπS0 : πf x ∈ S0 := by dsimp only [πf]; rw [dif_neg h1, dif_pos h2]; exact (e.symm ⟨x, h2⟩).2
                exact ⟨h2, hπS0, hSA (Finset.mem_sdiff.mp hπS0).1⟩
              · left
                have hfix : πf x = x := by dsimp only [πf]; rw [dif_neg h1, dif_neg h2]
                rw [hfix]
          -- Split A into pairs {x, πf x} inside A (where sum is unchanged) and unmatched x ∈ S0 \ πf(A ∩ T0)
          have hsum_le : ∑ x ∈ A, w' x ≤ ∑ x ∈ A, w' (πf x) := by
            let P := A.filter (fun x => πf x ∈ A)
            let Q' := A.filter (fun x => πf x ∉ A)
            have hA_eq : A = P ∪ Q' := by
              ext x
              simp only [P, Q', Finset.mem_union, Finset.mem_filter]
              by_cases hπ : πf x ∈ A
              · simp [hπ]
              · simp [hπ]
            have hPQ_disj : Disjoint P Q' := by
              rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            rw [hA_eq, Finset.sum_union hPQ_disj, Finset.sum_union hPQ_disj]
            have hP_eq : ∑ x ∈ P, w' x = ∑ x ∈ P, w' (πf x) := by
              refine Finset.sum_bij (fun x _ => πf x) ?_ ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxA, hπxA⟩
                exact Finset.mem_filter.mpr ⟨hπxA, by rw [hπ_inv x]; exact hxA⟩
              · intro x1 _ x2 _ h; exact hπ_inj h
              · intro y hy
                rcases Finset.mem_filter.mp hy with ⟨hyA, hπyA⟩
                exact ⟨πf y, Finset.mem_filter.mpr ⟨hπyA, by rw [hπ_inv y]; exact hyA⟩, hπ_inv y⟩
              · intro x _; rw [hπ_inv x]
            have hQ_le : ∑ x ∈ Q', w' x ≤ ∑ x ∈ Q', w' (πf x) := by
              apply Finset.sum_le_sum
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxA, hπnot⟩
              rcases hpt x hxA with hle | ⟨_, _, hπin⟩
              · exact hle
              · exact (hπnot hπin).elim
            exact add_le_add (le_of_eq hP_eq) hQ_le
          exact le_trans hAw' hsum_le
        · intro z hzT
          by_cases hzS : z ∈ S
          · have hfix : πf z = z := by
              have h1 : z ∉ S0 := fun h => (Finset.mem_sdiff.mp h).2 hzT
              have h2 : z ∉ T0 := fun h => (Finset.mem_sdiff.mp h).2 hzS
              dsimp only [πf]; rw [dif_neg h1, dif_neg h2]
            exact Finset.mem_image.mpr ⟨z, hSA hzS, hfix⟩
          · have hzT0 : z ∈ T0 := Finset.mem_sdiff.mpr ⟨hzT, hzS⟩
            have hπzS0 : πf z ∈ S0 := by
              have h1 : z ∉ S0 := Finset.disjoint_right.mp hdisj0 hzT0
              dsimp only [πf]; rw [dif_neg h1, dif_pos hzT0]; exact (e.symm ⟨z, hzT0⟩).2
            exact Finset.mem_image.mpr ⟨πf z, hSA (Finset.mem_sdiff.mp hπzS0).1, hπ_inv z⟩
      have hinj_img : Function.Injective (fun A : Finset ℕ => A.image πf) := by
        intro A1 A2 hEq
        ext x
        have h1 := Finset.ext_iff.mp hEq (πf x)
        simp only [Finset.mem_image, hπ_inj.eq_iff, exists_eq_right] at h1
        exact h1
      calc (F'.filter (fun A => S ⊆ A)).card
          = ((F'.filter (fun A => S ⊆ A)).image (fun A => A.image πf)).card :=
            (Finset.card_image_of_injective _ hinj_img).symm
        _ ≤ (F'.filter (fun A => T ⊆ A)).card := Finset.card_le_card hmaps
    -- Lower bound deg_{F'}(S) ≥ deg_F(S) - r * C(n - d - 1, k - d - 1)
    have hloss : (F.filter (fun A => S ⊆ A)).card ≤
        (F'.filter (fun A => S ⊆ A)).card + r * Nat.choose (n - d - 1) (k - d - 1) := by
      set Bad := (F.filter (fun A => S ⊆ A)) \ (F'.filter (fun A => S ⊆ A))
      have hbad_sub : Bad ⊆ R.biUnion (fun v => (kSubsets n k).filter (fun A => insert v S ⊆ A)) := by
        intro A hA
        rcases Finset.mem_sdiff.mp hA with ⟨hA_in, hA_not⟩
        rcases Finset.mem_filter.mp hA_in with ⟨hAF, hSA⟩
        have hnotF' : A ∉ F' := fun h => hA_not (Finset.mem_filter.mpr ⟨h, hSA⟩)
        have hnot_disj : ¬ Disjoint A R := by
          intro hAR
          apply hnotF'
          refine Finset.mem_filter.mpr ⟨hFsub hAF, ?_⟩
          have hsum_eq : ∑ i ∈ A, w' i = ∑ i ∈ A, w i := by
            have hAsplit : A = S ∪ (A \ S) := (Finset.union_sdiff_of_subset hSA).symm
            conv_lhs => rw [hAsplit]
            conv_rhs => rw [hAsplit]
            rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union Finset.disjoint_sdiff]
            have h1 : ∑ i ∈ S, w' i = ∑ i ∈ S, w i := by
              have hp : ∀ i ∈ S, w' i = φ := fun i hi => if_pos (Or.inr hi)
              rw [Finset.sum_congr rfl hp, Finset.sum_const, hSk.2, nsmul_eq_mul, hφ_sum]
            have h2 : ∑ i ∈ A \ S, w' i = ∑ i ∈ A \ S, w i := by
              apply Finset.sum_congr rfl
              intro i hi
              rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiS⟩
              have hiR : i ∉ R := Finset.disjoint_left.mp hAR hiA
              exact if_neg (fun h => h.elim hiR hiS)
            rw [h1, h2]
          rw [hsum_eq]; exact hwcov A hAF
        rw [Finset.disjoint_left] at hnot_disj
        push Not at hnot_disj
        rcases hnot_disj with ⟨v, hvA, hvR⟩
        exact Finset.mem_biUnion.mpr ⟨v, hvR, Finset.mem_filter.mpr
          ⟨hFsub hAF, Finset.insert_subset_iff.mpr ⟨hvA, hSA⟩⟩⟩
      have hbad_card : Bad.card ≤ r * Nat.choose (n - d - 1) (k - d - 1) := by
        calc Bad.card
            ≤ (R.biUnion (fun v => (kSubsets n k).filter (fun A => insert v S ⊆ A))).card :=
              Finset.card_le_card hbad_sub
          _ ≤ ∑ v ∈ R, ((kSubsets n k).filter (fun A => insert v S ⊆ A)).card :=
              Finset.card_biUnion_le
          _ = ∑ _v ∈ R, Nat.choose (n - d - 1) (k - d - 1) := by
              apply Finset.sum_congr rfl
              intro v hvR
              have hvS : v ∉ S := Finset.disjoint_right.mp hdisjSR hvR
              have hvIcc : v ∈ Finset.Icc 1 n := hRsub hvR
              set Sv := insert v S
              have hSv_sub : Sv ⊆ Finset.Icc 1 n := Finset.insert_subset_iff.mpr ⟨hvIcc, hSk.1⟩
              have hSv_card : Sv.card = d + 1 := by rw [Finset.card_insert_of_notMem hvS, hSk.2]
              have hbij : ((kSubsets n k).filter (fun A => Sv ⊆ A)).image (fun A => A \ Sv) =
                  (Finset.Icc 1 n \ Sv).powersetCard (k - d - 1) := by
                ext B
                simp only [Finset.mem_image, Finset.mem_filter, mem_kSubsets, Finset.mem_powersetCard]
                constructor
                · rintro ⟨A, ⟨⟨hAsub, hAc⟩, hSvA⟩, rfl⟩
                  refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hAsub (Finset.mem_sdiff.mp hx).1,
                    (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
                  rw [Finset.card_sdiff_of_subset hSvA, hAc, hSv_card]; omega
                · rintro ⟨hBsub, hBc⟩
                  have hdB : Disjoint B Sv := by
                    rw [Finset.disjoint_left]; intro x hxB; exact (Finset.mem_sdiff.mp (hBsub hxB)).2
                  refine ⟨B ∪ Sv, ⟨⟨Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hBsub hx)).1) hSv_sub,
                    ?_⟩, Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdB⟩
                  rw [Finset.card_union_of_disjoint hdB, hBc, hSv_card]; omega
              have hinj : Set.InjOn (fun A => A \ Sv) ((kSubsets n k).filter (fun A => Sv ⊆ A)) := by
                intro A1 hA1 A2 hA2 hEq
                dsimp only at hEq
                have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA1)).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA2)).2
                rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
              rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_powersetCard,
                Finset.card_sdiff_of_subset hSv_sub, hSv_card, Nat.card_Icc]
              have : n + 1 - 1 - (d + 1) = n - d - 1 := by omega
              rw [this]
          _ = r * Nat.choose (n - d - 1) (k - d - 1) := by rw [Finset.sum_const, hRcard, smul_eq_mul]
      have hsub_le : (F.filter (fun A => S ⊆ A)).card ≤
          (F'.filter (fun A => S ⊆ A)).card + Bad.card := by
        have h1 : F.filter (fun A => S ⊆ A) ⊆ (F'.filter (fun A => S ⊆ A)) ∪ Bad := by
          intro A hA
          by_cases h' : A ∈ F'.filter (fun A => S ⊆ A)
          · exact Finset.mem_union_left _ h'
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA, h'⟩)
        exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      omega
    -- Bound r * C(n - d - 1, k - d - 1) ≤ k * ε * C(n - d, k - d)
    have hr_bound : (r : ℝ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) ≤
        (k : ℝ) * ε * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by
      have hs_le_nd : s ≤ n - d := by
        have hsub : H ⊆ Finset.Icc 1 n \ S := fun i hi =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1, Finset.disjoint_right.mp hdisjSH hi⟩
        calc s = H.card := rfl
          _ ≤ (Finset.Icc 1 n \ S).card := Finset.card_le_card hsub
          _ = n - d := by rw [Finset.card_sdiff_of_subset hSk.1, hSk.2]; simp
      have hr_le_eps : (r : ℝ) ≤ ε * ((n - d : ℕ) : ℝ) := by
        have h1 : (r : ℝ) ≤ (Nat.floor (ε * (s : ℝ)) : ℝ) := by exact_mod_cast min_le_right s _
        have h2 : (Nat.floor (ε * (s : ℝ)) : ℝ) ≤ ε * (s : ℝ) :=
          Nat.floor_le (mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg s))
        have h3 : (s : ℝ) ≤ ((n - d : ℕ) : ℝ) := by exact_mod_cast hs_le_nd
        nlinarith
      have hchoose_id : (n - d) * Nat.choose (n - d - 1) (k - d - 1) =
          (k - d) * Nat.choose (n - d) (k - d) := by
        cases hnd : n - d with
        | zero => omega
        | succ a =>
          cases hkd : k - d with
          | zero => omega
          | succ b =>
            simp only [Nat.add_sub_cancel]
            have := Nat.add_one_mul_choose_eq a b
            linarith
      have hidR : ((n - d : ℕ) : ℝ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) =
          ((k - d : ℕ) : ℝ) * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by exact_mod_cast hchoose_id
      have hkd_le_k : ((k - d : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k d
      calc (r : ℝ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ)
          ≤ (ε * ((n - d : ℕ) : ℝ)) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hr_le_eps (Nat.cast_nonneg _)
        _ = ε * (((k - d : ℕ) : ℝ) * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ)) := by
            rw [mul_assoc, hidR]
        _ ≤ (k : ℝ) * ε * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by
            have hnn : 0 ≤ ε * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) :=
              mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg _)
            nlinarith
    have hF_le_F' : (minDeg n d F : ℝ) ≤
        (diracFracMaxR n k d ((y - δ) * (n : ℝ)) : ℝ) + (k : ℝ) * ε * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by
      have h1 : minDeg n d F ≤ (F.filter (fun A => S ⊆ A)).card := minDeg_le_deg hSmem
      have h2 : (F'.filter (fun A => S ⊆ A)).card ≤ diracFracMaxR n k d ((y - δ) * (n : ℝ)) :=
        le_trans hF'_min (minDeg_le_diracFracMaxR hF'sub hF'nu)
      have h3 : (minDeg n d F : ℝ) ≤ (diracFracMaxR n k d ((y - δ) * (n : ℝ)) : ℝ) +
          (r : ℝ) * ((Nat.choose (n - d - 1) (k - d - 1) : ℕ) : ℝ) := by
        have hnat : minDeg n d F ≤ diracFracMaxR n k d ((y - δ) * (n : ℝ)) +
            r * Nat.choose (n - d - 1) (k - d - 1) := by omega
        exact_mod_cast hnat
      linarith
    rw [div_le_iff₀ hch_pos]
    have hrhs_eq : ((diracFracMaxR n k d ((y - δ) * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) +
        (k : ℝ) * ε) * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) =
        (diracFracMaxR n k d ((y - δ) * (n : ℝ)) : ℝ) + (k : ℝ) * ε * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) := by
      field_simp
    linarith

theorem prove_claim_23 : claim_23 := by
  intro k d hk hdk
  refine ⟨fun x _ y _ hxy => cStar_mono k d hxy, ?_⟩
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases hx with ⟨hx0, hxk⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hxz : x = 0
  · subst hxz
    refine ⟨ε / ((k : ℝ) + 1), div_pos hε (by linarith), ?_⟩
    intro y hy hdist
    rcases hy with ⟨hy0, hyk⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hdist
    rw [Real.dist_eq, cStar_zero_eq k d hk, sub_zero]
    have hbd := cStar_le_mul k d hk hdk hy0 hyk
    rw [abs_of_nonneg hbd.1]
    have hkd : ((k - d : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k d
    have h1 : (k : ℝ) * y < ε := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + 1)).mp hdist
      nlinarith
    nlinarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
    have hgap : 0 < 1 / (k : ℝ) - x := by linarith
    set ε₁ : ℝ := min (ε / (2 * (k : ℝ))) (1 / 4)
    have hε₁_pos : 0 < ε₁ := lt_min (div_pos hε (by linarith)) (by norm_num)
    have hε₁_half : ε₁ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hkε₁ : (k : ℝ) * ε₁ ≤ ε / 2 := by
      have h1 : ε₁ ≤ ε / (2 * (k : ℝ)) := min_le_left _ _
      have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (k : ℝ))).mp h1
      linarith
    set δL : ℝ := ε₁ * x * (1 / (k : ℝ) - x) / 8
    have hδL_pos : 0 < δL := by dsimp [δL]; positivity
    set δR : ℝ := min ((1 / (k : ℝ) - x) / 2) (ε₁ * x * (1 / (k : ℝ) - x) / 16)
    have hδR_pos : 0 < δR := lt_min (by linarith) (by positivity)
    set y₁ : ℝ := x + δR
    have hy₁_pos : 0 < y₁ := by linarith
    have hy₁_lt : y₁ < 1 / (k : ℝ) := by
      have h1 : δR ≤ (1 / (k : ℝ) - x) / 2 := min_le_left _ _
      linarith
    have hdropL := cStar_drop_lemma k d hk hdk hxpos hxk hε₁_pos hε₁_half
    have hdropR := cStar_drop_lemma k d hk hdk hy₁_pos hy₁_lt hε₁_pos hε₁_half
    have hy₁_drop_le : y₁ - ε₁ * y₁ * (1 / (k : ℝ) - y₁) / 8 ≤ x := by
      have h1 : (1 / (k : ℝ) - x) / 2 ≤ 1 / (k : ℝ) - y₁ := by
        have := min_le_left ((1 / (k : ℝ) - x) / 2) (ε₁ * x * (1 / (k : ℝ) - x) / 16)
        dsimp [y₁, δR]; linarith
      have h2 : ε₁ * x * ((1 / (k : ℝ) - x) / 2) / 8 ≤ ε₁ * y₁ * (1 / (k : ℝ) - y₁) / 8 := by
        have ha : ε₁ * x ≤ ε₁ * y₁ := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε₁_pos)
        have hb := mul_le_mul ha h1 (by linarith) (mul_nonneg (le_of_lt hε₁_pos) (le_of_lt hy₁_pos))
        linarith
      have h3 : δR ≤ ε₁ * x * (1 / (k : ℝ) - x) / 16 := min_le_right _ _
      dsimp [y₁]; linarith
    have hcR : cStar k d y₁ ≤ cStar k d x + (k : ℝ) * ε₁ := by
      have hmono := cStar_mono k d hy₁_drop_le
      linarith
    refine ⟨min δL δR, lt_min hδL_pos hδR_pos, ?_⟩
    intro y hy hdist
    rw [Real.dist_eq] at hdist ⊢
    rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
    have hδ1 : min δL δR ≤ δL := min_le_left _ _
    have hδ2 : min δL δR ≤ δR := min_le_right _ _
    by_cases hyx : y ≤ x
    · have h1 : cStar k d (x - δL) ≤ cStar k d y := cStar_mono k d (by linarith)
      have h2 : cStar k d y ≤ cStar k d x := cStar_mono k d hyx
      rw [abs_lt]; constructor <;> linarith
    · push Not at hyx
      have h1 : cStar k d x ≤ cStar k d y := cStar_mono k d (le_of_lt hyx)
      have h2 : cStar k d y ≤ cStar k d y₁ := cStar_mono k d (by dsimp [y₁]; linarith)
      rw [abs_lt]; constructor <;> linarith






-- ==================== CHUNK D: APPENDIX & SECTION 5.1 CLAIMS ====================

/-- Appendix, Eq. (24): product inequality for a, b > 0 and k₁ < a, k₂ < b. -/
def claim_29 : Prop :=
  ∀ (a b : ℝ) (k₁ k₂ : ℕ), 0 < a → 0 < b → (k₁ : ℝ) < a → (k₂ : ℝ) < b →
    (∏ i ∈ Finset.Icc 1 k₁, (a - (i : ℝ))) * (∏ i ∈ Finset.Icc 1 k₂, (b - (i : ℝ))) /
      (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ))) =
      (a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)) *
        ((∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) *
         (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) /
         (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)))) ∧
    (a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)) *
      ((∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) *
       (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) /
       (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)))) ≤
      a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)

/-- Auxiliary density bound φ(k, i, c') from Appendix Eq. (25). -/
noncomputable def phiApp (k i : ℕ) (c' : ℝ) : ℝ :=
  ((Nat.choose k (i + 1) : ℕ) : ℝ) *
    ((i : ℝ) ^ (i + 1) * (c' * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1) /
      (c' * ((k : ℝ) - 1)) ^ k)

/-- Appendix, Section 9.1: φ(k, i, c') strictly decreases as c' increases for c' > k/(k-1). -/
def claim_30 : Prop :=
  ∀ k i : ℕ, 2 ≤ k → 1 ≤ i → i ≤ k - 1 →
    StrictAntiOn (fun c' => phiApp k i c') (Set.Ioi ((k : ℝ) / ((k : ℝ) - 1)))

/-- Largest q'/s satisfying Eq. (26): (c - 1) / (c * (1 - exp(-(k-1)/(c(k-1)-1)))). -/
noncomputable def q1Ratio (c : ℝ) (k : ℕ) : ℝ :=
  (c - 1) / (c * (1 - Real.exp (-(((k : ℝ) - 1) / (c * ((k : ℝ) - 1) - 1)))))

/-- Largest q'/s satisfying Eq. (27): (∑ ρ_i φ(k,i,c)) / (∑ ((i+1)/i) ρ_i φ(k,i,c)). -/
noncomputable def q2Ratio (c : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 (k - 1), ρ i * phiApp k i c) /
  (∑ i ∈ Finset.Icc 1 (k - 1), (((i : ℝ) + 1) / (i : ℝ)) * ρ i * phiApp k i c)

/-- σ-consistency of Eqs. (26) and (27): q1Ratio c k - q2Ratio c k ρ ≥ σ. -/
def isConsistent (c : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (σ : ℝ) : Prop :=
  σ ≤ q1Ratio c k - q2Ratio c k ρ

/-- σ-robustness of Eq. (28) with δ = 10⁻⁶. -/
def isRobust (c : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (σ : ℝ) : Prop :=
  (∑ i ∈ Finset.Icc 1 (k - 1), ρ i * phiApp k i c) + σ ≤
    (c - 1) * (k : ℝ) / (c ^ 2 * ((k : ℝ) - 1)) - (1 : ℝ) / 10 ^ 6

/-- Appendix, Section 9.2, Item A: for c = 1.666 and 4 ≤ k ≤ 10 with ρ₁=ρ₂=0, ρ₃=0.6, ρ_j=1 (4 ≤ j ≤ k-1), Eqs. (26)-(27) are 0.007-consistent and Eq. (28) is 0.08-robust. -/
def claim_31 : Prop :=
  let c : ℝ := 1666 / 1000
  let ρ : ℕ → ℝ := fun j => if j ≤ 2 then 0 else if j = 3 then 6 / 10 else 1
  ∀ k : ℕ, 4 ≤ k → k ≤ 10 →
    isConsistent c k ρ (7 / 1000) ∧ isRobust c k ρ (8 / 100)

/-- Appendix, Section 9.2, Item B (as printed): for c = 1.666 and 10 < k ≤ 20000 with ρ₁=ρ₂=0, ρ₃=1/8, ρ_j=1 (4 ≤ j ≤ k-1), Eqs. (26)-(27) are 0.028-consistent and Eq. (28) with RHS (c-1)/c² - δ is 0.004-robust. Fails at k = 11. -/
def claim_32 : Prop :=
  let c : ℝ := 1666 / 1000
  let ρ : ℕ → ℝ := fun j => if j ≤ 2 then 0 else if j = 3 then 1 / 8 else 1
  ∀ k : ℕ, 10 < k → k ≤ 20000 →
    isConsistent c k ρ (28 / 1000) ∧
    (∑ i ∈ Finset.Icc 1 (k - 1), ρ i * phiApp k i c) + (4 / 1000 : ℝ) ≤
      (c - 1) / c ^ 2 - (1 : ℝ) / 10 ^ 6

/-- Section 1 (line 102): if n = k(s+1), then the RHS s * C(n-1, k-1) of Eq. (4) equals |A_k|. -/
def claim_28 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → n = k * (s + 1) →
    s * Nat.choose (n - 1) (k - 1) = (extremalFam n k s k).card

/-- Appendix, Section 9.2: upper bounds on φ(k, i, c) for c > 1 and 2 ≤ i ≤ k - 1. -/
def claim_33 : Prop :=
  ∀ (k i : ℕ) (c : ℝ), 3 ≤ k → 2 ≤ i → i ≤ k - 1 → 1 < c → (i + 1 : ℝ) ≤ c * ((k : ℝ) - 1) →
    phiApp k i c ≤
      ((i : ℝ) ^ (i + 1) * Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1)))) /
        (((Nat.factorial (i + 1) : ℕ) : ℝ) * c ^ (i + 1)) ∧
    ((i : ℝ) ^ (i + 1) * Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1)))) /
        (((Nat.factorial (i + 1) : ℕ) : ℝ) * c ^ (i + 1)) ≤
      (Real.exp (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c)) / c) ^ (i + 1)

-- -------------------- PROOF OF CLAIM 33 (Appendix Eq. 24) --------------------

private lemma prod_Icc_one_eq_list_range (k : ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.Icc 1 k, f i) = ((List.range k).map (fun i => f (i + 1))).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), List.range_succ, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, ih]

private lemma list_exists_max_split : ∀ (L : List ℝ), L ≠ [] →
    ∃ (m : ℝ) (L' : List ℝ), List.Perm L (m :: L') ∧ ∀ y ∈ L, y ≤ m := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    cases t with
    | nil =>
      refine ⟨a, [], List.Perm.refl _, ?_⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      rw [hy]
    | cons b t' =>
      rcases ih (by simp) with ⟨m, L', hperm, hmax⟩
      by_cases ham : a ≤ m
      · refine ⟨m, a :: L', ?_, ?_⟩
        · exact (List.Perm.cons a hperm).trans (List.Perm.swap m a L')
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact ham
          · exact hmax y hyt
      · push Not at ham
        refine ⟨a, b :: t', List.Perm.refl _, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_of_lt (lt_of_le_of_lt (hmax y hyt) ham)

private lemma list_prod_sub_le_Icc (M : ℝ) :
    ∀ (n : ℕ) (L : List ℝ), L.length = n →
      (∀ y ∈ L, 0 ≤ y ∧ y < M) →
      (∀ x : ℝ, 0 ≤ x → (L.countP (fun y => decide (y ≤ x)) : ℝ) ≤ x) →
      (L.map (fun y => M - y)).prod ≤ ∏ j ∈ Finset.Icc 1 n, (M - (j : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro L hlen _ _
    cases L with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hlt hcnt
    have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rcases list_exists_max_split L hne with ⟨m, L', hperm, hmax⟩
    have hm_mem : m ∈ L := hperm.symm.subset (by simp)
    have hm_nn : 0 ≤ m := (hlt m hm_mem).1
    have hm_lt : m < M := (hlt m hm_mem).2
    have hlen' : L'.length = n := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    have hcnt_all : L.countP (fun y => decide (y ≤ m)) = n + 1 := by
      rw [← hlen, List.countP_eq_length]
      intro y hy
      simp [hmax y hy]
    have hm_ge : ((n + 1 : ℕ) : ℝ) ≤ m := by
      have := hcnt m hm_nn
      rw [hcnt_all] at this
      exact this
    have hlt' : ∀ y ∈ L', 0 ≤ y ∧ y < M := fun y hy => hlt y (hperm.symm.subset (List.mem_cons_of_mem m hy))
    have hcnt' : ∀ x : ℝ, 0 ≤ x → (L'.countP (fun y => decide (y ≤ x)) : ℝ) ≤ x := by
      intro x hx
      have hle : L'.countP (fun y => decide (y ≤ x)) ≤ L.countP (fun y => decide (y ≤ x)) := by
        rw [hperm.countP_eq]
        simp only [List.countP_cons]
        split_ifs <;> omega
      exact le_trans (by exact_mod_cast hle) (hcnt x hx)
    have hih := ih L' hlen' hlt' hcnt'
    have hprod_eq : (L.map (fun y => M - y)).prod = (M - m) * (L'.map (fun y => M - y)).prod := by
      rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons]
    have hL'_nonneg : 0 ≤ (L'.map (fun y => M - y)).prod := by
      apply List.prod_nonneg
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      linarith [(hlt' y hy).2]
    have hMm_nonneg : 0 ≤ M - m := by linarith
    have hMm_le : M - m ≤ M - ((n + 1 : ℕ) : ℝ) := by linarith
    rw [hprod_eq, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    calc (M - m) * (L'.map (fun y => M - y)).prod
        ≤ (M - ((n + 1 : ℕ) : ℝ)) * (∏ j ∈ Finset.Icc 1 n, (M - (j : ℝ))) :=
          mul_le_mul hMm_le hih hL'_nonneg (by linarith)
      _ = (∏ j ∈ Finset.Icc 1 n, (M - (j : ℝ))) * (M - ((n + 1 : ℕ) : ℝ)) := mul_comm _ _

private lemma countP_linear_range_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (k : ℕ) :
    let j := ((List.range k).map (fun i => c * ((i + 1 : ℕ) : ℝ))).countP (fun y => decide (y ≤ x))
    c * (j : ℝ) ≤ x := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.map_append, List.countP_append, List.map_singleton, List.countP_singleton]
    by_cases hlast : c * ((k + 1 : ℕ) : ℝ) ≤ x
    · have hle : ((List.range k).map (fun i => c * ((i + 1 : ℕ) : ℝ))).countP
          (fun y => decide (y ≤ x)) ≤ k := by
        have := List.countP_le_length (p := fun y => decide (y ≤ x))
          (l := (List.range k).map (fun i => c * ((i + 1 : ℕ) : ℝ)))
        simpa using this
      simp only [decide_eq_true hlast, ↓reduceIte]
      have hcast : ((((List.range k).map (fun i => c * ((i + 1 : ℕ) : ℝ))).countP
          (fun y => decide (y ≤ x)) + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hle 1
      exact le_trans (mul_le_mul_of_nonneg_left hcast (le_of_lt hc)) hlast
    · simp only [decide_eq_false hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih

theorem prove_claim_29 : claim_29 := by
  intro a b k₁ k₂ ha hb hk₁ hk₂
  have hab : 0 < a + b := by linarith
  have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)) := by
    apply Finset.prod_pos
    intro i hi
    have hi_le : (i : ℝ) ≤ ((k₁ + k₂ : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    push_cast at hi_le
    linarith
  have hfac1 : (∏ i ∈ Finset.Icc 1 k₁, (a - (i : ℝ))) =
      (a / (a + b)) ^ k₁ * (∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) := by
    have h1 : ∀ i ∈ Finset.Icc 1 k₁,
        a - (i : ℝ) = (a / (a + b)) * (a + b - ((a + b) / a) * (i : ℝ)) := by
      intro i _; field_simp
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    simp
  have hfac2 : (∏ i ∈ Finset.Icc 1 k₂, (b - (i : ℝ))) =
      (b / (a + b)) ^ k₂ * (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) := by
    have h2 : ∀ i ∈ Finset.Icc 1 k₂,
        b - (i : ℝ) = (b / (a + b)) * (a + b - ((a + b) / b) * (i : ℝ)) := by
      intro i _; field_simp
    rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
    simp
  have heq : (∏ i ∈ Finset.Icc 1 k₁, (a - (i : ℝ))) * (∏ i ∈ Finset.Icc 1 k₂, (b - (i : ℝ))) /
      (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ))) =
      (a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)) *
        ((∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) *
         (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) /
         (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)))) := by
    rw [hfac1, hfac2, div_pow, div_pow, pow_add]
    field_simp
  refine ⟨heq, ?_⟩
  have hcoef_nn : 0 ≤ a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂) := by positivity
  suffices hfrac : (∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) *
      (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) ≤
      ∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)) by
    have hle1 : ((∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) *
        (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) /
        (∏ i ∈ Finset.Icc 1 (k₁ + k₂), (a + b - (i : ℝ)))) ≤ 1 :=
      (div_le_one hden_pos).mpr hfrac
    nlinarith
  let L₁ : List ℝ := (List.range k₁).map (fun i => ((a + b) / a) * ((i + 1 : ℕ) : ℝ))
  let L₂ : List ℝ := (List.range k₂).map (fun i => ((a + b) / b) * ((i + 1 : ℕ) : ℝ))
  have hprod_L : ((L₁ ++ L₂).map (fun y => a + b - y)).prod =
      (∏ i ∈ Finset.Icc 1 k₁, (a + b - ((a + b) / a) * (i : ℝ))) *
      (∏ i ∈ Finset.Icc 1 k₂, (a + b - ((a + b) / b) * (i : ℝ))) := by
    rw [List.map_append, List.prod_append, prod_Icc_one_eq_list_range, prod_Icc_one_eq_list_range]
    simp [L₁, L₂, List.map_map, Function.comp_def]
  rw [← hprod_L]
  apply list_prod_sub_le_Icc (a + b) (k₁ + k₂) (L₁ ++ L₂)
  · simp [L₁, L₂]
  · intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp hi)
      have hlt : ((i + 1 : ℕ) : ℝ) < a := lt_of_le_of_lt hi' hk₁
      refine ⟨by positivity, ?_⟩
      calc ((a + b) / a) * ((i + 1 : ℕ) : ℝ) < ((a + b) / a) * a :=
            mul_lt_mul_of_pos_left hlt (div_pos hab ha)
        _ = a + b := by field_simp
    · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp hi)
      have hlt : ((i + 1 : ℕ) : ℝ) < b := lt_of_le_of_lt hi' hk₂
      refine ⟨by positivity, ?_⟩
      calc ((a + b) / b) * ((i + 1 : ℕ) : ℝ) < ((a + b) / b) * b :=
            mul_lt_mul_of_pos_left hlt (div_pos hab hb)
        _ = a + b := by field_simp
  · intro x hx
    rw [List.countP_append, Nat.cast_add]
    have h1 := countP_linear_range_le (div_pos hab ha) hx k₁
    have h2 := countP_linear_range_le (div_pos hab hb) hx k₂
    have hcomb : (a / (a + b)) * (((a + b) / a) * (L₁.countP (fun y => decide (y ≤ x)) : ℝ)) +
        (b / (a + b)) * (((a + b) / b) * (L₂.countP (fun y => decide (y ≤ x)) : ℝ)) ≤
        (a / (a + b)) * x + (b / (a + b)) * x :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos ha hab)))
                 (mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hb hab)))
    have hsimp1 : (a / (a + b)) * (((a + b) / a) * (L₁.countP (fun y => decide (y ≤ x)) : ℝ)) =
        (L₁.countP (fun y => decide (y ≤ x)) : ℝ) := by field_simp
    have hsimp2 : (b / (a + b)) * (((a + b) / b) * (L₂.countP (fun y => decide (y ≤ x)) : ℝ)) =
        (L₂.countP (fun y => decide (y ≤ x)) : ℝ) := by field_simp
    have hsimp3 : (a / (a + b)) * x + (b / (a + b)) * x = x := by field_simp
    linarith

-- -------------------- PROOF OF CLAIM 34 (φ monotonicity) --------------------

theorem prove_claim_30 : claim_30 := by
  intro k i hk hi hik
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hC_pos : (0 : ℝ) < ((Nat.choose k (i + 1) : ℕ) : ℝ) * (i : ℝ) ^ (i + 1) := by
    have hch : 0 < Nat.choose k (i + 1) := Nat.choose_pos (by omega)
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    exact mul_pos (by exact_mod_cast hch) (pow_pos hi_pos _)
  let g : ℝ → ℝ := fun u => (u - ((i : ℝ) + 1)) ^ (k - i - 1) / u ^ k
  have hg_anti : StrictAntiOn g (Set.Ioi (k : ℝ)) := by
    by_cases htop : k - i - 1 = 0
    · intro u hu v hv huv
      have hu0 : 0 < u := lt_trans hk_pos (Set.mem_Ioi.mp hu)
      have hv0 : 0 < v := lt_trans hk_pos (Set.mem_Ioi.mp hv)
      simp only [g, htop, pow_zero]
      exact div_lt_div_of_pos_left one_pos (pow_pos hu0 k) (pow_lt_pow_left₀ huv (le_of_lt hu0) (by omega))
    · have hm_pos : 1 ≤ k - i - 1 := by omega
      apply strictAntiOn_of_deriv_neg (convex_Ioi (k : ℝ))
      · intro u hu
        have hu_ne : u ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (lt_trans hk_pos (Set.mem_Ioi.mp hu)))
        exact ContinuousAt.continuousWithinAt
          ((((continuousAt_id.sub continuousAt_const).pow _).div (continuousAt_id.pow k) hu_ne))
      · intro u hu
        rw [interior_Ioi] at hu
        have hu_gt : (k : ℝ) < u := Set.mem_Ioi.mp hu
        have hu_pos : 0 < u := lt_trans hk_pos hu_gt
        have hu_sub_pos : 0 < u - ((i : ℝ) + 1) := by
          have : ((i : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast (show i + 1 ≤ k by omega)
          linarith
        have hd1 : HasDerivAt (fun x : ℝ => (x - ((i : ℝ) + 1)) ^ (k - i - 1))
            (((k - i - 1 : ℕ) : ℝ) * (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1)) u := by
          have h := ((hasDerivAt_id u).sub_const ((i : ℝ) + 1)).pow (k - i - 1)
          rw [mul_one] at h
          exact h
        have hd2 : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * u ^ (k - 1)) u :=
          hasDerivAt_pow k u
        have hd : HasDerivAt g
            ((((k - i - 1 : ℕ) : ℝ) * (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1) * u ^ k -
              (u - ((i : ℝ) + 1)) ^ (k - i - 1) * ((k : ℝ) * u ^ (k - 1))) / (u ^ k) ^ 2) u :=
          hd1.div hd2 (pow_ne_zero k (ne_of_gt hu_pos))
        rw [hd.deriv]
        apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (pow_ne_zero k (ne_of_gt hu_pos)))
        have hpow1 : (u - ((i : ℝ) + 1)) ^ (k - i - 1) =
            (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1) * (u - ((i : ℝ) + 1)) := by
          conv_lhs => rw [show k - i - 1 = (k - i - 1 - 1) + 1 by omega, pow_succ]
        have hpow2 : u ^ k = u ^ (k - 1) * u := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have hcast : ((k - i - 1 : ℕ) : ℝ) = (k : ℝ) - ((i : ℝ) + 1) := by
          have h1 : i + 1 ≤ k := by omega
          rw [show k - i - 1 = k - (i + 1) by omega, Nat.cast_sub h1]; push_cast; ring
        rw [hpow1, hpow2, hcast]
        have hfact : ((k : ℝ) - ((i : ℝ) + 1)) * (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1) * (u ^ (k - 1) * u) -
            (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1) * (u - ((i : ℝ) + 1)) * ((k : ℝ) * u ^ (k - 1)) =
            (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1) * u ^ (k - 1) * (((i : ℝ) + 1) * ((k : ℝ) - u)) := by
          ring
        rw [hfact]
        have hp1 : 0 < (u - ((i : ℝ) + 1)) ^ (k - i - 1 - 1) * u ^ (k - 1) :=
          mul_pos (pow_pos hu_sub_pos _) (pow_pos hu_pos _)
        have hp2 : ((i : ℝ) + 1) * ((k : ℝ) - u) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (by linarith)
        exact mul_neg_of_pos_of_neg hp1 hp2
  intro c₁ hc₁ c₂ hc₂ hlt
  have hu1 : (k : ℝ) < c₁ * ((k : ℝ) - 1) := by
    have := (div_lt_iff₀ hk1_pos).mp (Set.mem_Ioi.mp hc₁)
    linarith
  have hu2 : (k : ℝ) < c₂ * ((k : ℝ) - 1) := by
    have := (div_lt_iff₀ hk1_pos).mp (Set.mem_Ioi.mp hc₂)
    linarith
  have huv : c₁ * ((k : ℝ) - 1) < c₂ * ((k : ℝ) - 1) :=
    mul_lt_mul_of_pos_right hlt hk1_pos
  have hphi_eq : ∀ c' : ℝ, phiApp k i c' =
      (((Nat.choose k (i + 1) : ℕ) : ℝ) * (i : ℝ) ^ (i + 1)) * g (c' * ((k : ℝ) - 1)) := by
    intro c'
    simp only [phiApp, g]
    have hsub : c' * ((k : ℝ) - 1) - (i : ℝ) - 1 = c' * ((k : ℝ) - 1) - ((i : ℝ) + 1) := by ring
    rw [hsub]; ring
  change phiApp k i c₂ < phiApp k i c₁
  rw [hphi_eq c₁, hphi_eq c₂]
  exact mul_lt_mul_of_pos_left (hg_anti hu1 hu2 huv) hC_pos

-- -------------------- PROOFS OF CLAIMS 35 & 36 (Items A & B) --------------------

private lemma exp_neg_ge_p5 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) := by
  let f : ℝ → ℝ := fun t => Real.exp t * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Real.continuous_exp.mul (by fun_prop)).continuousOn
    · intro t _
      exact (Real.differentiableAt_exp.mul (by fun_prop)).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
          (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
        have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
        have h4 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          convert ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
        have h5 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
          convert ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
        have h6 : HasDerivAt (fun s : ℝ => s ^ 5 / 120) (t ^ 4 / 24) t := by
          convert ((hasDerivAt_pow 5 t).div_const 120) using 1; ring
        convert ((((h1.sub h2).add h3).sub h4).add h5).sub h6 using 1; ring
      have hf : HasDerivAt f (Real.exp t * (-t ^ 5 / 120)) t := by
        convert (Real.hasDerivAt_exp t).mul hp using 1; ring
      rw [hf.deriv]
      have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      have : 0 ≤ t ^ 5 / 120 := by positivity
      nlinarith [Real.exp_pos t]
  have hle : f x ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hle
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  dsimp only [f] at hmul
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
  exact hmul

private lemma exp_neg_le_q4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t => Real.exp t * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_exp.mul (by fun_prop)).continuousOn
    · intro t _
      exact (Real.differentiableAt_exp.mul (by fun_prop)).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
          (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
        have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
        have h4 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          convert ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
        have h5 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
          convert ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
        convert (((h1.sub h2).add h3).sub h4).add h5 using 1; ring
      have hg : HasDerivAt g (Real.exp t * (t ^ 4 / 24)) t := by
        convert (Real.hasDerivAt_exp t).mul hp using 1; ring
      rw [hg.deriv]
      have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      have : 0 ≤ t ^ 4 / 24 := by positivity
      exact mul_nonneg (le_of_lt (Real.exp_pos t)) this
  have hle : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hle
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  dsimp only [g] at hmul
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
  exact hmul

private lemma q1Ratio_ge_of_p5 {c : ℝ} {k : ℕ} (hc : 1 < c) (hk : 2 ≤ k) :
    let x := ((k : ℝ) - 1) / (c * ((k : ℝ) - 1) - 1)
    let p5 := 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120
    (0 < 1 - p5) → (c - 1) / (c * (1 - p5)) ≤ q1Ratio c k := by
  intro x p5 hp5
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden : 0 < c * ((k : ℝ) - 1) - 1 := by nlinarith
  have hx : 0 < x := div_pos (by linarith) hden
  have hexp_lt : Real.exp (-x) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hexp_ge : p5 ≤ Real.exp (-x) := exp_neg_ge_p5 (le_of_lt hx)
  have h1 : 1 - Real.exp (-x) ≤ 1 - p5 := by linarith
  have hpos1 : 0 < c * (1 - Real.exp (-x)) := mul_pos (by linarith) (by linarith)
  have hpos2 : 0 < c * (1 - p5) := mul_pos (by linarith) hp5
  unfold q1Ratio
  change (c - 1) / (c * (1 - p5)) ≤ (c - 1) / (c * (1 - Real.exp (-x)))
  exact div_le_div_of_nonneg_left (by linarith) hpos1 (mul_le_mul_of_nonneg_left h1 (by linarith))

private lemma q1Ratio_le_of_q4 {c : ℝ} {k : ℕ} (hc : 1 < c) (hk : 2 ≤ k) :
    let x := ((k : ℝ) - 1) / (c * ((k : ℝ) - 1) - 1)
    let q4 := 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24
    (0 < 1 - q4) → q1Ratio c k ≤ (c - 1) / (c * (1 - q4)) := by
  intro x q4 hq4
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden : 0 < c * ((k : ℝ) - 1) - 1 := by nlinarith
  have hx : 0 < x := div_pos (by linarith) hden
  have hexp_le : Real.exp (-x) ≤ q4 := exp_neg_le_q4 (le_of_lt hx)
  have h1 : 1 - q4 ≤ 1 - Real.exp (-x) := by linarith
  have hpos1 : 0 < c * (1 - q4) := mul_pos (by linarith) hq4
  unfold q1Ratio
  change (c - 1) / (c * (1 - Real.exp (-x))) ≤ (c - 1) / (c * (1 - q4))
  exact div_le_div_of_nonneg_left (by linarith) hpos1 (mul_le_mul_of_nonneg_left h1 (by linarith))

private lemma sum_Icc_one_eq_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 n, f i) = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]

set_option maxHeartbeats 800000 in
theorem prove_claim_31 : claim_31 := by
  dsimp only [claim_31]
  intro k hk4 hk10
  have hq1 : ∀ n : ℕ, 4 ≤ n →
      let c : ℝ := 1666 / 1000
      let x := ((n : ℝ) - 1) / (c * ((n : ℝ) - 1) - 1)
      let p5 := 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120
      (0 < 1 - p5) → (c - 1) / (c * (1 - p5)) ≤ q1Ratio c n :=
    fun n hn => q1Ratio_ge_of_p5 (by norm_num) (by omega)
  interval_cases k
  · -- k = 4
    have hb := hq1 4 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
  · -- k = 5
    have hb := hq1 5 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
  · -- k = 6
    have hb := hq1 6 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
  · -- k = 7
    have hb := hq1 7 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
  · -- k = 8
    have hb := hq1 8 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
  · -- k = 9
    have hb := hq1 9 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]
  · -- k = 10
    have hb := hq1 10 (by omega) (by norm_num)
    constructor
    · dsimp [isConsistent, q2Ratio, phiApp] at hb ⊢
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose] at hb ⊢; linarith
    · dsimp [isRobust, phiApp]
      simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.choose]

set_option maxHeartbeats 800000 in
theorem refute_claim_32 : ¬ claim_32 := by
  intro h
  have h11 := (h 11 (by omega) (by omega)).1
  have hub := q1Ratio_le_of_q4 (c := (1666 / 1000 : ℝ)) (k := 11) (by norm_num) (by omega) (by norm_num)
  dsimp [isConsistent, q2Ratio, phiApp] at h11 hub
  simp only [sum_Icc_one_eq_range, Finset.sum_range_succ, Finset.sum_range_zero] at h11
  norm_num [Nat.choose] at h11 hub
  linarith

-- -------------------- PROOF OF CLAIM 37 (Section 5.1 extremal limits) --------------------

private lemma descFactorial_cast_eq_prod (m k : ℕ) (hmk : k ≤ m) :
    ((m.descFactorial k : ℕ) : ℝ) = ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega)]
    rw [Nat.cast_sub (by omega : k ≤ m)]
    ring

private lemma tendsto_choose_ratio (k : ℕ) {c : ℝ} (hc : 0 < c) {a : ℕ → ℕ}
    (ha : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ => ((Nat.choose (a n) k : ℕ) : ℝ) / ((Nat.choose n k : ℕ) : ℝ))
      Filter.atTop (nhds (c ^ k)) := by
  have hfact_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have ha_ge : ∀ᶠ n : ℕ in Filter.atTop, k ≤ a n := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, c / 2 < (a n : ℝ) / (n : ℝ) :=
      ha.eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, (k : ℝ) / (c / 2) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_gt_atTop _)
    filter_upwards [h1, h2, Filter.eventually_ge_atTop 1] with n hn1 hn2 hn_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hmul : (c / 2) * (n : ℝ) < (a n : ℝ) := (lt_div_iff₀ hn_r).mp hn1
    have hkn : (k : ℝ) < (c / 2) * (n : ℝ) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < c / 2)).mp hn2
      linarith
    exact_mod_cast le_of_lt (lt_trans hkn hmul)
  have heq : (fun n : ℕ => ((Nat.choose (a n) k : ℕ) : ℝ) / ((Nat.choose n k : ℕ) : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ => ∏ j ∈ Finset.range k, (((a n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ)) / (1 - (j : ℝ) / (n : ℝ)))) := by
    filter_upwards [ha_ge, Filter.eventually_ge_atTop (k + 1)] with n hna hnk
    have hnk' : k ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hch1 : ((Nat.choose (a n) k : ℕ) : ℝ) = ((a n).descFactorial k : ℝ) / ((Nat.factorial k : ℕ) : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (a n) k
      have h' : ((a n).descFactorial k : ℝ) = ((Nat.factorial k : ℕ) : ℝ) * ((Nat.choose (a n) k : ℕ) : ℝ) := by
        exact_mod_cast this
      field_simp [ne_of_gt hfact_pos]; linarith
    have hch2 : ((Nat.choose n k : ℕ) : ℝ) = (n.descFactorial k : ℝ) / ((Nat.factorial k : ℕ) : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose n k
      have h' : (n.descFactorial k : ℝ) = ((Nat.factorial k : ℕ) : ℝ) * ((Nat.choose n k : ℕ) : ℝ) := by
        exact_mod_cast this
      field_simp [ne_of_gt hfact_pos]; linarith
    rw [hch1, hch2, div_div_div_cancel_right₀ (ne_of_gt hfact_pos),
        descFactorial_cast_eq_prod (a n) k hna, descFactorial_cast_eq_prod n k hnk',
        ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hnj : (n : ℝ) - (j : ℝ) ≠ 0 := by
      have : (j : ℝ) < (n : ℝ) := by exact_mod_cast (show j < n by omega)
      linarith
    field_simp [ne_of_gt hn_pos, hnj]
  rw [Filter.tendsto_congr' heq]
  have hfac : ∀ j : ℕ, Filter.Tendsto
      (fun n : ℕ => ((a n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ)) / (1 - (j : ℝ) / (n : ℝ)))
      Filter.atTop (nhds c) := by
    intro j
    have hj0 : Filter.Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)
    have hnum : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ))
        Filter.atTop (nhds (c - 0)) := ha.sub hj0
    have hden : Filter.Tendsto (fun n : ℕ => 1 - (j : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hj0
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, sub_zero, div_one] at hdiv
    exact hdiv
  suffices hprod : ∀ m : ℕ, Filter.Tendsto
      (fun n : ℕ => ∏ j ∈ Finset.range m, (((a n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ)) / (1 - (j : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (c ^ m)) from hprod k
  intro m
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.prod_range_succ, pow_succ]
    exact ih.mul (hfac m)

private lemma tendsto_floor_mul_div (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => ((⌊x * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds x) := by
  have hlo : Filter.Tendsto (fun n : ℕ => x - 1 / (n : ℝ)) Filter.atTop (nhds x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hhi : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds x) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlt := Nat.lt_floor_add_one (x * (n : ℝ))
      rw [le_div_iff₀ hn_pos]
      have hmul : (x - 1 / (n : ℝ)) * (n : ℝ) = x * (n : ℝ) - 1 := by field_simp
      linarith)
    (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (mul_nonneg hx (le_of_lt hn_pos)))

theorem prove_claim_28 : claim_28 := by
  intro n k s hk hs hn
  have h25 := prove_claim_25 n k s hk hs (le_of_eq hn.symm)
  rw [h25.2.2.2, hn]
  have hk_pos : 0 < k := by omega
  apply Nat.eq_of_mul_eq_mul_right hk_pos
  have hcho := Nat.choose_succ_right_eq (k * (s + 1) - 1) (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  have hsub : k * (s + 1) - 1 - (k - 1) = k * s := by
    have : k * (s + 1) = k * s + k := by ring
    omega
  rw [hk1, hsub] at hcho
  rw [hcho]
  ring

-- -------------------- PROOF OF CLAIM 38 (Appendix line 910) --------------------

private lemma descFactorial_le_pred_pow (k i : ℕ) (hk : 3 ≤ k) (hi : 2 ≤ i) (hik : i ≤ k - 1) :
    k.descFactorial (i + 1) ≤ (k - 1) ^ (i + 1) := by
  have hbase : k * (k - 1) * (k - 2) ≤ (k - 1) ^ 3 := by
    have hk2 : k = (k - 1) + 1 := by omega
    have hk3 : k - 2 + 1 = k - 1 := by omega
    have hsq : k * (k - 2) ≤ (k - 1) ^ 2 := by
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega]
      nlinarith
    calc k * (k - 1) * (k - 2) = (k - 1) * (k * (k - 2)) := by ring
      _ ≤ (k - 1) * (k - 1) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = (k - 1) ^ 3 := by ring
  suffices hgen : ∀ m : ℕ, 2 ≤ m → m ≤ k - 1 → k.descFactorial (m + 1) ≤ (k - 1) ^ (m + 1) from
    hgen i hi hik
  intro m hm hmk
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2
      have h3 : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
        ring
      change k.descFactorial 3 ≤ (k - 1) ^ 3
      rw [h3]
      exact hbase
    · have hm_ge : 2 ≤ m := by omega
      have hih := ih hm_ge (by omega)
      rw [Nat.descFactorial_succ, pow_succ]
      have hfac : k - (m + 1) ≤ k - 1 := by omega
      calc (k - (m + 1)) * k.descFactorial (m + 1)
          ≤ (k - 1) * (k - 1) ^ (m + 1) := Nat.mul_le_mul hfac hih
        _ = (k - 1) ^ (m + 1) * (k - 1) := mul_comm _ _

theorem prove_claim_33 : claim_33 := by
  intro k i c hk hi hik hc hci
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc_pos : 0 < c := by linarith
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hfact_pos : (0 : ℝ) < ((Nat.factorial (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (i + 1)
  have hck1_pos : 0 < c * ((k : ℝ) - 1) := mul_pos hc_pos hk1_pos
  constructor
  · -- First inequality: φ(k,i,c) ≤ i^(i+1) * exp(-(i+1)(k-i-1)/(c(k-1))) / ((i+1)! * c^(i+1))
    have hch_le : ((Nat.choose k (i + 1) : ℕ) : ℝ) ≤ ((k : ℝ) - 1) ^ (i + 1) / ((Nat.factorial (i + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hfact_pos]
      have h1 := Nat.descFactorial_eq_factorial_mul_choose k (i + 1)
      have h2 := descFactorial_le_pred_pow k i hk hi hik
      have h3 : Nat.choose k (i + 1) * Nat.factorial (i + 1) ≤ (k - 1) ^ (i + 1) := by
        rw [mul_comm, ← h1]; exact h2
      have h4 : (((Nat.choose k (i + 1) : ℕ) : ℝ) * ((Nat.factorial (i + 1) : ℕ) : ℝ)) ≤
          (((k - 1 : ℕ) : ℝ) ^ (i + 1)) := by exact_mod_cast h3
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h4
    have hbase_nn : 0 ≤ 1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1)) := by
      have : ((i : ℝ) + 1) / (c * ((k : ℝ) - 1)) ≤ 1 := (div_le_one hck1_pos).mpr hci
      linarith
    have hbase_le : 1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1)) ≤
        Real.exp (-(((i : ℝ) + 1) / (c * ((k : ℝ) - 1)))) := by
      have := Real.add_one_le_exp (-(((i : ℝ) + 1) / (c * ((k : ℝ) - 1))))
      linarith
    have hpow_le : (1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1))) ^ (k - i - 1) ≤
        Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) := by
      calc (1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1))) ^ (k - i - 1)
          ≤ (Real.exp (-(((i : ℝ) + 1) / (c * ((k : ℝ) - 1))))) ^ (k - i - 1) :=
            pow_le_pow_left₀ hbase_nn hbase_le (k - i - 1)
        _ = Real.exp (((k - i - 1 : ℕ) : ℝ) * -(((i : ℝ) + 1) / (c * ((k : ℝ) - 1)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) := by
            congr 1
            have hcast : ((k - i - 1 : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) - 1 := by
              rw [show k - i - 1 = k - (i + 1) by omega, Nat.cast_sub (by omega : i + 1 ≤ k)]
              push_cast; ring
            rw [hcast]; ring
    have hphi_rw : phiApp k i c =
        (((Nat.choose k (i + 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ (i + 1)) *
        ((i : ℝ) ^ (i + 1) / c ^ (i + 1)) *
        (1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1))) ^ (k - i - 1) := by
      unfold phiApp
      have hsplit : (c * ((k : ℝ) - 1)) ^ k =
          (c * ((k : ℝ) - 1)) ^ (i + 1) * (c * ((k : ℝ) - 1)) ^ (k - i - 1) := by
        rw [← pow_add, show (i + 1) + (k - i - 1) = k by omega]
      have hdiv_pow : (c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1) /
          (c * ((k : ℝ) - 1)) ^ (k - i - 1) =
          (1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1))) ^ (k - i - 1) := by
        rw [← div_pow]
        congr 1
        field_simp [ne_of_gt hck1_pos]
        ring
      rw [hsplit]
      have hmp : (c * ((k : ℝ) - 1)) ^ (i + 1) = c ^ (i + 1) * ((k : ℝ) - 1) ^ (i + 1) := mul_pow _ _ _
      rw [hmp]
      calc ((Nat.choose k (i + 1) : ℕ) : ℝ) *
            ((i : ℝ) ^ (i + 1) * (c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1) /
              (c ^ (i + 1) * ((k : ℝ) - 1) ^ (i + 1) * (c * ((k : ℝ) - 1)) ^ (k - i - 1)))
          = (((Nat.choose k (i + 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ (i + 1)) *
            ((i : ℝ) ^ (i + 1) / c ^ (i + 1)) *
            ((c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1) / (c * ((k : ℝ) - 1)) ^ (k - i - 1)) := by
              have hc_ne : c ^ (i + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hc_pos)
              have hk1_ne : ((k : ℝ) - 1) ^ (i + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hk1_pos)
              have hck_ne : (c * ((k : ℝ) - 1)) ^ (k - i - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hck1_pos)
              field_simp [hc_ne, hk1_ne, hck_ne]
        _ = _ := by rw [hdiv_pow]
    rw [hphi_rw]
    have h1 : ((Nat.choose k (i + 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ (i + 1) ≤
        1 / ((Nat.factorial (i + 1) : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hk1_pos _) hfact_pos, one_mul]
      exact (le_div_iff₀ hfact_pos).mp hch_le
    have h2 : (((Nat.choose k (i + 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ (i + 1)) *
        ((i : ℝ) ^ (i + 1) / c ^ (i + 1)) ≤
        (1 / ((Nat.factorial (i + 1) : ℕ) : ℝ)) * ((i : ℝ) ^ (i + 1) / c ^ (i + 1)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (((Nat.choose k (i + 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ (i + 1)) *
        ((i : ℝ) ^ (i + 1) / c ^ (i + 1)) *
        (1 - ((i : ℝ) + 1) / (c * ((k : ℝ) - 1))) ^ (k - i - 1) ≤
        ((1 / ((Nat.factorial (i + 1) : ℕ) : ℝ)) * ((i : ℝ) ^ (i + 1) / c ^ (i + 1))) *
        Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) :=
      mul_le_mul h2 hpow_le (pow_nonneg hbase_nn _) (by positivity)
    calc _ ≤ _ := h3
      _ = _ := by ring
  · -- Second inequality: via i^(i+1) / (i+1)! ≤ exp(i) and i(i+1)/(ck(k-1)) ≤ 1/c < 1
    have hterm : (i : ℝ) ^ (i + 1) / ((Nat.factorial (i + 1) : ℕ) : ℝ) ≤ Real.exp (i : ℝ) := by
      have hsum_le := Real.sum_le_exp_of_nonneg (le_of_lt hi_pos) (i + 2)
      have hmem : i + 1 ∈ Finset.range (i + 2) := Finset.mem_range.mpr (by omega)
      have hsingle : (i : ℝ) ^ (i + 1) / ((Nat.factorial (i + 1) : ℕ) : ℝ) ≤
          ∑ m ∈ Finset.range (i + 2), (i : ℝ) ^ m / ((Nat.factorial m : ℕ) : ℝ) :=
        Finset.single_le_sum (f := fun m : ℕ => (i : ℝ) ^ m / ((Nat.factorial m : ℕ) : ℝ))
          (fun m _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hmem
      exact le_trans hsingle hsum_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hmul_le : (i : ℝ) * ((i : ℝ) + 1) ≤ ((k : ℝ) - 1) * (k : ℝ) := by
      have hi_le : (i : ℝ) ≤ (k : ℝ) - 1 := by
        have : i + 1 ≤ k := by omega
        have : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hfrac_le : (i : ℝ) * ((i : ℝ) + 1) / (c * (k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hexp_arg : (i : ℝ) + -(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1)) ≤
        ((i + 1 : ℕ) : ℝ) * (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c)) := by
      have hdiff : ((i + 1 : ℕ) : ℝ) * (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c)) -
          ((i : ℝ) + -(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) =
          1 - (i : ℝ) * ((i : ℝ) + 1) / (c * (k : ℝ) * ((k : ℝ) - 1)) := by
        push_cast
        field_simp [ne_of_gt hc_pos, ne_of_gt hk_pos, ne_of_gt hk1_pos]
        ring
      linarith
    have hprod_le : ((i : ℝ) ^ (i + 1) / ((Nat.factorial (i + 1) : ℕ) : ℝ)) *
        Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) ≤
        (Real.exp (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c))) ^ (i + 1) := by
      calc ((i : ℝ) ^ (i + 1) / ((Nat.factorial (i + 1) : ℕ) : ℝ)) *
            Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1)))
          ≤ Real.exp (i : ℝ) * Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hterm (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((i : ℝ) + -(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1))) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (((i + 1 : ℕ) : ℝ) * (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c))) :=
            Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c))) ^ (i + 1) :=
            Real.exp_nat_mul _ _
    rw [div_pow]
    calc ((i : ℝ) ^ (i + 1) * Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1)))) /
          (((Nat.factorial (i + 1) : ℕ) : ℝ) * c ^ (i + 1))
        = (((i : ℝ) ^ (i + 1) / ((Nat.factorial (i + 1) : ℕ) : ℝ)) *
            Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1)) / (c * ((k : ℝ) - 1)))) / c ^ (i + 1) := by
          ring
      _ ≤ (Real.exp (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c))) ^ (i + 1) / c ^ (i + 1) :=
          div_le_div_of_nonneg_right hprod_le (by positivity)

-- ==================== CHUNK E: REMAINING FORMALIZED CLAIMS (OPEN) ====================

/-- Real-threshold integral maximum size m(n, k, s) with nu(F) < s + 1. -/
noncomputable def emcMaxR (n k : ℕ) (s : ℝ) : ℕ :=
  (@Finset.filter _ (fun F => (matchNum F : ℝ) < s + 1) (Classical.decPred _)
    (kSubsets n k).powerset).sup Finset.card

/-- Real-threshold integral Dirac threshold m_d(n, k, s) with nu(F) < s + 1. -/
noncomputable def diracMaxR (n k d : ℕ) (s : ℝ) : ℕ :=
  (@Finset.filter _ (fun F => (matchNum F : ℝ) < s + 1) (Classical.decPred _)
    (kSubsets n k).powerset).sup (minDeg n d)

/-- Asymptotic integral Dirac threshold c_x = limsup_{n→∞} m_d(n,k,xn) / C(n-d, k-d). -/
noncomputable def cInt (k d : ℕ) (x : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ => (diracMaxR n k d (x * (n : ℝ)) : ℝ) / ((Nat.choose (n - d) (k - d) : ℕ) : ℝ))
    Filter.atTop

/-- Degree of vertex v in a multihypergraph H (counted with multiplicities). -/
def multiDeg (H : Multiset (Finset ℕ)) (v : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

/-- Maximum degree Δ(H) of a multihypergraph H on [n]. -/
def multiMaxDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  (Finset.Icc 1 n).sup (multiDeg H)

/-- Average degree d(H) of a multihypergraph H on [n]. -/
noncomputable def multiAvgDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℝ :=
  (∑ v ∈ Finset.Icc 1 n, (multiDeg H v : ℝ)) / (n : ℝ)

/-- Codegree of distinct vertices v, w in a multihypergraph H (counted with multiplicities). -/
def multiCodeg (H : Multiset (Finset ℕ)) (v w : ℕ) : ℕ :=
  (H.filter (fun e => v ∈ e ∧ w ∈ e)).card

/-- Theorem 1 (Main Theorem): m(n,k,s) = C(n,k) - C(n-s,k) for n ≥ (5/3)sk - (2/3)s and s ≥ s₀. -/
def claim_1 : Prop :=
  ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
    ((5 : ℝ) / 3) * (s : ℝ) * (k : ℝ) - ((2 : ℝ) / 3) * (s : ℝ) ≤ (n : ℝ) →
    emcMax n k s = Nat.choose n k - Nat.choose (n - s) k

/-- Theorem 2: Universal EMC upper bound for 1 < γ ≤ 5/3 and n ≥ γsk - (γ-1)s. -/
def claim_2 : Prop :=
  ∀ γ : ℝ, 1 < γ → γ ≤ 5 / 3 →
    ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
      γ * (s : ℝ) * (k : ℝ) - (γ - 1) * (s : ℝ) ≤ (n : ℝ) →
      (emcMax n k s : ℝ) ≤
        ((Nat.choose n k : ℕ) : ℝ) -
          ((γ - 1) / 2) * ((5 * (k : ℝ) - 2) / (γ * (k : ℝ) - (γ - 1))) *
            ((Nat.choose (n - s) k : ℕ) : ℝ)

/-- Theorem 12: Azuma-Hoeffding concentration for |G ∩ B| over uniform t-matchings. -/
def claim_12 : Prop :=
  ∀ m l t : ℕ, 1 ≤ l → 1 ≤ t → t * l ≤ m → ∀ G : Finset (Finset ℕ), G ⊆ kSubsets m l →
    let Ω := tMatchingSpace m l t
    let α : ℝ := (G.card : ℝ) / ((Nat.choose m l : ℕ) : ℝ)
    ∀ β : ℝ, 0 < β →
      unifProb Ω (fun B => 2 * β * Real.sqrt (t : ℝ) ≤ |etaRV G B - α * (t : ℝ)|) ≤
        2 * Real.exp (-(β ^ 2) / 2)

/-- Proposition 13: Small-alpha tail comparison Pr[η ≥ 4Ct] ≤ 2 exp(-C²t/2) Pr[|η - 2Ct| ≤ Ct]. -/
def claim_13 : Prop :=
  ∀ m l t : ℕ, 1 ≤ l → 1 ≤ t → t * l ≤ m → ∀ G : Finset (Finset ℕ), G ⊆ kSubsets m l →
    let Ω := tMatchingSpace m l t
    let α : ℝ := (G.card : ℝ) / ((Nat.choose m l : ℕ) : ℝ)
    ∀ C : ℝ, 0 < C → C ≤ 1 / 2 → α ≤ C → 16 ≤ C ^ 2 * (t : ℝ) →
      unifProb Ω (fun B => 4 * C * (t : ℝ) ≤ etaRV G B) ≤
        2 * Real.exp (-(C ^ 2 * (t : ℝ)) / 2) *
          unifProb Ω (fun B => |etaRV G B - 2 * C * (t : ℝ)| ≤ C * (t : ℝ))

/-- Theorem 14: EMC holds for s ≥ s₀(ε) and n ≥ s + (1.666 + ε)s(k-1). -/
def claim_14 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
    (s : ℝ) + ((1666 / 1000 : ℝ) + ε) * (s : ℝ) * ((k : ℝ) - 1) ≤ (n : ℝ) →
    emcMax n k s = Nat.choose n k - Nat.choose (n - s) k

/-- Lemma 15: Weighted sum bound for cross-dependent nested families. -/
def claim_15 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ s l t : ℕ, s₀ ≤ s → 1 ≤ l →
    ∀ (Y : Finset ℕ) (F : Fin (s + 1) → Finset (Finset ℕ)),
      (∀ i, F i ⊆ Y.powersetCard l) → isCrossDependent F → isNested F → t * l ≤ Y.card →
      ∀ (x q α : ℝ), 0 < x → x ≤ (s : ℝ) + 1 → 0 < q → q ≤ (s : ℝ) + 1 →
        0 ≤ α → α ≤ 1 →
        ((F (Fin.last s)).card : ℝ) = α * ((Nat.choose Y.card l : ℕ) : ℝ) →
        (α + ε) * (t : ℝ) ≤ ((s : ℝ) * x) / q →
        (s : ℝ) + x + 1 ≤ (t : ℝ) →
        (∑ i : Fin s, ((F i.castSucc).card : ℝ)) + q * ((F (Fin.last s)).card : ℝ) ≤
          (s : ℝ) * ((Nat.choose Y.card l : ℕ) : ℝ)

/-- Theorem 22 (KOT / Section 7): asymptotic equivalence of fractional and integral Dirac thresholds for 0 ≤ d ≤ k - 1 and 0 ≤ x < 1/k. -/
def claim_18 : Prop :=
  ∀ (k d : ℕ) (x : ℝ), 1 ≤ k → d ≤ k - 1 → 0 ≤ x → x < 1 / (k : ℝ) →
    cStar k d x = cInt k d x

/-- Corollary 24: Asymptotic integral Dirac threshold equals 1 - (1 - x)^{k-d} when (5/3)(k-d)x - (2/3)x < 1. -/
def claim_20 : Prop :=
  ∀ (k : ℕ) (x : ℝ), 1 ≤ k → 0 < x → x < 1 / (k : ℝ) →
    ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      ((5 : ℝ) / 3) * ((k : ℝ) - (d : ℝ)) * x - ((2 : ℝ) / 3) * x < 1 →
      cInt k d x = 1 - (1 - x) ^ (k - d)

/-- Corollary 27: Asymptotic integral and fractional EMC (Eqs. 13 and 14) hold for k = 4 and 0 < x ≤ 1/5. -/
def claim_21 : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1 / 5 →
    Filter.Tendsto
      (fun n : ℕ => (emcMaxR n 4 (x * (n : ℝ)) : ℝ) / ((Nat.choose n 4 : ℕ) : ℝ))
      Filter.atTop (nhds (max (1 - (1 - x) ^ 4) ((4 * x) ^ 4))) ∧
    Filter.Tendsto
      (fun n : ℕ => (emcFracMaxR n 4 (x * (n : ℝ)) : ℝ) / ((Nat.choose n 4 : ℕ) : ℝ))
      Filter.atTop (nhds (max (1 - (1 - x) ^ 4) ((4 * x) ^ 4)))

/-- Theorem 29: Generalized Frankl-Rödl / Pippenger-Spencer matching in multihypergraphs. -/
def claim_22 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 1 ≤ k → 0 < δ →
    ∃ (n₀ : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (n : ℕ) (H : Multiset (Finset ℕ)) (c : ℝ),
        n₀ ≤ n → 1 ≤ n → (∀ e ∈ H, e ∈ kSubsets n k) →
        0 < c → multiAvgDeg n H / (multiMaxDeg n H : ℝ) = c →
        (∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
          (multiCodeg H v w : ℝ) ≤ ε * (multiMaxDeg n H : ℝ)) →
        ∃ M : Finset (Finset ℕ), (∀ e ∈ M, e ∈ H) ∧
          (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
          c - δ ≤ ((M.biUnion id).card : ℝ) / (n : ℝ)

/-- Theorem 32: Optimized EMC for k ∈ {4, 5, 6, 7, 8, 9} with improved constants c_k. -/
def claim_24 : Prop :=
  ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
    (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) →
    let ck : ℝ :=
      if k = 4 then 158 / 100
      else if k = 5 then 16 / 10
      else if k = 6 ∨ k = 7 then 161 / 100
      else 162 / 100
    ck * ((k : ℝ) - 1) * (s : ℝ) + (s : ℝ) ≤ (n : ℝ) →
    emcMax n k s = max (Nat.choose n k - Nat.choose (n - s) k) (Nat.choose (k * (s + 1) - 1) k)

-- ==================== ADDED CLAIMS FOR FULL COVERAGE (LEMMAS 16, 17, 19) AND PROVED TEXT CLAIMS ====================

/-- Lemma 16: Reduction of the EMC at n = floor(s + (c + ε)s(k - 1)) (c = 1.666) to inequalities (19) or (20). -/
def claim_34 : Prop :=
  let c : ℝ := 1666 / 1000
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
    n = Nat.floor ((s : ℝ) + (c + ε) * (s : ℝ) * ((k : ℝ) - 1)) →
    ∀ F : Finset (Finset ℕ), isInitial n k F → matchNum F ≤ s →
    ∀ (q' lam β : ℝ), 0 < lam → 0 < β →
      q' * ((shadow k (slice s F ∅)).card : ℝ) = ((slice s F ∅).card : ℝ) →
      ((shadow k (slice s F ∅)).card : ℝ) = lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) →
      ((slice s F ∅).card : ℝ) = β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) →
      (lam ≤ ((s : ℝ) * (c - 1)) / (q' * c) ∨ β ≤ ((c - 1) * (k : ℝ)) / (c ^ 2 * ((k : ℝ) - 1)) - ε) →
      F.card ≤ Nat.choose n k - Nat.choose (n - s) k

/-- Lemma 17: In the setting of Lemma 16 with c = 1.666, either (19) or (20) holds. -/
def claim_35 : Prop :=
  let c : ℝ := 1666 / 1000
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
    n = Nat.floor ((s : ℝ) + (c + ε) * (s : ℝ) * ((k : ℝ) - 1)) →
    ∀ F : Finset (Finset ℕ), isInitial n k F → matchNum F ≤ s →
    ∀ (q' lam β : ℝ), 0 < lam → 0 < β →
      q' * ((shadow k (slice s F ∅)).card : ℝ) = ((slice s F ∅).card : ℝ) →
      ((shadow k (slice s F ∅)).card : ℝ) = lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) →
      ((slice s F ∅).card : ℝ) = β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) →
      lam ≤ ((s : ℝ) * (c - 1)) / (q' * c) ∨ β ≤ ((c - 1) * (k : ℝ)) / (c ^ 2 * ((k : ℝ) - 1)) - ε

/-- Lemma 19: Extending an EMC upper bound from x to any y ∈ [x, 1/k] via convex combination. -/
def claim_36 : Prop :=
  ∀ (α : ℝ) (n₀ k : ℕ) (x : ℝ), 0 < α → α < 1 → 1 ≤ k → 0 < x → x < 1 / (k : ℝ) →
    (∀ n : ℕ, n₀ ≤ n → (emcMaxR n k (x * (n : ℝ)) : ℝ) / ((Nat.choose n k : ℕ) : ℝ) ≤ α) →
    ∀ y : ℝ, x ≤ y → y ≤ 1 / (k : ℝ) →
      ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → (∃ s : ℕ, y * (n : ℝ) = (s : ℝ)) →
        (emcMaxR n k (y * (n : ℝ)) : ℝ) / ((Nat.choose n k : ℕ) : ℝ) ≤
          α + ((y - x) / (1 / (k : ℝ) - x)) * (1 - α)

/-- Section 2, Eq. (8): Intersection of a family with nu(F) ≤ s and a full k-set partition has size ≤ s. -/
def claim_37 : Prop :=
  ∀ n k q s : ℕ, 1 ≤ k → 1 ≤ s → s < q → n = q * k →
    ∀ A : Fin q → Finset ℕ,
      (∀ i, A i ∈ kSubsets n k) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      Finset.univ.biUnion A = Finset.Icc 1 n →
      ∀ F : Finset (Finset ℕ), F ⊆ kSubsets n k → matchNum F ≤ s →
        (F ∩ Finset.univ.image A).card ≤ s

theorem prove_claim_37 : claim_37 := by
  intro n k q s hk hs hq hn A hAk hAdisj hApart F hFsub hFnu
  set M := F ∩ Finset.univ.image A
  have hM : isMatching F M := by
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro X hX Y hY hXY
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hX).2 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hY).2 with ⟨j, _, rfl⟩
    exact hAdisj i j (fun hij => hXY (by rw [hij]))
  exact le_trans (card_le_matchNum hM) hFnu

/-- Section 2.1 (line 215): (i+1)/(is) ≥ k/((k-1)s) > 1/s and |∂_res G| ≥ k/((k-1)s) * |G|. -/
def claim_38 : Prop :=
  ∀ m k s : ℕ, 2 ≤ k → 1 ≤ s → ∀ G : Finset (Finset ℕ),
    isInitial m k G → matchNum (shadow k G) ≤ s →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
        (k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ)) ≤ ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ)) ∧
        1 / (s : ℝ) < (k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ))) ∧
      ((k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ))) * (G.card : ℝ) ≤ ((resShadow k s G).card : ℝ)

theorem prove_claim_38 : claim_38 := by
  intro m k s hk hs G hGinit hnu
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hks_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) * (s : ℝ) := mul_pos hk1_pos hs_pos
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
  have hcoeff : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
      (k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ)) ≤ ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ)) ∧
      1 / (s : ℝ) < (k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ)) := by
    intro i hi1 hik
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have his_pos : (0 : ℝ) < (i : ℝ) * (s : ℝ) := mul_pos hi_pos hs_pos
    have hik_r : (i : ℝ) ≤ (k : ℝ) - 1 := by
      have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hik
      linarith
    constructor
    · rw [div_le_div_iff₀ hks_pos his_pos, hk_cast]
      nlinarith
    · rw [div_lt_div_iff₀ hs_pos hks_pos, hk_cast]
      nlinarith
  refine ⟨hcoeff, ?_⟩
  have h8 := prove_claim_8 m k s (by omega) hs G hGinit hnu
  have hG_eq : G = (Finset.Ico 1 k).biUnion (fun i => partGi k s i G) := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_Ico, partGi, Finset.mem_filter]
    constructor
    · intro hFG
      have hsp := iIndex_spec hk hs hGinit hnu hFG
      exact ⟨iIndex k s F, ⟨hsp.1, hsp.2.1⟩, hFG, rfl⟩
    · rintro ⟨_, _, hFG, _⟩
      exact hFG
  have hG_disj : ((Finset.Ico 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => partGi k s i G) := by
    intro i _ j _ hij
    change Disjoint (partGi k s i G) (partGi k s j G)
    rw [Finset.disjoint_left]
    intro F hFi hFj
    have hi := (Finset.mem_filter.mp hFi).2
    have hj := (Finset.mem_filter.mp hFj).2
    exact hij (hi.symm.trans hj)
  have hG_card : G.card = ∑ i ∈ Finset.Ico 1 k, (partGi k s i G).card := by
    conv_lhs => rw [hG_eq]
    exact Finset.card_biUnion (fun i hi j hj hij => hG_disj hi hj hij)
  have hR_sub : (Finset.Ico 1 k).biUnion (fun i => resShadow k s (partGi k s i G)) ⊆ resShadow k s G := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨i, _, hAi⟩
    rcases Finset.mem_filter.mp hAi with ⟨hAsh, ⟨F, hFi, hTFA, hAF⟩⟩
    have hFG : F ∈ G := (Finset.mem_filter.mp hFi).1
    refine Finset.mem_filter.mpr ⟨?_, ⟨F, hFG, hTFA, hAF⟩⟩
    rcases Finset.mem_biUnion.mp hAsh with ⟨B, hBi, hAB⟩
    exact Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hBi).1, hAB⟩
  have hR_disj : ((Finset.Ico 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => resShadow k s (partGi k s i G)) := by
    intro i hi j hj hij
    rcases Finset.mem_Ico.mp (Finset.mem_coe.mp hi) with ⟨hi1, hik⟩
    rcases Finset.mem_Ico.mp (Finset.mem_coe.mp hj) with ⟨hj1, hjk⟩
    exact h8.2 i j hi1 hik hj1 hjk hij
  have hR_card : ∑ i ∈ Finset.Ico 1 k, (resShadow k s (partGi k s i G)).card ≤ (resShadow k s G).card := by
    rw [← Finset.card_biUnion (fun i hi j hj hij => hR_disj hi hj hij)]
    exact Finset.card_le_card hR_sub
  calc ((k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ))) * (G.card : ℝ)
      = ∑ i ∈ Finset.Ico 1 k, ((k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ))) * ((partGi k s i G).card : ℝ) := by
        rw [hG_card, Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.Ico 1 k, ((resShadow k s (partGi k s i G)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
        have hc := (hcoeff i hi1 (by omega)).1
        have hbi := h8.1 i hi1 hik
        have hcast_is : (((i * s : ℕ) : ℝ)) = (i : ℝ) * (s : ℝ) := by push_cast; rfl
        rw [hcast_is] at hbi
        have hnn : (0 : ℝ) ≤ ((partGi k s i G).card : ℝ) := Nat.cast_nonneg _
        calc ((k : ℝ) / (((k - 1 : ℕ) : ℝ) * (s : ℝ))) * ((partGi k s i G).card : ℝ)
            ≤ (((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ))) * ((partGi k s i G).card : ℝ) :=
              mul_le_mul_of_nonneg_right hc hnn
          _ ≤ ((resShadow k s (partGi k s i G)).card : ℝ) := hbi
    _ ≤ ((resShadow k s G).card : ℝ) := by
        exact_mod_cast hR_card

/-- Section 4 (line 334): Theorem 14 implies Theorem 1. -/
def claim_39 : Prop :=
  claim_14 → claim_1

theorem prove_claim_39 : claim_39 := by
  intro h14
  obtain ⟨s₀, hs₀⟩ := h14 (1 / 3000 : ℝ) (by norm_num)
  refine ⟨s₀, fun n k s hn hk hs hnk hs0 hbound => ?_⟩
  apply hs₀ n k s hn hk hs hnk hs0
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  nlinarith

/-- Section 4 (line 336): Binomial recursion C(n,k) - C(n-s,k) = (C(n-1,k) - C(n-s-1,k)) + (C(n-1,k-1) - C(n-s-1,k-1)). -/
def claim_40 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    Nat.choose n k - Nat.choose (n - s) k =
      (Nat.choose (n - 1) k - Nat.choose (n - s - 1) k) +
      (Nat.choose (n - 1) (k - 1) - Nat.choose (n - s - 1) (k - 1))

theorem prove_claim_40 : claim_40 := by
  intro n k s hk hs hnk
  have hns : s + 1 ≤ n := by nlinarith
  have h1 : n = (n - 1) + 1 := by omega
  have h2 : n - s = (n - s - 1) + 1 := by omega
  have h3 : k = (k - 1) + 1 := by omega
  have hp1 : Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k := by
    cases n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero => omega
      | succ k' => simpa using Nat.choose_succ_succ n' k'
  have hp2 : Nat.choose (n - s) k = Nat.choose (n - s - 1) (k - 1) + Nat.choose (n - s - 1) k := by
    obtain ⟨a, ha⟩ : ∃ a, n - s = a + 1 := ⟨n - s - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    rw [ha, hb]
    simpa [Nat.add_sub_cancel] using Nat.choose_succ_succ a b
  have hm1 : Nat.choose (n - s - 1) k ≤ Nat.choose (n - 1) k :=
    Nat.choose_le_choose k (by omega)
  have hm2 : Nat.choose (n - s - 1) (k - 1) ≤ Nat.choose (n - 1) (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  omega

/-- Section 4 (lines 357-360): Inequality (21) on empty and singleton slices implies |F| ≤ |A|. -/
def claim_41 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    ∀ F : Finset (Finset ℕ), F ⊆ kSubsets n k →
      (∑ i ∈ Finset.Icc 1 (s + 1), (slice s F {i}).card) + (slice s F ∅).card ≤
        s * Nat.choose (n - s - 1) (k - 1) →
      F.card ≤ (extremalFam n k s 1).card

theorem prove_claim_41 : claim_41 := by
  intro n k s hk hs hnk F hFsub h21
  set A := extremalFam n k s 1
  set I := Finset.Icc 1 (s + 1)
  have hsn : s + 1 ≤ n := by nlinarith
  have hsplit : ∀ H : Finset (Finset ℕ),
      H.card = (H.filter (fun E => (E ∩ I).card ≤ 1)).card +
        (H.filter (fun E => ¬ ((E ∩ I).card ≤ 1))).card := by
    intro H
    have hdisj : Disjoint (H.filter (fun E => (E ∩ I).card ≤ 1))
        (H.filter (fun E => ¬ ((E ∩ I).card ≤ 1))) :=
      Finset.disjoint_left.mpr (fun E h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    have hun : H.filter (fun E => (E ∩ I).card ≤ 1) ∪ H.filter (fun E => ¬ ((E ∩ I).card ≤ 1)) = H := by
      ext E; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hF_split := hsplit F
  have hA_split := hsplit A
  have hhi : F.filter (fun E => ¬ ((E ∩ I).card ≤ 1)) ⊆ A.filter (fun E => ¬ ((E ∩ I).card ≤ 1)) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEF, hge2⟩
    refine Finset.mem_filter.mpr ⟨?_, hge2⟩
    refine Finset.mem_filter.mpr ⟨hFsub hEF, ?_⟩
    have h1 : 1 * (s + 1) - 1 = s := by omega
    rw [h1]
    have hI_eq : I = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [I, Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub : E ∩ I ⊆ insert (s + 1) (E ∩ Finset.Icc 1 s) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxE, hxI⟩
      rw [hI_eq] at hxI
      rcases Finset.mem_insert.mp hxI with rfl | hxs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxE, hxs⟩)
    have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    omega
  have hFlo_eq : (F.filter (fun E => (E ∩ I).card ≤ 1)).card =
      (∑ i ∈ I, (slice s F {i}).card) + (slice s F ∅).card := by
    have hdisj01 : Disjoint (F.filter (fun E => (E ∩ I).card = 1)) (F.filter (fun E => (E ∩ I).card = 0)) := by
      rw [Finset.disjoint_left]; intro E h1 h0
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h0).2
      omega
    have hunion : F.filter (fun E => (E ∩ I).card ≤ 1) =
        (F.filter (fun E => (E ∩ I).card = 1)) ∪ (F.filter (fun E => (E ∩ I).card = 0)) := by
      ext E; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro ⟨hEF, hle⟩; by_cases h0 : (E ∩ I).card = 0
        · right; exact ⟨hEF, h0⟩
        · left; exact ⟨hEF, by omega⟩
      · rintro (⟨hEF, h1⟩ | ⟨hEF, h0⟩) <;> exact ⟨hEF, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj01]
    have h0_eq : (F.filter (fun E => (E ∩ I).card = 0)).card = (slice s F ∅).card := by
      have heq : F.filter (fun E => (E ∩ I).card = 0) = slice s F ∅ := by
        ext E
        simp only [slice, Finset.mem_filter, Finset.mem_image, Finset.sdiff_empty, Finset.card_eq_zero]
        constructor
        · rintro ⟨hEF, hEI⟩; exact ⟨E, ⟨hEF, hEI⟩, rfl⟩
        · rintro ⟨G, ⟨hGF, hGI⟩, rfl⟩; exact ⟨hGF, hGI⟩
      rw [heq]
    have h1_eq : (F.filter (fun E => (E ∩ I).card = 1)).card = ∑ i ∈ I, (slice s F {i}).card := by
      have hbi : F.filter (fun E => (E ∩ I).card = 1) =
          I.biUnion (fun i => (slice s F {i}).image (insert i)) := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, slice]
        constructor
        · rintro ⟨hEF, hcard1⟩
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
          have hiI : i ∈ I := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self i)).2
          have hiE : i ∈ E := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self i)).1
          refine ⟨i, hiI, E \ {i}, ⟨E, ⟨hEF, hi⟩, rfl⟩, ?_⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hxE, _⟩)
            · exact hiE
            · exact hxE
          · intro hxE; by_cases hxi : x = i
            · left; exact hxi
            · right; exact ⟨hxE, hxi⟩
        · rintro ⟨i, hiI, B, ⟨G, ⟨hGF, hGI⟩, rfl⟩, rfl⟩
          have hiG : i ∈ G := (Finset.mem_inter.mp (hGI ▸ Finset.mem_singleton_self i)).1
          have hEeq : insert i (G \ {i}) = G := by
            ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hxG, _⟩)
              · exact hiG
              · exact hxG
            · intro hxG; by_cases hxi : x = i
              · left; exact hxi
              · right; exact ⟨hxG, hxi⟩
          rw [hEeq]
          exact ⟨hGF, by rw [hGI]; simp⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro i hiI
        apply Finset.card_image_of_injOn
        intro B1 hB1 B2 hB2 hEq
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB1) with ⟨G1, hG1, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB2) with ⟨G2, hG2, rfl⟩
        have hnot1 : i ∉ G1 \ {i} := by simp
        have hnot2 : i ∉ G2 \ {i} := by simp
        have := congrArg (fun S => S.erase i) hEq
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
      · intro i hi j hj hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro E hEi hEj
        rcases Finset.mem_image.mp hEi with ⟨B1, hB1, rfl⟩
        rcases Finset.mem_image.mp hEj with ⟨B2, hB2, hEq⟩
        rcases Finset.mem_image.mp hB1 with ⟨G1, hG1f, rfl⟩
        rcases Finset.mem_image.mp hB2 with ⟨G2, hG2f, rfl⟩
        have hG1I := (Finset.mem_filter.mp hG1f).2
        have hG2I := (Finset.mem_filter.mp hG2f).2
        have hiG1 : i ∈ G1 := (Finset.mem_inter.mp (hG1I ▸ Finset.mem_singleton_self i)).1
        have hjG2 : j ∈ G2 := (Finset.mem_inter.mp (hG2I ▸ Finset.mem_singleton_self j)).1
        have h1 : insert i (G1 \ {i}) = G1 := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h => h.elim (fun e => e ▸ hiG1) And.left, fun hx => by by_cases e : x = i <;> simp [e, hx]⟩
        have h2 : insert j (G2 \ {j}) = G2 := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h => h.elim (fun e => e ▸ hjG2) And.left, fun hx => by by_cases e : x = j <;> simp [e, hx]⟩
        rw [h1, h2] at hEq
        have hsing : ({i} : Finset ℕ) = {j} := by rw [← hG1I, ← hG2I, hEq]
        exact hij (Finset.singleton_injective hsing)
    rw [h0_eq, h1_eq]
  have hAlo_eq : (A.filter (fun E => (E ∩ I).card ≤ 1)).card = s * Nat.choose (n - s - 1) (k - 1) := by
    set J := Finset.Icc (s + 2) n
    have hbi : A.filter (fun E => (E ∩ I).card ≤ 1) =
        (Finset.Icc 1 s).biUnion (fun i => (J.powersetCard (k - 1)).image (insert i)) := by
      ext E
      simp only [A, extremalFam, Finset.mem_filter, mem_kSubsets, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨hEsub, hEc⟩, hge1⟩, hle1⟩
        have h1 : 1 * (s + 1) - 1 = s := by omega
        rw [h1] at hge1
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (E ∩ Finset.Icc 1 s).card)
        rcases Finset.mem_inter.mp hi with ⟨hiE, his⟩
        have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp his).1, by have := (Finset.mem_Icc.mp his).2; omega⟩
        have hEI_eq : E ∩ I = {i} := by
          have hsub1 : ({i} : Finset ℕ) ⊆ E ∩ I := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hiE, hiI⟩)
          exact (Finset.eq_of_subset_of_card_le hsub1 (by simpa using hle1)).symm
        refine ⟨i, his, E.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiE⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxE⟩
          have hx1n := Finset.mem_Icc.mp (hEsub hxE)
          have hxnotI : x ∉ I := by
            intro hxI
            have hxin : x ∈ E ∩ I := Finset.mem_inter.mpr ⟨hxE, hxI⟩
            rw [hEI_eq, Finset.mem_singleton] at hxin
            exact hxi hxin
          have hxgt : s + 2 ≤ x := by
            by_contra hlt
            exact hxnotI (Finset.mem_Icc.mpr ⟨hx1n.1, by omega⟩)
          exact Finset.mem_Icc.mpr ⟨hxgt, hx1n.2⟩
        · rw [Finset.card_erase_of_mem hiE, hEc]
      · rintro ⟨i, his, B, ⟨hBJ, hBc⟩, rfl⟩
        have his1 := Finset.mem_Icc.mp his
        have hinotB : i ∉ B := fun hiB => by
          have := Finset.mem_Icc.mp (hBJ hiB); omega
        have h1 : 1 * (s + 1) - 1 = s := by omega
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · exact Finset.mem_Icc.mpr ⟨his1.1, by omega⟩
          · have := Finset.mem_Icc.mp (hBJ hxB); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · rw [Finset.card_insert_of_notMem hinotB, hBc]; omega
        · rw [h1]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i B, his⟩⟩
        · have hEI : insert i B ∩ I = {i} := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hxB, hxI⟩
              · rfl
              · have := Finset.mem_Icc.mp (hBJ hxB)
                have := Finset.mem_Icc.mp hxI
                omega
            · rintro rfl
              exact ⟨Or.inl rfl, Finset.mem_Icc.mpr ⟨his1.1, by omega⟩⟩
          rw [hEI]; simp
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ i ∈ Finset.Icc 1 s, ((J.powersetCard (k - 1)).image (insert i)).card =
          Nat.choose (n - s - 1) (k - 1) := by
        intro i his
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_powersetCard, Nat.card_Icc]
          have hlen : n + 1 - (s + 2) = n - s - 1 := by omega
          rw [hlen]
        · intro B1 hB1 B2 hB2 hEq
          have hinot1 : i ∉ B1 := fun h => by
            have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB1)).1 h)
            have := Finset.mem_Icc.mp his; omega
          have hinot2 : i ∉ B2 := fun h => by
            have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB2)).1 h)
            have := Finset.mem_Icc.mp his; omega
          have := congrArg (fun S => S.erase i) hEq
          simpa [Finset.erase_insert hinot1, Finset.erase_insert hinot2] using this
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have : s + 1 - 1 = s := by omega
      rw [this]
    · intro i hi j hj hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro E hEi hEj
      rcases Finset.mem_image.mp hEi with ⟨B1, hB1, rfl⟩
      rcases Finset.mem_image.mp hEj with ⟨B2, hB2, hEq⟩
      have hi_mem : i ∈ insert j B2 := hEq ▸ Finset.mem_insert_self i B1
      rcases Finset.mem_insert.mp hi_mem with h | hiB2
      · exact hij h
      · have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hB2).1 hiB2)
        have := Finset.mem_Icc.mp hi; omega
  have hhi_card := Finset.card_le_card hhi
  omega

/-- Section 4 (line 362): For an initial family F with nu(F) ≤ s, the singleton slices F({1}), ..., F({s+1}) are nested and cross-dependent. -/
def claim_42 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ F : Finset (Finset ℕ),
    isInitial n k F → matchNum F ≤ s →
      let fam : Fin (s + 1) → Finset (Finset ℕ) := fun i => slice s F {i.1 + 1}
      isNested fam ∧ isCrossDependent fam

theorem prove_claim_42 : claim_42 := by
  intro n k s hk hs F hFinit hFnu
  dsimp only
  constructor
  · -- isNested
    intro i j hij A hAj
    by_cases hEq : i = j
    · rwa [hEq]
    · have hiltj : i.1 + 1 < j.1 + 1 := by
        have : i.1 < j.1 := lt_of_le_of_ne hij (fun h => hEq (Fin.ext h))
        omega
      rcases Finset.mem_image.mp hAj with ⟨G, hG, rfl⟩
      rcases Finset.mem_filter.mp hG with ⟨hGF, hGI⟩
      have hjG : j.1 + 1 ∈ G := (Finset.mem_inter.mp (hGI ▸ Finset.mem_singleton_self (j.1 + 1))).1
      have hiNotG : i.1 + 1 ∉ G := by
        intro hiG
        have hiI : i.1 + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hmem : i.1 + 1 ∈ G ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hiG, hiI⟩
        rw [hGI, Finset.mem_singleton] at hmem
        omega
      set G' := insert (i.1 + 1) (G.erase (j.1 + 1))
      have hG'sub : G' ⊆ Finset.Icc 1 n := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · have hjI := Finset.mem_Icc.mp ((mem_kSubsets.mp (hFinit.1 hGF)).1 hjG)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact (mem_kSubsets.mp (hFinit.1 hGF)).1 (Finset.mem_of_mem_erase hx')
      have hG'F : G' ∈ F := hFinit.2 G' G hGF hG'sub (shiftLt_of_replace hjG hiNotG hiltj)
      have hG'I : G' ∩ Finset.Icc 1 (s + 1) = {i.1 + 1} := by
        ext x
        simp only [G', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨hxj, hxG⟩, hxI⟩
          · rfl
          · have hmem : x ∈ G ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.mpr ⟨hxG, hxI⟩
            rw [hGI, Finset.mem_singleton] at hmem
            exact absurd hmem hxj
        · rintro rfl
          exact ⟨Or.inl rfl, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      refine Finset.mem_image.mpr ⟨G', Finset.mem_filter.mpr ⟨hG'F, hG'I⟩, ?_⟩
      ext x
      simp only [G', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨hxj, hxG⟩, hxi⟩
        · exact absurd rfl hxi
        · exact ⟨hxG, hxj⟩
      · rintro ⟨hxG, hxj⟩
        refine ⟨Or.inr ⟨hxj, hxG⟩, ?_⟩
        rintro rfl
        exact hiNotG hxG
  · -- isCrossDependent
    rintro ⟨G, hGmem, hGdisj⟩
    have hH : ∀ i : Fin (s + 1), insert (i.1 + 1) (G i) ∈ F ∧
        (insert (i.1 + 1) (G i)) ∩ Finset.Icc 1 (s + 1) = {i.1 + 1} := by
      intro i
      rcases Finset.mem_image.mp (hGmem i) with ⟨E, hE, hGE⟩
      rcases Finset.mem_filter.mp hE with ⟨hEF, hEI⟩
      have hiE : i.1 + 1 ∈ E := (Finset.mem_inter.mp (hEI ▸ Finset.mem_singleton_self (i.1 + 1))).1
      have hEeq : insert (i.1 + 1) (G i) = E := by
        rw [← hGE]
        ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun e => e ▸ hiE) And.left, fun hx => by by_cases e : x = i.1 + 1 <;> simp [e, hx]⟩
      rw [hEeq]
      exact ⟨hEF, hEI⟩
    set H : Fin (s + 1) → Finset ℕ := fun i => insert (i.1 + 1) (G i)
    have hHdisj : ∀ i j : Fin (s + 1), i ≠ j → Disjoint (H i) (H j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rcases Finset.mem_insert.mp hxi with rfl | hxiG
      · rcases Finset.mem_insert.mp hxj with h | hxjG
        · exact hij (Fin.ext (by omega))
        · have hmem : i.1 + 1 ∈ H j ∩ Finset.Icc 1 (s + 1) :=
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hxjG, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          rw [(hH j).2, Finset.mem_singleton] at hmem
          exact hij (Fin.ext (by omega))
      · rcases Finset.mem_insert.mp hxj with h | hxjG
        · have hmem : j.1 + 1 ∈ H i ∩ Finset.Icc 1 (s + 1) :=
            Finset.mem_inter.mpr ⟨h ▸ Finset.mem_insert_of_mem hxiG, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          rw [(hH i).2, Finset.mem_singleton] at hmem
          exact hij (Fin.ext (by omega))
        · exact Finset.disjoint_left.mp (hGdisj i j hij) hxiG hxjG
    set M := Finset.univ.image H
    have hMmatch : isMatching F M := by
      refine ⟨?_, ?_⟩
      · intro X hX; rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩; exact (hH i).1
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨j, _, rfl⟩
        exact hHdisj i j (fun h => hXY (by rw [h]))
    have hMcard : M.card = s + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hHdisj i j hne) (Finset.mem_insert_self _ _) (hEq ▸ Finset.mem_insert_self _ _)
    have := card_le_matchNum hMmatch
    omega

/-- Section 4 (lines 370-371): In the setting of Lemma 16, inequality (20) implies inequality (19). -/
def claim_43 : Prop :=
  let c : ℝ := 1666 / 1000
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ n k s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → s₀ ≤ s →
    n = Nat.floor ((s : ℝ) + (c + ε) * (s : ℝ) * ((k : ℝ) - 1)) →
    ∀ F : Finset (Finset ℕ), isInitial n k F → matchNum F ≤ s →
    ∀ (q' lam β : ℝ), 0 < lam → 0 < β →
      q' * ((shadow k (slice s F ∅)).card : ℝ) = ((slice s F ∅).card : ℝ) →
      ((shadow k (slice s F ∅)).card : ℝ) = lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) →
      ((slice s F ∅).card : ℝ) = β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) →
      β ≤ ((c - 1) * (k : ℝ)) / (c ^ 2 * ((k : ℝ) - 1)) - ε →
      lam ≤ ((s : ℝ) * (c - 1)) / (q' * c)

theorem prove_claim_43 : claim_43 := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro n k s hn hk hs hnk _ hnfl F _ _ q' lam β hlam hβ hq' hsh hfl hcond2
  set c : ℝ := 1666 / 1000
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hfls : n = s := by
      rw [hnfl]
      simp
    omega
  have hns_sum : k + s + 1 ≤ n := by nlinarith
  have hns_ge : k ≤ n - s - 1 := by omega
  have hcho_pos : 0 < Nat.choose (n - s - 1) (k - 1) := Nat.choose_pos (by omega)
  have hchoR_pos : (0 : ℝ) < ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) := by exact_mod_cast hcho_pos
  have hchoK_pos : (0 : ℝ) < ((Nat.choose (n - s - 1) k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hns_ge
  have hq'_pos : 0 < q' := by
    have h1 : q' * (lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ)) =
        β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) := by rw [← hsh, hq', hfl]
    have h2 : 0 < lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) := mul_pos hlam hchoR_pos
    have h3 : 0 < β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) := mul_pos hβ hchoK_pos
    nlinarith
  have hcho_rel : ((Nat.choose (n - s - 1) k : ℕ) : ℝ) * (k : ℝ) =
      ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) * ((n - s - k : ℕ) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq (n - s - 1) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hsub : n - s - 1 - (k - 1) = n - s - k := by omega
    rw [hk1, hsub] at hnat
    exact_mod_cast hnat
  have hrel : q' * lam * (k : ℝ) = β * ((n - s - k : ℕ) : ℝ) := by
    have h1 : q' * lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) =
        β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) := by
      have : q' * (lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ)) =
          β * ((Nat.choose (n - s - 1) k : ℕ) : ℝ) := by rw [← hsh, hq', hfl]
      linarith
    have h2 : q' * lam * (k : ℝ) * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) =
        β * ((n - s - k : ℕ) : ℝ) * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) := by
      calc q' * lam * (k : ℝ) * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ)
          = (q' * lam * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ)) * (k : ℝ) := by ring
        _ = β * (((Nat.choose (n - s - 1) k : ℕ) : ℝ) * (k : ℝ)) := by rw [h1]; ring
        _ = β * (((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) * ((n - s - k : ℕ) : ℝ)) := by rw [hcho_rel]
        _ = β * ((n - s - k : ℕ) : ℝ) * ((Nat.choose (n - s - 1) (k - 1) : ℕ) : ℝ) := by ring
    exact mul_right_cancel₀ (ne_of_gt hchoR_pos) h2
  have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hc_pos : (0 : ℝ) < c := by norm_num [c]
  have hn_le : (n : ℝ) ≤ (s : ℝ) + (c + ε) * (s : ℝ) * ((k : ℝ) - 1) := by
    rw [hnfl]
    have hnn : 0 ≤ (s : ℝ) + (c + ε) * (s : ℝ) * ((k : ℝ) - 1) := by positivity
    exact Nat.floor_le hnn
  have hnsk_le : ((n - s - k : ℕ) : ℝ) ≤ (c + ε) * (s : ℝ) * ((k : ℝ) - 1) := by
    have hcast : ((n - s - k : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n - s), Nat.cast_sub (by omega : s ≤ n)]
    linarith
  change β ≤ ((c - 1) * (k : ℝ)) / (c ^ 2 * ((k : ℝ) - 1)) - ε at hcond2
  change lam ≤ ((s : ℝ) * (c - 1)) / (q' * c)
  rw [le_div_iff₀ (mul_pos hq'_pos hc_pos)]
  have hstep1 : q' * lam * (k : ℝ) ≤ β * ((c + ε) * (s : ℝ) * ((k : ℝ) - 1)) := by
    rw [hrel]
    exact mul_le_mul_of_nonneg_left hnsk_le (le_of_lt hβ)
  have hcond2' : β * (c ^ 2 * ((k : ℝ) - 1)) ≤ (c - 1) * (k : ℝ) - ε * (c ^ 2 * ((k : ℝ) - 1)) := by
    have hpos : 0 < c ^ 2 * ((k : ℝ) - 1) := mul_pos (sq_pos_of_pos hc_pos) hk1_pos
    have hmul := mul_le_mul_of_nonneg_right hcond2 (le_of_lt hpos)
    have hsimp : (((c - 1) * (k : ℝ)) / (c ^ 2 * ((k : ℝ) - 1)) - ε) * (c ^ 2 * ((k : ℝ) - 1)) =
        (c - 1) * (k : ℝ) - ε * (c ^ 2 * ((k : ℝ) - 1)) := by
      field_simp [ne_of_gt hpos]
    rwa [hsimp] at hmul
  have hstep2 : β * (c + ε) * ((k : ℝ) - 1) * c ≤ (c - 1) * (k : ℝ) := by
    have hpos : 0 < c + ε := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcond2' (le_of_lt hpos)
    have hbrack : (c - 1) * (k : ℝ) ≤ (c ^ 2 * ((k : ℝ) - 1)) * (c + ε) := by
      have hcval : c = 1666 / 1000 := rfl
      rw [hcval]
      have h1 : (1666 / 1000 : ℝ) ^ 2 * ((k : ℝ) - 1) * (1666 / 1000) ≤
          (1666 / 1000 : ℝ) ^ 2 * ((k : ℝ) - 1) * (1666 / 1000 + ε) := by nlinarith
      linarith
    have halg : (c - 1) * (k : ℝ) * (c + ε) - ε * (c ^ 2 * ((k : ℝ) - 1)) * (c + ε) ≤
        (c - 1) * (k : ℝ) * c := by
      have hmulε := mul_le_mul_of_nonneg_left hbrack (le_of_lt hε)
      linarith
    have htot : β * (c ^ 2 * ((k : ℝ) - 1)) * (c + ε) ≤ (c - 1) * (k : ℝ) * c := by
      linarith [hmul, halg]
    have hdiv : (β * (c + ε) * ((k : ℝ) - 1) * c) * c ≤ ((c - 1) * (k : ℝ)) * c := by linarith
    exact le_of_mul_le_mul_right hdiv hc_pos
  have hstep3 : q' * lam * (k : ℝ) * c ≤ (s : ℝ) * (c - 1) * (k : ℝ) := by
    calc q' * lam * (k : ℝ) * c
        ≤ β * ((c + ε) * (s : ℝ) * ((k : ℝ) - 1)) * c := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hc_pos)
      _ = (s : ℝ) * (β * (c + ε) * ((k : ℝ) - 1) * c) := by ring
      _ ≤ (s : ℝ) * ((c - 1) * (k : ℝ)) := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hs_pos)
      _ = (s : ℝ) * (c - 1) * (k : ℝ) := by ring
  exact le_of_mul_le_mul_right (show (lam * (q' * c)) * (k : ℝ) ≤ ((s : ℝ) * (c - 1)) * (k : ℝ) by linarith) hk_pos

/-- Section 5.1 (line 506): The fractional matching number dominates the integral matching number, nu*(F) ≥ nu(F). -/
def claim_44 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ F : Finset (Finset ℕ), F ⊆ kSubsets n k →
    (matchNum F : ℝ) ≤ fracMatchNum n F

theorem prove_claim_44 : claim_44 := by
  intro n k hk F hFsub
  set Ms := F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hne : Ms.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset F), fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  obtain ⟨M, hMmem, hMcard⟩ := Finset.exists_mem_eq_sup Ms hne Finset.card
  rcases Finset.mem_filter.mp hMmem with ⟨hMpow, hMdisj⟩
  have hMsub : M ⊆ F := Finset.mem_powerset.mp hMpow
  change ((Ms.sup Finset.card : ℕ) : ℝ) ≤ fracMatchNum n F
  rw [hMcard]
  let w : Finset ℕ → ℝ := fun A => if A ∈ M then 1 else 0
  have hw : isFracMatching n F w := by
    refine ⟨?_, ?_, ?_⟩
    · intro A _; dsimp only [w]; split_ifs <;> norm_num
    · intro A hAF; dsimp only [w]; rw [if_neg (fun h => hAF (hMsub h))]
    · intro i _
      have hcard_le : (M.filter (fun A => i ∈ A)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro A hA B hB
        rcases Finset.mem_filter.mp hA with ⟨hAM, hiA⟩
        rcases Finset.mem_filter.mp hB with ⟨hBM, hiB⟩
        by_contra hAB
        exact Finset.disjoint_left.mp (hMdisj A hAM B hBM hAB) hiA hiB
      have hsum_eq : ∑ A ∈ F.filter (fun A => i ∈ A), w A = ((M.filter (fun A => i ∈ A)).card : ℝ) := by
        dsimp only [w]
        rw [Finset.sum_boole]
        congr 2
        ext A
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hiA⟩, hAM⟩ => ⟨hAM, hiA⟩, fun ⟨hAM, hiA⟩ => ⟨⟨hMsub hAM, hiA⟩, hAM⟩⟩
      rw [hsum_eq]
      exact_mod_cast hcard_le
  have hsum : ∑ A ∈ F, w A = (M.card : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_boole]
    congr 2
    ext A
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hAM => ⟨hMsub hAM, hAM⟩⟩
  rw [← hsum]
  exact sum_le_fracMatchNum hw

/-- Section 5.2 (line 533): Substituting d = 0 in m_d(n,k,s) and m_d*(n,k,s) recovers m(n,k,s) and m*(n,k,s). -/
def claim_45 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    diracMax n k 0 s = emcMax n k s ∧ diracFracMax n k 0 s = emcFracMax n k s

theorem prove_claim_45 : claim_45 := by
  intro n k s hk hs hnk
  have hmin0 : ∀ F : Finset (Finset ℕ), minDeg n 0 F = F.card := by
    intro F
    unfold minDeg
    have hks0 : kSubsets n 0 = {∅} := by
      ext S
      simp only [mem_kSubsets, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨And.right, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩
    have hne : (kSubsets n 0).Nonempty := by rw [hks0]; exact ⟨∅, Finset.mem_singleton_self ∅⟩
    rw [dif_pos hne]
    simp only [hks0, Finset.inf'_singleton, Finset.empty_subset, Finset.filter_true]
  constructor
  · unfold diracMax emcMax
    have hfilt : (kSubsets n k).powerset.filter (fun F => matchNum F < s + 1) =
        (kSubsets n k).powerset.filter (fun F => matchNum F ≤ s) := by
      ext F; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hfilt]
    exact Finset.sup_congr rfl (fun F _ => hmin0 F)
  · unfold diracFracMax diracFracMaxR emcFracMax emcFracMaxR
    exact Finset.sup_congr rfl (fun F _ => hmin0 F)

/-- Section 5.1 (line 526): Lower bounds from A and A_k hold for both fractional and integral EMC, and m*(n,k,s) ≤ m(n,k,s). -/
def claim_46 : Prop :=
  ∀ n k s : ℕ, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
    max (Nat.choose n k - Nat.choose (n - s) k) (Nat.choose (k * (s + 1) - 1) k) ≤ emcFracMax n k s ∧
    emcFracMax n k s ≤ emcMax n k s

theorem prove_claim_46 : claim_46 := by
  intro n k s hk hs hnk
  have h25 := prove_claim_25 n k s hk hs hnk
  constructor
  · apply max_le
    · rw [← h25.2.1]
      set A1 := extremalFam n k s 1
      have hA1sub : A1 ⊆ kSubsets n k := Finset.filter_subset _ _
      have hA1nu : fracMatchNum n A1 < (s : ℝ) + 1 := by
        have hle := fracMatchNum_le_of_cover (n := n) (F := A1)
          (fun A hA => (mem_kSubsets.mp (hA1sub hA)).1)
          (y := fun i => if i ≤ s then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num)
          (fun A hA => by
            have hge := (Finset.mem_filter.mp hA).2
            have h1 : 1 * (s + 1) - 1 = s := by omega
            rw [h1] at hge
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ Finset.Icc 1 s).card)
            rcases Finset.mem_inter.mp hx with ⟨hxA, hxs⟩
            have hxs' := (Finset.mem_Icc.mp hxs).2
            calc (1 : ℝ) = (if x ≤ s then (1 : ℝ) else 0) := by rw [if_pos hxs']
              _ ≤ ∑ i ∈ A, (if i ≤ s then (1 : ℝ) else 0) :=
                Finset.single_le_sum (f := fun i => if i ≤ s then (1 : ℝ) else 0)
                  (fun i _ => by split_ifs <;> norm_num) hxA)
        have hsum : ∑ i ∈ Finset.Icc 1 n, (if i ≤ s then (1 : ℝ) else 0) = (s : ℝ) := by
          have hsn : s ≤ n := by nlinarith
          rw [Finset.sum_boole]
          have hfilt : (Finset.Icc 1 n).filter (fun i => i ≤ s) = Finset.Icc 1 s := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfilt, Nat.card_Icc]
          have : s + 1 - 1 = s := by omega
          rw [this]
        linarith
      exact card_le_emcFracMaxR hA1sub hA1nu
    · rw [← h25.2.2.2]
      set Ak := extremalFam n k s k
      have hAksub : Ak ⊆ kSubsets n k := Finset.filter_subset _ _
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hAknu : fracMatchNum n Ak < (s : ℝ) + 1 := by
        set m := k * (s + 1) - 1
        have hks1 : 2 ≤ k * (s + 1) := by nlinarith
        have hmn : m ≤ n := by dsimp only [m]; omega
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hle := fracMatchNum_le_of_cover (n := n) (F := Ak)
          (fun A hA => (mem_kSubsets.mp (hAksub hA)).1)
          (y := fun i => if i ≤ m then (1 : ℝ) / (k : ℝ) else 0)
          (fun i _ => by split_ifs; exact div_nonneg (by norm_num) (le_of_lt hk_pos); norm_num)
          (fun A hA => by
            have hge := (Finset.mem_filter.mp hA).2
            have hAc := (mem_kSubsets.mp (hAksub hA)).2
            have hsub_m : A ∩ Finset.Icc 1 m = A :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hAc]; exact hge)
            have hall : ∀ i ∈ A, i ≤ m := fun i hi =>
              (Finset.mem_Icc.mp (Finset.mem_inter.mp (hsub_m.symm ▸ hi)).2).2
            have hsumA : ∑ i ∈ A, (if i ≤ m then (1 : ℝ) / (k : ℝ) else 0) = 1 := by
              rw [Finset.sum_congr rfl (fun i hi => if_pos (hall i hi)), Finset.sum_const, hAc, nsmul_eq_mul]
              field_simp [ne_of_gt hk_pos]
            linarith)
        have hsum : ∑ i ∈ Finset.Icc 1 n, (if i ≤ m then (1 : ℝ) / (k : ℝ) else 0) = (m : ℝ) / (k : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 n).filter (fun i => i ≤ m) = Finset.Icc 1 m := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : m + 1 - 1 = m := by omega
          rw [this]; ring
        have hmlt : (m : ℝ) / (k : ℝ) < (s : ℝ) + 1 := by
          rw [div_lt_iff₀ hk_pos]
          have hm_cast : (m : ℝ) = (k : ℝ) * ((s : ℝ) + 1) - 1 := by
            have hge1 : 1 ≤ k * (s + 1) := by nlinarith
            dsimp only [m]
            rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          linarith
        linarith
      exact card_le_emcFracMaxR hAksub hAknu
  · unfold emcFracMax emcFracMaxR
    rw [Finset.sup_le_iff]
    intro F hFmem
    rcases Finset.mem_filter.mp hFmem with ⟨hFpow, hFnu⟩
    have hFsub : F ⊆ kSubsets n k := Finset.mem_powerset.mp hFpow
    have h44 := prove_claim_44 n k hk F hFsub
    have hlt : (matchNum F : ℝ) < (s : ℝ) + 1 := lt_of_le_of_lt h44 hFnu
    have hlt_nat : matchNum F < s + 1 := by exact_mod_cast hlt
    exact card_le_emcMax hFsub hlt_nat

/-- Asymptotic fractional Dirac threshold for perfect matchings: limsup_{n→∞, k∣n} m_d^*(n, k) / C(n-d, k-d). -/
noncomputable def diracPerfFracLimsup (k d : ℕ) : ℝ :=
  Filter.limsup
    (fun s : ℕ =>
      (diracFracMax (k * s) k d (s - 1) : ℝ) / ((Nat.choose (k * s - d) (k - d) : ℕ) : ℝ))
    Filter.atTop

/-- Asymptotic integral Dirac threshold for perfect matchings: limsup_{n→∞, k∣n} m_d(n, k) / C(n-d, k-d). -/
noncomputable def diracPerfLimsup (k d : ℕ) : ℝ :=
  Filter.limsup
    (fun s : ℕ =>
      (diracMax (k * s) k d (s - 1) : ℝ) / ((Nat.choose (k * s - d) (k - d) : ℕ) : ℝ))
    Filter.atTop

/-- Proposition 25: Fractional and integral perfect-matching Dirac threshold bounds for 1 < γ ≤ 5/3 and d ≥ 3k/8. -/
def claim_47 : Prop :=
  (∀ (k d : ℕ) (γ : ℝ), 1 ≤ k → d ≤ k - 1 → 1 < γ → γ ≤ 5 / 3 →
    ((γ - 1) / γ) * ((k : ℝ) - 1) < (d : ℝ) →
      diracPerfFracLimsup k d ≤
        1 - ((γ - 1) / 2) * ((5 * (k : ℝ) - 2) / (γ * (k : ℝ) - (γ - 1))) *
          (1 - 1 / (k : ℝ)) ^ (k - d) ∧
      (1 / 2 ≤ ((γ - 1) / 2) * ((5 * (k : ℝ) - 2) / (γ * (k : ℝ) - (γ - 1))) *
          (1 - 1 / (k : ℝ)) ^ (k - d) →
        diracPerfLimsup k d = 1 / 2)) ∧
  (∀ (k d : ℕ), 1 ≤ k → d ≤ k - 1 → (3 : ℝ) * (k : ℝ) / 8 ≤ (d : ℝ) →
    diracPerfLimsup k d = 1 / 2)

/-- Proof of Proposition 25 (line 576): C(n-s-d, k-d) / C(n-d, k-d) → (1 - 1/k)^{k-d} as n = sk → ∞. -/
def claim_48 : Prop :=
  ∀ (k d : ℕ), 1 ≤ k → d ≤ k - 1 →
    Filter.Tendsto
      (fun s : ℕ =>
        ((Nat.choose (k * s - s - d) (k - d) : ℕ) : ℝ) /
          ((Nat.choose (k * s - d) (k - d) : ℕ) : ℝ))
      Filter.atTop (nhds ((1 - 1 / (k : ℝ)) ^ (k - d)))

private lemma descFactorial_cast_real (a r : ℕ) (hr : r ≤ a) :
    ((Nat.descFactorial a r : ℕ) : ℝ) = ∏ j ∈ Finset.range r, ((a : ℝ) - (j : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega), mul_comm]
    congr 1
    exact Nat.cast_sub (by omega)

theorem prove_claim_48 : claim_48 := by
  intro k d hk hd
  by_cases hk1 : k = 1
  · subst hk1
    have hd0 : d = 0 := by omega
    subst hd0
    have hfun : (fun s : ℕ =>
        ((Nat.choose (1 * s - s - 0) (1 - 0) : ℕ) : ℝ) /
          ((Nat.choose (1 * s - 0) (1 - 0) : ℕ) : ℝ)) = fun _ => 0 := by
      ext s
      simp
    rw [hfun]
    have hrhs : (1 - 1 / ((1 : ℕ) : ℝ)) ^ (1 - 0) = 0 := by norm_num
    rw [hrhs]
    exact tendsto_const_nhds
  · have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlim_factor : ∀ j ∈ Finset.range (k - d),
        Filter.Tendsto
          (fun s : ℕ => (((k * s - s - d : ℕ) : ℝ) - (j : ℝ)) / (((k * s - d : ℕ) : ℝ) - (j : ℝ)))
          Filter.atTop (nhds (1 - 1 / (k : ℝ))) := by
      intro j hj
      have hterm : Filter.Tendsto
          (fun s : ℕ => (((k : ℝ) - 1) - ((d : ℝ) + (j : ℝ)) / (s : ℝ)) /
            ((k : ℝ) - ((d : ℝ) + (j : ℝ)) / (s : ℝ)))
          Filter.atTop (nhds ((((k : ℝ) - 1) - 0) / ((k : ℝ) - 0))) := by
        have hzero : Filter.Tendsto (fun s : ℕ => ((d : ℝ) + (j : ℝ)) / (s : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine Filter.Tendsto.div ?_ ?_ (by linarith)
        · exact tendsto_const_nhds.sub hzero
        · exact tendsto_const_nhds.sub hzero
      have hval : (((k : ℝ) - 1) - 0) / ((k : ℝ) - 0) = 1 - 1 / (k : ℝ) := by
        field_simp [ne_of_gt hk_pos]
        ring
      rw [hval] at hterm
      refine hterm.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 2)] with s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
      have h2s : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk2
      have h2k : 2 * k ≤ k * s := by
        have := Nat.mul_le_mul_left k (show 2 ≤ s by omega)
        linarith
      have hks_sub : s ≤ k * s := by omega
      have h1 : d ≤ k * s - s := by omega
      have h2 : d ≤ k * s := by omega
      have hc1 : ((k * s - s - d : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) - (s : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub h1, Nat.cast_sub hks_sub, Nat.cast_mul]
      have hc2 : ((k * s - d : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub h2, Nat.cast_mul]
      rw [hc1, hc2]
      have hjlt : j < k - d := Finset.mem_range.mp hj
      have hle : (d : ℝ) + (j : ℝ) < (k : ℝ) := by exact_mod_cast (show d + j < k by omega)
      have hks_r : 2 * (k : ℝ) ≤ (k : ℝ) * (s : ℝ) := by exact_mod_cast h2k
      have hden_ne : (k : ℝ) * (s : ℝ) - (d : ℝ) - (j : ℝ) ≠ 0 := by linarith
      have hden2_ne : (k : ℝ) - ((d : ℝ) + (j : ℝ)) / (s : ℝ) ≠ 0 := by
        intro h0
        have hmul := congrArg (· * (s : ℝ)) h0
        simp only [zero_mul] at hmul
        have : (k : ℝ) * (s : ℝ) - ((d : ℝ) + (j : ℝ)) = 0 := by
          calc (k : ℝ) * (s : ℝ) - ((d : ℝ) + (j : ℝ))
              = ((k : ℝ) - ((d : ℝ) + (j : ℝ)) / (s : ℝ)) * (s : ℝ) := by field_simp [hs_ne]
            _ = 0 := hmul
        linarith
      rw [div_eq_div_iff hden2_ne hden_ne]
      field_simp [hs_ne]
      ring
    have hprod_aux : ∀ (t : Finset ℕ), t ⊆ Finset.range (k - d) →
        Filter.Tendsto
          (fun s : ℕ => ∏ j ∈ t,
            ((((k * s - s - d : ℕ) : ℝ) - (j : ℝ)) / (((k * s - d : ℕ) : ℝ) - (j : ℝ))))
          Filter.atTop (nhds (∏ _j ∈ t, (1 - 1 / (k : ℝ)))) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty]
        exact tendsto_const_nhds
      | @insert a t ha ih =>
        intro hsub
        have ha_mem : a ∈ Finset.range (k - d) := hsub (Finset.mem_insert_self a t)
        have ht_sub : t ⊆ Finset.range (k - d) := Finset.Subset.trans (Finset.subset_insert a t) hsub
        simp only [Finset.prod_insert ha]
        exact (hlim_factor a ha_mem).mul (ih ht_sub)
    have hprod := hprod_aux (Finset.range (k - d)) (Finset.Subset.refl _)
    rw [Finset.prod_const, Finset.card_range] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with s hs
    have h2s : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk2
    have h2k : 2 * k ≤ k * s := by
      have := Nat.mul_le_mul_left k (show 2 ≤ s by omega)
      linarith
    have hnum_ge : k - d ≤ k * s - s - d := by
      have hsub : (k - 1) * s = k * s - s := by
        rw [Nat.sub_mul, one_mul]
      have hge1 : (k - 1) * 2 ≤ (k - 1) * s := Nat.mul_le_mul_left (k - 1) (by omega)
      omega
    have hden_ge : k - d ≤ k * s - d := by omega
    have hfac_ne : (((k - d).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k - d)
    have hchoose_num : ((Nat.choose (k * s - s - d) (k - d) : ℕ) : ℝ) =
        ((Nat.descFactorial (k * s - s - d) (k - d) : ℕ) : ℝ) / (((k - d).factorial : ℕ) : ℝ) := by
      rw [eq_div_iff hfac_ne, mul_comm]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (k * s - s - d) (k - d)).symm
    have hchoose_den : ((Nat.choose (k * s - d) (k - d) : ℕ) : ℝ) =
        ((Nat.descFactorial (k * s - d) (k - d) : ℕ) : ℝ) / (((k - d).factorial : ℕ) : ℝ) := by
      rw [eq_div_iff hfac_ne, mul_comm]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (k * s - d) (k - d)).symm
    rw [hchoose_num, hchoose_den, div_div_div_cancel_right₀ hfac_ne,
      descFactorial_cast_real _ _ hnum_ge, descFactorial_cast_real _ _ hden_ge,
      Finset.prod_div_distrib]

-- ==================== REFUTATION OF CLAIM 19 (COROLLARY 23 AS PRINTED) ====================

lemma fracMatchNum_le_div_k {n k : ℕ} (hk : 1 ≤ k) (F : Finset (Finset ℕ))
    (hF : F ⊆ kSubsets n k) :
    fracMatchNum n F ≤ (n : ℝ) / (k : ℝ) := by
  unfold fracMatchNum
  have hne : ({t : ℝ | ∃ w, isFracMatching n F w ∧ t = ∑ A ∈ F, w A}).Nonempty := by
    refine ⟨0, fun _ => 0, ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, ?_⟩, by simp⟩
    intro i _
    simp
  refine csSup_le hne ?_
  rintro t ⟨w, hw, rfl⟩
  have hdouble :
      (k : ℝ) * (∑ A ∈ F, w A) =
        ∑ i ∈ Finset.Icc 1 n, ∑ A ∈ F.filter (fun A => i ∈ A), w A := by
    rw [Finset.mul_sum]
    have h1 :
        ∑ A ∈ F, (k : ℝ) * w A =
          ∑ A ∈ F, ∑ _i ∈ (Finset.Icc 1 n).filter (fun i => i ∈ A), w A := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hAk := Finset.mem_powersetCard.mp (hF hA)
      have hfilt : (Finset.Icc 1 n).filter (fun i => i ∈ A) = A := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hi => ⟨hAk.1 hi, hi⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, hAk.2]
    rw [h1]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 n, ∑ A ∈ F.filter (fun A => i ∈ A), w A ≤ (n : ℝ) := by
    calc
      ∑ i ∈ Finset.Icc 1 n, ∑ A ∈ F.filter (fun A => i ∈ A), w A
          ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun i hi => hw.2.2 i hi
      _ = (n : ℝ) := by simp [Nat.card_Icc]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [le_div_iff₀ hkpos]
  linarith

lemma minDeg_complete_pairs {n : ℕ} (hn : 1 ≤ n) :
    minDeg n 1 (kSubsets n 2) = n - 1 := by
  unfold minDeg
  have hne : (kSubsets n 1).Nonempty := by
    refine ⟨{1}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_singleton 1⟩⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [dif_pos hne]
  have hconst : ∀ S ∈ kSubsets n 1, ((kSubsets n 2).filter (fun A => S ⊆ A)).card = n - 1 := by
    intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    rcases Finset.card_eq_one.mp hScard with ⟨x, rfl⟩
    have hx : x ∈ Finset.Icc 1 n := hSsub (Finset.mem_singleton_self x)
    have hne_er : ∀ A ∈ (kSubsets n 2).filter (fun A => ({x} : Finset ℕ) ⊆ A), (A.erase x).Nonempty := by
      intro A hA
      have hA2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hxA : x ∈ A := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hA).2
      have hcard : (A.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hxA, hA2]
      exact Finset.card_pos.mp (by omega)
    have hbij :
        ((kSubsets n 2).filter (fun A => ({x} : Finset ℕ) ⊆ A)).card =
          ((Finset.Icc 1 n).erase x).card := by
      refine Finset.card_bij (fun A hA => (A.erase x).min' (hne_er A hA)) ?_ ?_ ?_
      · intro A hA
        have hAsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
        have hmem := Finset.min'_mem (A.erase x) (hne_er A hA)
        have hpair := Finset.mem_erase.mp hmem
        exact Finset.mem_erase.mpr ⟨hpair.1, hAsub hpair.2⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        have hA₁card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁).1).2
        have hA₂card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂).1).2
        have hx₁ : x ∈ A₁ := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hA₁).2
        have hx₂ : x ∈ A₂ := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hA₂).2
        have hc₁ : (A₁.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx₁, hA₁card]
        have hc₂ : (A₂.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx₂, hA₂card]
        rcases Finset.card_eq_one.mp hc₁ with ⟨y₁, hy₁⟩
        rcases Finset.card_eq_one.mp hc₂ with ⟨y₂, hy₂⟩
        have hy_eq : y₁ = y₂ := by
          have h1 : (A₁.erase x).min' (hne_er A₁ hA₁) = y₁ := by simp [hy₁]
          have h2 : (A₂.erase x).min' (hne_er A₂ hA₂) = y₂ := by simp [hy₂]
          rw [← h1, ← h2, heq]
        have hA₁eq : A₁ = insert x (A₁.erase x) := (Finset.insert_erase hx₁).symm
        have hA₂eq : A₂ = insert x (A₂.erase x) := (Finset.insert_erase hx₂).symm
        rw [hA₁eq, hA₂eq, hy₁, hy₂, hy_eq]
      · intro y hy
        have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyIcc : y ∈ Finset.Icc 1 n := (Finset.mem_erase.mp hy).2
        refine ⟨{x, y}, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx
            · rw [Finset.mem_singleton.mp hz']; exact hyIcc
          · rw [Finset.card_pair (Ne.symm hyne)]
          · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y})
        · have herase : ({x, y} : Finset ℕ).erase x = {y} := by
            ext z
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzx, rfl | rfl⟩
              · exact absurd rfl hzx
              · rfl
            · rintro rfl
              exact ⟨hyne, Or.inr rfl⟩
          simp [herase]
    rw [hbij, Finset.card_erase_of_mem hx, Nat.card_Icc]
    omega
  refine le_antisymm ?_ ?_
  · have ⟨S, hS⟩ := hne
    calc
      (kSubsets n 1).inf' hne (fun S => ((kSubsets n 2).filter (fun A => S ⊆ A)).card)
          ≤ ((kSubsets n 2).filter (fun A => S ⊆ A)).card := Finset.inf'_le _ hS
      _ = n - 1 := hconst S hS
  · exact Finset.le_inf' hne _ fun S hS => le_of_eq (hconst S hS).symm

theorem refute_claim_19 : ¬ claim_19 := by
  intro ⟨s₀, hs⟩
  let s : ℕ := max s₀ 2
  have hs0 : s₀ ≤ s := le_max_left _ _
  have hs2 : 2 ≤ s := le_max_right _ _
  have h1 : 1 ≤ 2 * s := by omega
  have h2 : 1 ≤ 2 := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : 1 ≤ 1 := le_rfl
  have h5 : 1 ≤ 2 - 1 := by omega
  have h6 : (s : ℝ) ≤ ((2 * s : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h7 :
      ((5 : ℝ) / 3) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * (s : ℝ) - ((2 : ℝ) / 3) * (s : ℝ) ≤
        ((2 * s : ℕ) : ℝ) - ((1 : ℕ) : ℝ) := by
    have hsr : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    push_cast
    linarith
  have heq := hs (2 * s) 2 s 1 h1 h2 h3 hs0 h4 h5 h6 h7
  have hfrac : fracMatchNum (2 * s) (kSubsets (2 * s) 2) < (s : ℝ) + 1 := by
    have hle := fracMatchNum_le_div_k (n := 2 * s) (k := 2) (by omega)
      (kSubsets (2 * s) 2) (Finset.Subset.refl _)
    have hdiv : ((2 * s : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (s : ℝ) := by
      push_cast
      ring
    linarith
  have hge : minDeg (2 * s) 1 (kSubsets (2 * s) 2) ≤ diracFracMax (2 * s) 2 1 s := by
    unfold diracFracMax diracFracMaxR
    refine Finset.le_sup (f := minDeg (2 * s) 1) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hfrac⟩
  rw [minDeg_complete_pairs h1] at hge
  have hrhs : Nat.choose (2 * s - 1) (2 - 1) - Nat.choose (2 * s - s - 1) (2 - 1) = s := by
    have hsub : 2 * s - s - 1 = s - 1 := by omega
    rw [show 2 - 1 = 1 by rfl, hsub, Nat.choose_one_right, Nat.choose_one_right]
    omega
  omega

-- ==================== CLAIM 49 (CLAIM 28, SECTION 7) AND REFUTATION ====================

/-- Minimum d-degree of a family F on a ground vertex set R. -/
noncomputable def minDegOn (R : Finset ℕ) (d : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  if h : (R.powersetCard d).Nonempty then
    (R.powersetCard d).inf' h (fun S => (F.filter (fun A => S ⊆ A)).card)
  else 0

/-- Claim 28 (Section 7, Alon et al.): Random subset decomposition in the setting of Theorem 22
    (1 ≤ k, 0 ≤ d ≤ k - 1, 0 ≤ x < 1/k). -/
def claim_49 : Prop :=
  ∀ (k d : ℕ) (x : ℝ), 1 ≤ k → d ≤ k - 1 → 0 ≤ x → x < 1 / (k : ℝ) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ F : Finset (Finset ℕ), F ⊆ kSubsets n k →
          (cStar k d (x + ε) + ε) * ((Nat.choose (n - d) (k - d) : ℕ) : ℝ) < (minDeg n d F : ℝ) →
          ∃ R : Fin (Nat.floor ((n : ℝ) ^ ((11 : ℝ) / 10))) → Finset ℕ,
            (∀ i, R i ⊆ Finset.Icc 1 n) ∧
            (∀ v ∈ Finset.Icc 1 n,
              (1 - η) * (n : ℝ) ^ ((2 : ℝ) / 10) ≤
                ((Finset.univ.filter (fun i => v ∈ R i)).card : ℝ) ∧
              ((Finset.univ.filter (fun i => v ∈ R i)).card : ℝ) ≤
                (1 + η) * (n : ℝ) ^ ((2 : ℝ) / 10)) ∧
            (∀ u ∈ Finset.Icc 1 n, ∀ v ∈ Finset.Icc 1 n, u ≠ v →
              (Finset.univ.filter (fun i => u ∈ R i ∧ v ∈ R i)).card ≤ 2) ∧
            (∀ A ∈ F, (Finset.univ.filter (fun i => A ⊆ R i)).card ≤ 1) ∧
            (∀ i,
              (1 - η) * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ ((R i).card : ℝ) ∧
              ((R i).card : ℝ) ≤ (1 + η) * (n : ℝ) ^ ((1 : ℝ) / 10)) ∧
            (∀ i,
              (cStar k d (x + ε) + ε / 2) *
                  ((Nat.choose ((R i).card - d) (k - d) : ℕ) : ℝ) ≤
                (minDegOn (R i) d (F.filter (fun A => A ⊆ R i)) : ℝ))

lemma minDeg_zero_eq_card (n : ℕ) (F : Finset (Finset ℕ)) :
    minDeg n 0 F = F.card := by
  unfold minDeg
  have hk0 : kSubsets n 0 = {∅} := by
    ext S
    simp [kSubsets, Finset.mem_powersetCard]
  have hne : (kSubsets n 0).Nonempty := by rw [hk0]; exact Finset.singleton_nonempty ∅
  rw [dif_pos hne]
  simp only [hk0, Finset.inf'_singleton, Finset.empty_subset, Finset.filter_true]

lemma card_le_fracMatchNum_k1 {n : ℕ} (F : Finset (Finset ℕ)) (hF : F ⊆ kSubsets n 1) :
    (F.card : ℝ) ≤ fracMatchNum n F := by
  unfold fracMatchNum
  let w : Finset ℕ → ℝ := fun A => if A ∈ F then 1 else 0
  have hw : isFracMatching n F w := by
    refine ⟨fun A hA => by simp [w, hA], fun A hA => by simp [w, hA], fun i _ => ?_⟩
    have hsub : F.filter (fun A => i ∈ A) ⊆ {{i}} := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAF, hiA⟩
      have hAc := (Finset.mem_powersetCard.mp (hF hAF)).2
      rcases Finset.card_eq_one.mp hAc with ⟨x, rfl⟩
      have hix : i = x := Finset.mem_singleton.mp hiA
      rw [hix]
      exact Finset.mem_singleton_self ({x} : Finset ℕ)
    have hcard : (F.filter (fun A => i ∈ A)).card ≤ 1 := by
      calc
        (F.filter (fun A => i ∈ A)).card ≤ ({{i}} : Finset (Finset ℕ)).card :=
          Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    have hsum : ∑ A ∈ F.filter (fun A => i ∈ A), w A = ((F.filter (fun A => i ∈ A)).card : ℝ) := by
      have hcongr : ∑ A ∈ F.filter (fun A => i ∈ A), w A =
          ∑ _A ∈ F.filter (fun A => i ∈ A), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        simp [w, (Finset.mem_filter.mp hA).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    exact_mod_cast hcard
  have hbdd : BddAbove {t : ℝ | ∃ w', isFracMatching n F w' ∧ t = ∑ A ∈ F, w' A} := by
    refine ⟨(F.card : ℝ), ?_⟩
    rintro t ⟨w', hw', rfl⟩
    calc
      ∑ A ∈ F, w' A ≤ ∑ _A ∈ F, (1 : ℝ) := Finset.sum_le_sum fun A hA => (hw'.1 A hA).2
      _ = (F.card : ℝ) := by simp
  have hsumw : (F.card : ℝ) = ∑ A ∈ F, w A := by
    have hcongr : ∑ A ∈ F, w A = ∑ _A ∈ F, (1 : ℝ) :=
      Finset.sum_congr rfl fun A hA => by simp [w, hA]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact le_csSup hbdd ⟨w, hw, hsumw⟩

lemma cStar_one_zero_le (y : ℝ) (hy : 0 ≤ y) : cStar 1 0 y ≤ y := by
  unfold cStar
  have hle_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (diracFracMaxR n 1 0 (y * (n : ℝ)) : ℝ) / ((Nat.choose (n - 0) (1 - 0) : ℕ) : ℝ) ≤
          y + 1 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hchoose : ((Nat.choose (n - 0) (1 - 0) : ℕ) : ℝ) = (n : ℝ) := by
      simp [Nat.choose_one_right]
    rw [hchoose, div_le_iff₀ hn_pos]
    have hdir : (diracFracMaxR n 1 0 (y * (n : ℝ)) : ℝ) ≤ y * (n : ℝ) + 1 := by
      unfold diracFracMaxR
      let Sfilt : Finset (Finset (Finset ℕ)) :=
        @Finset.filter _ (fun F => fracMatchNum n F < y * (n : ℝ) + 1) (Classical.decPred _)
          (kSubsets n 1).powerset
      change ((Sfilt.sup (minDeg n 0) : ℕ) : ℝ) ≤ y * (n : ℝ) + 1
      by_cases hemp : Sfilt.Nonempty
      · obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup Sfilt hemp (minDeg n 0)
        rw [hFmax]
        rcases Finset.mem_filter.mp hFmem with ⟨hFpow, hFlt⟩
        have hFsub : F ⊆ kSubsets n 1 := Finset.mem_powerset.mp hFpow
        rw [minDeg_zero_eq_card]
        have hle := card_le_fracMatchNum_k1 F hFsub
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty]
        simp only [Nat.bot_eq_zero, Nat.cast_zero]
        nlinarith
    calc
      (diracFracMaxR n 1 0 (y * (n : ℝ)) : ℝ) ≤ y * (n : ℝ) + 1 := hdir
      _ = (y + 1 / (n : ℝ)) * (n : ℝ) := by field_simp [ne_of_gt hn_pos]
  have htend : Filter.Tendsto (fun n : ℕ => y + 1 / (n : ℝ)) Filter.atTop (nhds y) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add hinv
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => (diracFracMaxR n 1 0 (y * (n : ℝ)) : ℝ) / ((Nat.choose (n - 0) (1 - 0) : ℕ) : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => by positivity)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ => y + 1 / (n : ℝ)) :=
    htend.isBoundedUnder_le
  calc
    Filter.limsup
        (fun n : ℕ => (diracFracMaxR n 1 0 (y * (n : ℝ)) : ℝ) / ((Nat.choose (n - 0) (1 - 0) : ℕ) : ℝ))
        Filter.atTop
        ≤ Filter.limsup (fun n : ℕ => y + 1 / (n : ℝ)) Filter.atTop :=
      Filter.limsup_le_limsup hle_ev hcobdd hbdd
    _ = y := htend.limsup_eq

theorem refute_claim_49 : ¬ claim_49 := by
  intro hclaim
  obtain ⟨ε₀, hε₀pos, hε_all⟩ := hclaim 1 0 (1 / 4) (by omega) (by omega) (by norm_num) (by norm_num)
  let ε : ℝ := min (ε₀ / 2) (1 / 4)
  have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεlt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεle : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := hε_all ε hεpos hεlt (1 / 2) (by norm_num)
  let n : ℕ := max n₀ 1024
  have hn_ge : n₀ ≤ n := le_max_left _ _
  have hn_1024 : 1024 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let F : Finset (Finset ℕ) := kSubsets n 1
  have hFcard : F.card = n := by
    simp [F, kSubsets, Finset.card_powersetCard, Nat.card_Icc, Nat.choose_one_right]
  have hcstar : cStar 1 0 (1 / 4 + ε) ≤ 1 / 4 + ε := cStar_one_zero_le (1 / 4 + ε) (by linarith)
  have hdeg :
      (cStar 1 0 (1 / 4 + ε) + ε) * ((Nat.choose (n - 0) (1 - 0) : ℕ) : ℝ) < (minDeg n 0 F : ℝ) := by
    rw [minDeg_zero_eq_card, hFcard]
    have hch : ((Nat.choose (n - 0) (1 - 0) : ℕ) : ℝ) = (n : ℝ) := by simp [Nat.choose_one_right]
    rw [hch]
    nlinarith
  obtain ⟨R, _, hRi, _, hRiii, _, _⟩ := hn₀ n hn_ge F (Finset.Subset.refl _) hdeg
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hY1 := (hRi 1 h1mem).1
  have hpow4 : (4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 10) := by
    have h1024_le : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1024
    have hpow_mono : (1024 : ℝ) ^ ((2 : ℝ) / 10) ≤ (n : ℝ) ^ ((2 : ℝ) / 10) :=
      Real.rpow_le_rpow (by norm_num) h1024_le (by norm_num)
    have h4eq : (1024 : ℝ) ^ ((2 : ℝ) / 10) = 4 := by
      have h1024_eq : (1024 : ℝ) = (4 : ℝ) ^ (5 : ℝ) := by norm_num
      rw [h1024_eq, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hcard_ge2 : (2 : ℝ) ≤ ((Finset.univ.filter (fun i => 1 ∈ R i)).card : ℝ) := by
    linarith
  have hs1mem : ({1} : Finset ℕ) ∈ F := by
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_singleton 1⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact h1mem
  have hle1 := hRiii {1} hs1mem
  have hfilt_eq :
      Finset.univ.filter (fun i => ({1} : Finset ℕ) ⊆ R i) =
        Finset.univ.filter (fun i => 1 ∈ R i) := by
    ext i
    simp [Finset.singleton_subset_iff]
  rw [hfilt_eq] at hle1
  have hle1r : ((Finset.univ.filter (fun i => 1 ∈ R i)).card : ℝ) ≤ 1 := by exact_mod_cast hle1
  linarith

-- ==================== CLAIM 50 (THEOREM 31, PIPPENGER-SPENCER AS PRINTED) AND REFUTATION ====================

/-- Minimum degree δ(H) of a multihypergraph H on [n]. -/
noncomputable def multiMinDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  if h : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).inf' h (multiDeg H)
  else 0

/-- Theorem 31 (Pippenger-Spencer, as printed): For any k ∈ ℕ and δ > 0 there exist n₀ and ε > 0
    such that for any n ≥ n₀ and any n-vertex r-uniform multihypergraph H with δ(H) ≥ (1 - ε)Δ(H)
    and pairwise codegrees ≤ εΔ(H), H can be partitioned into at most (1 + δ)Δ(H) matchings. -/
def claim_50 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 1 ≤ k → 0 < δ →
    ∃ (n₀ : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (n r : ℕ) (H : Multiset (Finset ℕ)),
        n₀ ≤ n → 1 ≤ n → 1 ≤ r → (∀ e ∈ H, e ∈ kSubsets n r) →
        (1 - ε) * (multiMaxDeg n H : ℝ) ≤ (multiMinDeg n H : ℝ) →
        (∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
          (multiCodeg H v w : ℝ) ≤ ε * (multiMaxDeg n H : ℝ)) →
        ∃ (t : ℕ) (M : Fin t → Finset (Finset ℕ)),
          (t : ℝ) ≤ (1 + δ) * (multiMaxDeg n H : ℝ) ∧
          (∀ i, ∀ A ∈ M i, ∀ B ∈ M i, A ≠ B → Disjoint A B) ∧
          (∑ i : Fin t, (M i).val) = H

/-- Canonical representatives of points/lines in the projective plane PG(2, ZMod q). -/
def pgVec (q : ℕ) : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) → Fin 3 → ZMod q
  | Sum.inl (x, y) => ![1, x, y]
  | Sum.inr (Sum.inl y) => ![0, 1, y]
  | Sum.inr (Sum.inr ()) => ![0, 0, 1]

def pgDot {q : ℕ} (u v : Fin 3 → ZMod q) : ZMod q :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def pgCross {q : ℕ} (u v : Fin 3 → ZMod q) : Fin 3 → ZMod q :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def pgNorm (q : ℕ) [Fact q.Prime] (v : Fin 3 → ZMod q) :
    (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) :=
  if v 0 ≠ 0 then Sum.inl ((v 0)⁻¹ * v 1, (v 0)⁻¹ * v 2)
  else if v 1 ≠ 0 then Sum.inr (Sum.inl ((v 1)⁻¹ * v 2))
  else Sum.inr (Sum.inr ())

lemma pgDot_comm {q : ℕ} (u v : Fin 3 → ZMod q) : pgDot u v = pgDot v u := by
  unfold pgDot
  ring

lemma pgDot_cross_left {q : ℕ} (u v : Fin 3 → ZMod q) : pgDot u (pgCross u v) = 0 := by
  unfold pgDot pgCross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma pgDot_cross_right {q : ℕ} (u v : Fin 3 → ZMod q) : pgDot v (pgCross u v) = 0 := by
  unfold pgDot pgCross
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma pgCross_bac_cab {q : ℕ} (u v w : Fin 3 → ZMod q) :
    pgCross (pgCross u v) w = fun j => pgDot u w * v j - pgDot v w * u j := by
  ext j
  fin_cases j <;> simp [pgCross, pgDot] <;> ring

lemma pgDot_smul_right {q : ℕ} (c : ZMod q) (u v : Fin 3 → ZMod q) :
    pgDot u (fun j => c * v j) = c * pgDot u v := by
  unfold pgDot
  ring

lemma pgCross_smul_left {q : ℕ} (c : ZMod q) (u v : Fin 3 → ZMod q) :
    pgCross (fun j => c * u j) v = fun j => c * pgCross u v j := by
  ext j
  fin_cases j <;> simp [pgCross] <;> ring

lemma pgVec_pgNorm {q : ℕ} [Fact q.Prime] (v : Fin 3 → ZMod q) (hv : v ≠ 0) :
    ∃ c : ZMod q, c ≠ 0 ∧ pgVec q (pgNorm q v) = fun j => c * v j := by
  unfold pgNorm
  by_cases h0 : v 0 ≠ 0
  · refine ⟨(v 0)⁻¹, inv_ne_zero h0, ?_⟩
    rw [if_pos h0]
    ext j
    fin_cases j
    · simp [pgVec, inv_mul_cancel₀ h0]
    · simp [pgVec]
    · simp [pgVec]
  · rw [if_neg h0]
    push_neg at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨(v 1)⁻¹, inv_ne_zero h1, ?_⟩
      rw [if_pos h1]
      ext j
      fin_cases j
      · simp [pgVec, h0]
      · simp [pgVec, inv_mul_cancel₀ h1]
      · simp [pgVec]
    · rw [if_neg h1]
      push_neg at h1
      have h2 : v 2 ≠ 0 := by
        intro h2z
        apply hv
        ext j
        fin_cases j <;> simp [h0, h1, h2z]
      refine ⟨(v 2)⁻¹, inv_ne_zero h2, ?_⟩
      ext j
      fin_cases j
      · simp [pgVec, h0]
      · simp [pgVec, h1]
      · simp [pgVec, inv_mul_cancel₀ h2]

lemma pgCross_ne_zero_of_ne {q : ℕ} [Fact q.Prime]
    (p₁ p₂ : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) (hne : p₁ ≠ p₂) :
    pgCross (pgVec q p₁) (pgVec q p₂) ≠ 0 := by
  intro hzero
  have h0 : pgCross (pgVec q p₁) (pgVec q p₂) 0 = 0 := congrFun hzero 0
  have h1 : pgCross (pgVec q p₁) (pgVec q p₂) 1 = 0 := congrFun hzero 1
  have h2 : pgCross (pgVec q p₁) (pgVec q p₂) 2 = 0 := congrFun hzero 2
  rcases p₁ with ⟨x₁, y₁⟩ | y₁ | ⟨⟩ <;> rcases p₂ with ⟨x₂, y₂⟩ | y₂ | ⟨⟩
  · simp [pgCross, pgVec] at h1 h2
    have hx : x₁ = x₂ := by
      have : x₂ - x₁ = 0 := by simpa using h2
      exact (sub_eq_zero.mp this).symm
    have hy : y₁ = y₂ := by
      have : y₁ - y₂ = 0 := by simpa using h1
      exact sub_eq_zero.mp this
    exact hne (by simp [hx, hy])
  · simp [pgCross, pgVec] at h2
  · simp [pgCross, pgVec] at h1
  · simp [pgCross, pgVec] at h2
  · simp [pgCross, pgVec] at h0
    have hy : y₁ = y₂ := (sub_eq_zero.mp (by simpa using h0)).symm
    exact hne (by simp [hy])
  · simp [pgCross, pgVec] at h0
  · simp [pgCross, pgVec] at h1
  · simp [pgCross, pgVec] at h0
  · exact hne rfl

lemma pg_unique_common {q : ℕ} [Fact q.Prime]
    (p₁ p₂ l : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) (hne : p₁ ≠ p₂)
    (h1 : pgDot (pgVec q p₁) (pgVec q l) = 0)
    (h2 : pgDot (pgVec q p₂) (pgVec q l) = 0) :
    l = pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂)) := by
  set w := pgCross (pgVec q p₁) (pgVec q p₂)
  have hw_ne : w ≠ 0 := pgCross_ne_zero_of_ne p₁ p₂ hne
  obtain ⟨c, hcne, hcvec⟩ := pgVec_pgNorm w hw_ne
  by_contra hne_l
  have hcross_ne : pgCross (pgVec q (pgNorm q w)) (pgVec q l) ≠ 0 :=
    pgCross_ne_zero_of_ne (pgNorm q w) l (Ne.symm hne_l)
  have hcross_zero : pgCross w (pgVec q l) = 0 := by
    rw [pgCross_bac_cab, h1, h2]
    ext j
    simp
  apply hcross_ne
  rw [hcvec, pgCross_smul_left, hcross_zero]
  ext j
  simp

lemma pg_exists_common {q : ℕ} [Fact q.Prime]
    (p₁ p₂ : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) (hne : p₁ ≠ p₂) :
    pgDot (pgVec q p₁) (pgVec q (pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂)))) = 0 ∧
    pgDot (pgVec q p₂) (pgVec q (pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂)))) = 0 := by
  set w := pgCross (pgVec q p₁) (pgVec q p₂)
  obtain ⟨c, _, hcvec⟩ := pgVec_pgNorm w (pgCross_ne_zero_of_ne p₁ p₂ hne)
  rw [hcvec, pgDot_smul_right, pgDot_smul_right, pgDot_cross_left, pgDot_cross_right]
  simp

lemma pg_line_card (q : ℕ) [Fact q.Prime]
    (l : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) :
    (Finset.univ.filter (fun p : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) =>
      pgDot (pgVec q p) (pgVec q l) = 0)).card = q + 1 := by
  let S := Finset.univ.filter (fun p : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) =>
    pgDot (pgVec q p) (pgVec q l) = 0)
  let A : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun xy : ZMod q × ZMod q =>
      pgDot (pgVec q (Sum.inl xy)) (pgVec q l) = 0)
  let B : Finset (ZMod q) :=
    Finset.univ.filter (fun y : ZMod q =>
      pgDot (pgVec q (Sum.inr (Sum.inl y))) (pgVec q l) = 0)
  let C : Finset Unit :=
    Finset.univ.filter (fun _ : Unit =>
      pgDot (pgVec q (Sum.inr (Sum.inr ()))) (pgVec q l) = 0)
  let P := (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)
  let fA : ZMod q × ZMod q → P := Sum.inl
  let fB : ZMod q → P := fun y => Sum.inr (Sum.inl y)
  let fC : Unit → P := fun u => Sum.inr (Sum.inr u)
  have hS_split : S.card = A.card + B.card + C.card := by
    have hAB : Disjoint (A.image fA) (B.image fB) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
      dsimp only [fA, fB] at h
      cases h
    have hABC : Disjoint (A.image fA ∪ B.image fB) (C.image fC) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hz1 with hzA | hzB
      · rcases Finset.mem_image.mp hzA with ⟨_, _, h⟩
        dsimp only [fA, fC] at h
        cases h
      · rcases Finset.mem_image.mp hzB with ⟨_, _, h⟩
        dsimp only [fB, fC] at h
        cases h
    have hSeq : S = (A.image fA ∪ B.image fB) ∪ C.image fC := by
      ext p
      simp only [Finset.mem_union, Finset.mem_image]
      rcases p with ⟨x, y⟩ | y | ⟨⟩
      · constructor
        · intro hp
          left; left
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · rintro ((⟨xy, hxy, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
          · dsimp only [fA] at h
            cases h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2⟩
          · dsimp only [fB] at h; cases h
          · dsimp only [fC] at h; cases h
      · constructor
        · intro hp
          left; right
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · rintro ((⟨_, _, h⟩ | ⟨y', hy', h⟩) | ⟨_, _, h⟩)
          · dsimp only [fA] at h; cases h
          · dsimp only [fB] at h
            cases h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2⟩
          · dsimp only [fC] at h; cases h
      · constructor
        · intro hp
          right
          exact ⟨(), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨⟨⟩, hu, _⟩)
          · dsimp only [fA] at h; cases h
          · dsimp only [fB] at h; cases h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    rw [hSeq, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]
    rw [Finset.card_image_of_injective _ (fun _ _ _ => Subsingleton.elim _ _)]
  change S.card = q + 1
  rw [hS_split]
  rcases l with ⟨a, b⟩ | b | ⟨⟩
  · by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have hA : A = ∅ := by
          ext ⟨x, y⟩
          simp [A, pgDot, pgVec]
        have hB : B = Finset.univ := by
          ext y
          simp [B, pgDot, pgVec]
        have hC : C = Finset.univ := by
          ext u
          simp [C, pgDot, pgVec]
        rw [hA, hB, hC]
        simp [ZMod.card]
      · have hA : A.card = q := by
          have hAeq : A = Finset.univ.image (fun x : ZMod q => (x, -b⁻¹)) := by
            ext ⟨x, y⟩
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Prod.mk.injEq]
            constructor
            · intro h
              refine ⟨x, rfl, ?_⟩
              have h1 : 1 + y * b = 0 := by
                simpa [pgDot, pgVec] using h
              have h2 : y * b = -1 := eq_neg_of_add_eq_zero_right h1
              calc
                -b⁻¹ = (-1) * b⁻¹ := by ring
                _ = (y * b) * b⁻¹ := by rw [h2]
                _ = y := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
            · rintro ⟨x', rfl, rfl⟩
              have hmul : -b⁻¹ * b = -1 := by
                rw [neg_mul, inv_mul_cancel₀ hb]
              simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              calc
                1 * 1 + x' * 0 + -b⁻¹ * b = 1 + (-1) := by rw [one_mul, mul_zero, add_zero, hmul]
                _ = 0 := by ring
          rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_univ, ZMod.card]
        have hB : B = {0} := by
          ext y
          simp [B, pgDot, pgVec, hb]
        have hC : C = ∅ := by
          ext u
          simp [C, pgDot, pgVec, hb]
        rw [hA, hB, hC]
        simp
    · have hA : A.card = q := by
        have hAeq : A = Finset.univ.image (fun y : ZMod q => (-(1 + y * b) * a⁻¹, y)) := by
          ext ⟨x, y⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · intro h
            refine ⟨y, ?_, rfl⟩
            have h1 : x * a = -(1 + y * b) := by
              have : 1 + x * a + y * b = 0 := by
                simpa [pgDot, pgVec] using h
              have h2 : x * a + (1 + y * b) = 0 := by linear_combination this
              exact eq_neg_of_add_eq_zero_left h2
            calc
              -(1 + y * b) * a⁻¹ = (x * a) * a⁻¹ := by rw [h1]
              _ = x := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
          · rintro ⟨y', rfl, rfl⟩
            have hmul : -(1 + y' * b) * a⁻¹ * a = -(1 + y' * b) := by
              rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
            simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            calc
              1 * 1 + -(1 + y' * b) * a⁻¹ * a + y' * b
                  = 1 + -(1 + y' * b) + y' * b := by rw [one_mul, hmul]
              _ = 0 := by ring
        rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, ZMod.card]
      by_cases hb : b = 0
      · subst hb
        have hB : B = ∅ := by
          ext y
          simp [B, pgDot, pgVec, ha]
        have hC : C = Finset.univ := by
          ext u
          simp [C, pgDot, pgVec]
        rw [hA, hB, hC]
        simp
      · have hB : B = {-a * b⁻¹} := by
          ext y
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have h1 : y * b = -a := by
              have : a + y * b = 0 := by
                simpa [pgDot, pgVec] using h
              exact eq_neg_of_add_eq_zero_right this
            calc
              y = (y * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
              _ = -a * b⁻¹ := by rw [h1]
          · rintro rfl
            have hmul : -a * b⁻¹ * b = -a := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
            simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            calc
              0 * 1 + 1 * a + -a * b⁻¹ * b = a + -a := by rw [zero_mul, one_mul, zero_add, hmul]
              _ = 0 := by ring
        have hC : C = ∅ := by
          ext u
          simp [C, pgDot, pgVec, hb]
        rw [hA, hB, hC]
        simp
  · have hA : A.card = q := by
      have hAeq : A = Finset.univ.image (fun y : ZMod q => (-(y * b), y)) := by
        ext ⟨x, y⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro h
          refine ⟨y, ?_, rfl⟩
          have : x + y * b = 0 := by
            simpa [pgDot, pgVec] using h
          exact (eq_neg_of_add_eq_zero_left this).symm
        · rintro ⟨y', rfl, rfl⟩
          simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
      rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    by_cases hb : b = 0
    · subst hb
      have hB : B = ∅ := by
        ext y
        simp [B, pgDot, pgVec]
      have hC : C = Finset.univ := by
        ext u
        simp [C, pgDot, pgVec]
      rw [hA, hB, hC]
      simp
    · have hB : B = {-b⁻¹} := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have h1 : y * b = -1 := by
            have : 1 + y * b = 0 := by
              simpa [pgDot, pgVec] using h
            exact eq_neg_of_add_eq_zero_right this
          calc
            y = (y * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
            _ = (-1) * b⁻¹ := by rw [h1]
            _ = -b⁻¹ := by ring
        · rintro rfl
          have hmul : -b⁻¹ * b = -1 := by rw [neg_mul, inv_mul_cancel₀ hb]
          simp only [pgDot, pgVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc
            0 * 0 + 1 * 1 + -b⁻¹ * b = 1 + -1 := by rw [zero_mul, one_mul, zero_add, hmul]
            _ = 0 := by ring
      have hC : C = ∅ := by
        ext u
        simp [C, pgDot, pgVec, hb]
      rw [hA, hB, hC]
      simp
  · have hA : A.card = q := by
      have hAeq : A = Finset.univ.image (fun x : ZMod q => (x, (0 : ZMod q))) := by
        ext ⟨x, y⟩
        simp [A, pgDot, pgVec, eq_comm]
      rw [hAeq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card]
    have hB : B = {0} := by
      ext y
      simp [B, pgDot, pgVec]
    have hC : C = ∅ := by
      ext u
      simp [C, pgDot, pgVec]
    rw [hA, hB, hC]
    simp

theorem refute_claim_50 : ¬ claim_50 := by
  intro hclaim
  obtain ⟨n₀, ε, hεpos, hmain⟩ := hclaim 2 1 (by omega) (by norm_num)
  let Nmin : ℕ := max (max n₀ (Nat.ceil (1 / ε) + 1)) 3
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes Nmin
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq3 : 3 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hqn0 : n₀ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge
  have hqε : Nat.ceil (1 / ε) + 1 ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge
  let n : ℕ := q * q + q + 1
  let r : ℕ := q + 1
  have hn_ge : n₀ ≤ n := by
    have : q ≤ q * q := Nat.le_mul_self q
    omega
  have hn1 : 1 ≤ n := by omega
  have hr1 : 1 ≤ r := by omega
  let P := (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)
  have hcardP : Fintype.card P = n := by
    simp only [P, n, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    omega
  let eP : P ≃ Fin n := Fintype.equivFinOfCardEq hcardP
  let toNat : P → ℕ := fun p => (eP p).1 + 1
  have htoNat_inj : Function.Injective toNat := by
    intro a b hab
    dsimp only [toNat] at hab
    have h1 : (eP a).1 = (eP b).1 := by omega
    exact eP.injective (Fin.ext h1)
  have htoNat_mem : ∀ p : P, toNat p ∈ Finset.Icc 1 n := by
    intro p
    dsimp only [toNat]
    exact Finset.mem_Icc.mpr ⟨by omega, (eP p).2⟩
  have htoNat_surj : ∀ v ∈ Finset.Icc 1 n, ∃ p : P, toNat p = v := by
    intro v hv
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvn⟩
    refine ⟨eP.symm ⟨v - 1, by omega⟩, ?_⟩
    simp only [toNat, Equiv.apply_symm_apply]
    omega
  let pgEdge : P → Finset ℕ := fun l =>
    (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l) = 0)).image toNat
  have hmem_pgEdge : ∀ (p l : P), toNat p ∈ pgEdge l ↔ pgDot (pgVec q p) (pgVec q l) = 0 := by
    intro p l
    simp only [pgEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p', hp', heq⟩
      have hpp : p' = p := htoNat_inj heq
      rwa [← hpp]
    · intro h
      exact ⟨p, h, rfl⟩
  have hpgEdge_sub : ∀ l : P, pgEdge l ∈ kSubsets n r := by
    intro l
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact htoNat_mem p
    · rw [Finset.card_image_of_injective _ htoNat_inj]
      exact pg_line_card q l
  have hpgEdge_inj : Function.Injective pgEdge := by
    intro l₁ l₂ heq
    by_contra hne
    have hcard : (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l₁) = 0)).card = q + 1 :=
      pg_line_card q l₁
    have hcard_ge2 : 1 < (Finset.univ.filter (fun p : P => pgDot (pgVec q p) (pgVec q l₁) = 0)).card := by
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hcard_ge2
    have hdot₁₁ : pgDot (pgVec q p₁) (pgVec q l₁) = 0 := (Finset.mem_filter.mp hp₁).2
    have hdot₂₁ : pgDot (pgVec q p₂) (pgVec q l₁) = 0 := (Finset.mem_filter.mp hp₂).2
    have hdot₁₂ : pgDot (pgVec q p₁) (pgVec q l₂) = 0 := by
      have : toNat p₁ ∈ pgEdge l₁ := (hmem_pgEdge p₁ l₁).mpr hdot₁₁
      rw [heq] at this
      exact (hmem_pgEdge p₁ l₂).mp this
    have hdot₂₂ : pgDot (pgVec q p₂) (pgVec q l₂) = 0 := by
      have : toNat p₂ ∈ pgEdge l₁ := (hmem_pgEdge p₂ l₁).mpr hdot₂₁
      rw [heq] at this
      exact (hmem_pgEdge p₂ l₂).mp this
    have hl₁ := pg_unique_common p₁ p₂ l₁ hp12 hdot₁₁ hdot₂₁
    have hl₂ := pg_unique_common p₁ p₂ l₂ hp12 hdot₁₂ hdot₂₂
    exact hne (hl₁.trans hl₂.symm)
  let Hfin : Finset (Finset ℕ) := Finset.univ.image pgEdge
  let H : Multiset (Finset ℕ) := Hfin.val
  have hH_card : H.card = n := by
    change Hfin.card = n
    rw [Finset.card_image_of_injective _ hpgEdge_inj, Finset.card_univ, hcardP]
  have hH_unif : ∀ e ∈ H, e ∈ kSubsets n r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    exact hpgEdge_sub l
  have hdeg_eq : ∀ v ∈ Finset.Icc 1 n, multiDeg H v = r := by
    intro v hv
    obtain ⟨p, rfl⟩ := htoNat_surj v hv
    unfold multiDeg
    change (Hfin.filter (fun e => toNat p ∈ e)).card = q + 1
    have hfilt : Hfin.filter (fun e => toNat p ∈ e) =
        (Finset.univ.filter (fun l : P => pgDot (pgVec q l) (pgVec q p) = 0)).image pgEdge := by
      ext e
      simp only [Hfin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨l, rfl⟩, hmem⟩
        exact ⟨l, by rw [pgDot_comm]; exact (hmem_pgEdge p l).mp hmem, rfl⟩
      · rintro ⟨l, hdot, rfl⟩
        exact ⟨⟨l, rfl⟩, (hmem_pgEdge p l).mpr (by rw [pgDot_comm]; exact hdot)⟩
    rw [hfilt, Finset.card_image_of_injective _ hpgEdge_inj]
    exact pg_line_card q p
  have hmaxDeg : multiMaxDeg n H = r := by
    unfold multiMaxDeg
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun v hv => le_of_eq (hdeg_eq v hv)
    · obtain ⟨v, hv⟩ := hne
      calc
        r = multiDeg H v := (hdeg_eq v hv).symm
        _ ≤ (Finset.Icc 1 n).sup (multiDeg H) := Finset.le_sup hv
  have hminDeg : multiMinDeg n H = r := by
    unfold multiMinDeg
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
    rw [dif_pos hne]
    refine le_antisymm ?_ ?_
    · have ⟨v, hv⟩ := hne
      calc
        (Finset.Icc 1 n).inf' hne (multiDeg H) ≤ multiDeg H v := Finset.inf'_le _ hv
        _ = r := hdeg_eq v hv
    · exact Finset.le_inf' hne _ fun v hv => le_of_eq (hdeg_eq v hv).symm
  have hcodeg_eq : ∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w → multiCodeg H v w = 1 := by
    intro v hv w hw hvw
    obtain ⟨p₁, rfl⟩ := htoNat_surj v hv
    obtain ⟨p₂, rfl⟩ := htoNat_surj w hw
    have hp12 : p₁ ≠ p₂ := fun h => hvw (by rw [h])
    unfold multiCodeg
    change (Hfin.filter (fun e => toNat p₁ ∈ e ∧ toNat p₂ ∈ e)).card = 1
    let l0 := pgNorm q (pgCross (pgVec q p₁) (pgVec q p₂))
    have hfilt : Hfin.filter (fun e => toNat p₁ ∈ e ∧ toNat p₂ ∈ e) = {pgEdge l0} := by
      ext e
      simp only [Hfin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨l, rfl⟩, h1, h2⟩
        have hl := pg_unique_common p₁ p₂ l hp12
          ((hmem_pgEdge p₁ l).mp h1) ((hmem_pgEdge p₂ l).mp h2)
        rw [hl]
      · rintro rfl
        have hcom := pg_exists_common p₁ p₂ hp12
        exact ⟨⟨l0, rfl⟩, (hmem_pgEdge p₁ l0).mpr hcom.1, (hmem_pgEdge p₂ l0).mpr hcom.2⟩
    rw [hfilt, Finset.card_singleton]
  have hmin_cond : (1 - ε) * (multiMaxDeg n H : ℝ) ≤ (multiMinDeg n H : ℝ) := by
    rw [hmaxDeg, hminDeg]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    nlinarith
  have hcodeg_cond : ∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
      (multiCodeg H v w : ℝ) ≤ ε * (multiMaxDeg n H : ℝ) := by
    intro v hv w hw hvw
    rw [hcodeg_eq v hv w hw hvw, hmaxDeg]
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqε
    have h3 : 1 / ε ≤ (r : ℝ) := by
      have : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show q ≤ r by omega)
      linarith
    have h4 : (1 : ℝ) ≤ ε * (r : ℝ) := by
      have := (div_le_iff₀ hεpos).mp h3
      linarith
    simpa using h4
  obtain ⟨t, M, ht_le, hM_disj, hM_part⟩ :=
    hmain n r H hn_ge hn1 hr1 hH_unif hmin_cond hcodeg_cond
  have hM_card_le1 : ∀ i : Fin t, (M i).card ≤ 1 := by
    intro i
    by_contra hgt
    have hlt1 : 1 < (M i).card := by omega
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hlt1
    have hA_in_H : A ∈ H := by
      rw [← hM_part]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hA⟩
    have hB_in_H : B ∈ H := by
      rw [← hM_part]
      exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hB⟩
    rcases Finset.mem_image.mp hA_in_H with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hB_in_H with ⟨l₂, _, rfl⟩
    have hl12 : l₁ ≠ l₂ := fun h => hAB (by rw [h])
    let p0 := pgNorm q (pgCross (pgVec q l₁) (pgVec q l₂))
    have hcom := pg_exists_common l₁ l₂ hl12
    have hp0_l1 : toNat p0 ∈ pgEdge l₁ := (hmem_pgEdge p0 l₁).mpr (by rw [pgDot_comm]; exact hcom.1)
    have hp0_l2 : toNat p0 ∈ pgEdge l₂ := (hmem_pgEdge p0 l₂).mpr (by rw [pgDot_comm]; exact hcom.2)
    exact Finset.disjoint_left.mp (hM_disj i _ hA _ hB hAB) hp0_l1 hp0_l2
  have hn_le_t : n ≤ t := by
    have hsum_card : H.card = ∑ i : Fin t, (M i).card := by
      rw [← hM_part, Multiset.card_sum]
      rfl
    rw [hH_card] at hsum_card
    calc
      n = ∑ i : Fin t, (M i).card := hsum_card
      _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ => hM_card_le1 i
      _ = t := by simp
  rw [hmaxDeg] at ht_le
  have hnt_r : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hn_le_t
  have h2r : (1 + (1 : ℝ)) * (r : ℝ) < (n : ℝ) := by
    have hnat : 2 * r < n := by
      have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
      omega
    have hnat_r : ((2 * r : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hnat
    push_cast at hnat_r
    linarith
  linarith

end Audit.A3526
