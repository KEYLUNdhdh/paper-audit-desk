import Audit.A1724
import Audit.A1724s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3956

open Audit.A1724 Audit.A1724s2
open scoped Classical
open Finset SimpleGraph Matrix

variable {n : ℕ} {G : SimpleGraph (Fin n)} {g : Fin n → Fin n → Bool}

def encodes (g : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, g u v = true ↔ G.Adj u v

theorem ofTable (hs : spectralSimple g = true) : ∃ G, encodes g G := by
  simp only [spectralSimple, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
  let A : SimpleGraph (Fin n) := {
    Adj := fun x y => g x y = true
    symm := ⟨fun x y h => by rw [← (hs x).2 y]; exact h⟩
    loopless := ⟨fun x h => by rw [(hs x).1] at h; contradiction⟩ }
  exact ⟨A, fun _ _ => Iff.rfl⟩

theorem toTable (G : SimpleGraph (Fin n)) :
    ∃ g, spectralSimple g = true ∧ encodes g G := by
  refine ⟨fun u v => decide (G.Adj u v), ?_, by simp [encodes]⟩
  simp only [spectralSimple, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  exact fun u => ⟨by simp, fun v => by simp [G.adj_comm u v]⟩

theorem seenIff (h : encodes g G) (u v : Fin n) (k : ℕ) :
    v ∈ spectralReach g u k ↔ ∃ p : G.Walk v u, p.length ≤ k := by
  induction k generalizing v with
  | zero =>
    simp only [spectralReach, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.nil, by simp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => rfl
      | cons e p => simp at hp
  | succ k ih =>
    simp only [spectralReach, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      List.contains_iff_mem, List.any_eq_true]
    constructor
    · rintro (hv | ⟨w, hw, hwv⟩)
      · obtain ⟨p,hp⟩ := (ih v).mp hv
        exact ⟨p, by omega⟩
      · obtain ⟨p,hp⟩ := (ih w).mp hw
        exact ⟨.cons ((h w v).mp hwv).symm p, by simp [hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil, by simp⟩)
      | cons e p =>
        simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hp
        exact Or.inr ⟨_, (ih _).mpr ⟨p,hp⟩, (h _ _).mpr e.symm⟩

theorem reachNodup (g : Fin n → Fin n → Bool) (u : Fin n) (k : ℕ) :
    (spectralReach g u k).Nodup := by
  cases k with
  | zero => simp [spectralReach]
  | succ k => exact (List.nodup_finRange _).filter _

theorem sameConnected (h : encodes g G) :
    spectralConnected g = true ↔ G.Connected := by
  simp only [spectralConnected, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · rintro ⟨hn,hv⟩
    let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    refine ⟨fun u v => ?_⟩
    have hall := eq_univ_iff_forall.mp
      (eq_univ_of_card (spectralReach g v (n-1)).toFinset (by
        rw [List.toFinset_card_of_nodup (reachNodup _ _ _), hv, Fintype.card_fin]))
    obtain ⟨p,_⟩ := (seenIff h v u _).mp (List.mem_toFinset.mp (hall u))
    exact ⟨p⟩
  · intro hc
    obtain ⟨u⟩ := hc.nonempty
    refine ⟨by have := u.isLt; omega, fun v => ?_⟩
    have hall : (spectralReach g v (n-1)).toFinset = univ := by
      apply eq_univ_iff_forall.mpr
      intro w
      obtain ⟨p, hp⟩ := (hc w v).exists_isPath
      have hh := hp.length_lt
      rw [Fintype.card_fin] at hh
      exact List.mem_toFinset.mpr ((seenIff h v w _).mpr ⟨p, by omega⟩)
    rw [← List.toFinset_card_of_nodup (reachNodup _ _ _), hall, card_univ, Fintype.card_fin]

theorem familySub {α : Type} (l : List α) : spectralSubsets l = l.sublists' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [spectralSubsets, ih, List.sublists'_cons]

def testSet (g : Fin n → Fin n → Bool) (l : List (Fin n)) : Bool :=
  l.all (fun u => l.all (fun v => (u == v) || g u v))

theorem testSet_iff (h : encodes g G) (l : List (Fin n)) :
    testSet g l = true ↔ G.IsClique (l.toFinset : Set (Fin n)) := by
  unfold encodes at h
  simp only [testSet, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, h, IsClique, Set.Pairwise,
    mem_coe, List.mem_toFinset]
  constructor
  · intro hh a ha b hb ne
    exact (hh a ha b hb).resolve_left ne
  · intro hh a ha b hb
    exact or_iff_not_imp_left.mpr (hh ha hb)

theorem scanBound (g : Fin n → Fin n → Bool) (m : ℕ) (ls : List (List (Fin n))) (a : ℕ) :
    ls.foldl (fun z l => if testSet g l then max z l.length else z) a ≤ m ↔
    a ≤ m ∧ ∀ l ∈ ls, testSet g l → l.length ≤ m := by
  induction ls generalizing a with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldl_cons, ih]
    by_cases ht : testSet g l = true
    · simp [ht, and_assoc]
    · simp [ht]

theorem sameClique (h : encodes g G) : spectralCliqueNumber g = G.cliqueNum := by
  have sc (k : ℕ) : spectralCliqueNumber g ≤ k ↔ ∀ l : List (Fin n),
      l.Sublist (List.finRange n) → G.IsClique (l.toFinset : Set (Fin n)) → l.length ≤ k := by
    unfold spectralCliqueNumber
    rw [familySub]
    change (List.finRange n).sublists'.foldl
      (fun z l => if testSet g l then max z l.length else z) 0 ≤ k ↔ _
    rw [scanBound]
    simp only [Nat.zero_le, true_and, List.mem_sublists', testSet_iff h]
  apply le_antisymm
  · refine (sc _).mpr (fun l hl hc => ?_)
    rw [← List.toFinset_card_of_nodup (hl.nodup (List.nodup_finRange n))]
    exact IsClique.card_le_cliqueNum hc
  · obtain ⟨s, hs⟩ := exists_isNClique_cliqueNum (G := G)
    let l := (List.finRange n).filter (fun x => decide (x ∈ s))
    have hl : l.Sublist (List.finRange n) := List.filter_sublist
    have he : l.toFinset = s := by
      ext x
      simp [l]
    have hh := (sc _).mp le_rfl l hl (by rw [he]; exact hs.isClique)
    rwa [← List.toFinset_card_of_nodup (hl.nodup (List.nodup_finRange n)), he, hs.card_eq] at hh

theorem sameNorm (x : Fin n → ℝ) : signlessNormSq x = x ⬝ᵥ x := by
  unfold signlessNormSq
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
  simp only [sq, dotProduct]

theorem sameForm (h : encodes g G) (x : Fin n → ℝ) :
    signlessForm g x = x ⬝ᵥ (signless G *ᵥ x) := by
  let F (i j : Fin n) := if i.val < j.val ∧ G.Adj i j then (x i + x j)^2 else 0
  let H (i j : Fin n) := if G.Adj i j then x i * (x i + x j) else 0
  have hf : signlessForm g x = ∑ i, ∑ j, F i j := by
    unfold encodes at h
    unfold signlessForm
    rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← List.sum_toFinset _ ((List.nodup_finRange n).filter _), List.toFinset_filter,
      List.toFinset_finRange, sum_filter]
    simp only [F, Bool.and_eq_true, decide_eq_true_iff, h]
  have hh : x ⬝ᵥ (signless G *ᵥ x) = ∑ i, ∑ j, H i j := by
    simp only [dotProduct, signless, add_mulVec, Pi.add_apply, G.degMatrix_mulVec_apply,
      G.adjMatrix_mulVec_apply]
    refine sum_congr rfl (fun i _ => ?_)
    have si : (∑ j, H i j) = ∑ j ∈ G.neighborFinset i, x i * (x i + x j) := by
      rw [G.neighborFinset_eq_filter, sum_filter]
    rw [si, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  have eq (i j : Fin n) : F i j + F j i = H i j + H j i := by
    by_cases ha : G.Adj i j
    · rcases lt_or_gt_of_ne ha.ne with hl | hl
      · simp [F,H,ha,ha.symm,hl,not_lt.mpr hl.le]
        ring
      · simp [F,H,ha,ha.symm,hl,not_lt.mpr hl.le]
        ring
    · have hb : ¬ G.Adj j i := fun z => ha z.symm
      simp [F,H,ha,hb]
  have eq' := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => eq i j))
  simp only [sum_add_distrib] at eq'
  have flip (T : Fin n → Fin n → ℝ) : ∑ i, ∑ j, T j i = ∑ j, ∑ i, T j i := sum_comm
  rw [flip F, flip H] at eq'
  rw [hf,hh]
  linarith

abbrev eigSet (M : Matrix (Fin n) (Fin n) ℝ) :=
  {x : ℝ | Module.End.HasEigenvalue M.toLin' x}

theorem asSpectrum (M : Matrix (Fin n) (Fin n) ℝ) :
    eigSet M = spectrum ℝ M := by
  ext x
  simp only [eigSet, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin']

theorem hermQ (G : SimpleGraph (Fin n)) : (signless G).IsHermitian :=
  (G.isHermitian_degMatrix ℝ).add (G.isHermitian_adjMatrix ℝ)

theorem topExists (hc : G.Connected) : ∃ q, IsGreatest (eigSet (signless G)) q := by
  let _ := hc.nonempty
  rw [asSpectrum, (hermQ G).spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, _, hi⟩ := exists_max_image univ (hermQ G).eigenvalues univ_nonempty
  refine ⟨_, ⟨i,rfl⟩, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact hi j (mem_univ _)

theorem topPSD {M : Matrix (Fin n) (Fin n) ℝ} (hm : M.IsHermitian)
    {q : ℝ} (hq : IsGreatest (eigSet M) q) : (q • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef := by
  let A : Matrix (Fin n) (Fin n) ℝ := q • (1 : Matrix (Fin n) (Fin n) ℝ) - M
  have ha : A.IsHermitian := (isHermitian_one.smul (show IsSelfAdjoint q from star_trivial _)).sub hm
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let t := ha.eigenvalues i
  have he : Module.End.HasEigenvalue A.toLin' t := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLin']
    exact ha.eigenvalues_mem_spectrum_real i
  obtain ⟨v, hv, hv0⟩ := he.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv
  simp only [A,sub_mulVec,smul_mulVec,one_mulVec] at hv
  have hv' : Module.End.HasEigenvalue M.toLin' (q-t) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
    rw [toLin'_apply,sub_smul]
    rw [sub_eq_iff_eq_add.mp hv, add_comm, add_sub_cancel_right]
  have ht : q-t ≤ q := hq.2 hv'
  change 0 ≤ t
  linarith

theorem sqNorm_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  apply lt_of_le_of_ne
  · exact sum_nonneg fun i _ => mul_self_nonneg (v i)
  · exact fun h => hv (dotProduct_self_eq_zero.mp h.symm)

theorem topGivesMax (h : encodes g G) {q : ℝ} (hq : IsGreatest (eigSet (signless G)) q) :
    signlessMax g q := by
  constructor
  · intro x
    have hh := (topPSD (hermQ G) hq).dotProduct_mulVec_nonneg x
    rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hh
    rwa [sameForm h, sameNorm]
  · obtain ⟨v,hv,hv0⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hq.1
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv
    exact ⟨v, by rw [sameNorm]; exact sqNorm_pos hv0, by
      rw [sameNorm, sameForm h, hv, dotProduct_smul, smul_eq_mul]⟩

theorem maxLe {q t : ℝ} (hq : signlessMax g q) (ht : signlessMax g t) : q ≤ t := by
  obtain ⟨x,hx,ex⟩ := hq.2
  exact le_of_mul_le_mul_right (ex.ge.trans (ht.1 x)) hx

theorem sameMaximum (h : encodes g G) (hc : G.Connected) (q : ℝ) :
    signlessMax g q ↔ IsGreatest (eigSet (signless G)) q := by
  refine ⟨fun hq => ?_, topGivesMax h⟩
  obtain ⟨t,ht⟩ := topExists hc
  have hm := topGivesMax h ht
  rwa [le_antisymm (maxLe hq hm) (maxLe hm hq)]

theorem solution : Audit.A1724.claim_2 ↔ Audit.A1724s2.claim_1 := by
  constructor
  · intro h n G hc hω
    obtain ⟨g, hs, e⟩ := toTable G
    obtain ⟨q, hq⟩ := topExists hc
    exact ⟨q,hq,h n g G.cliqueNum q hs ((sameConnected e).mpr hc) (sameClique e) hω
      (topGivesMax e hq)⟩
  · intro h n g w q hs hc hw hω hq
    obtain ⟨G,e⟩ := ofTable hs
    have hC := (sameConnected e).mp hc
    have hW := (sameClique e).symm.trans hw
    obtain ⟨t,ht,b⟩ := h n G hC (hW.symm ▸ hω)
    have eq : t = q := IsGreatest.unique ht ((sameMaximum e hC q).mp hq)
    rw [hW, eq] at b
    exact b

end Sub.S3956
