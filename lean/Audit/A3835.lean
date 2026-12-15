import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835

open Matrix Finset SimpleGraph
open scoped Classical MatrixOrder

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def mu : ℝ :=
  univ.sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues

theorem mu_bound (i : V) : (G.isHermitian_adjMatrix ℝ).eigenvalues i ≤ mu G :=
  le_sup' _ (mem_univ i)

theorem spectral_psd :
    (mu G • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef := by
  let h := G.isHermitian_adjMatrix ℝ
  let U := h.eigenvectorUnitary
  let v : V → ℝ := fun _ => mu G
  have d : (diagonal v - diagonal (RCLike.ofReal ∘ h.eigenvalues)).PosSemidef := by
    rw [diagonal_sub, posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (mu_bound G i)
  have pos := d.mul_mul_conjTranspose_same (U : Matrix V V ℝ)
  have dv : diagonal v = mu G • (1 : Matrix V V ℝ) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    ext
    simp [v]
  rw [Matrix.mul_sub, Matrix.sub_mul, dv, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    ← star_eq_conjTranspose, U.property.2] at pos
  conv => arg 1; rhs; rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact pos

theorem rayleigh (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ mu G * (x ⬝ᵥ x) := by
  have h := (spectral_psd G).dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

theorem rayleigh_eq {x : V → ℝ} (hx : mu G * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) :
    G.adjMatrix ℝ *ᵥ x = mu G • x := by
  have h := (spectral_psd G).dotProduct_mulVec_zero_iff (x := x)
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_eq_zero, sub_eq_zero] at h
  exact (h.mp (le_antisymm hx (rayleigh G x))).symm

omit [Nonempty V] [DecidableEq V] in
theorem abs_rayleigh (x : V → ℝ) :
    |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ (fun i => |x i|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun i => |x i|)) := by
  unfold dotProduct
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,adjMatrix_mulVec_apply,adjMatrix_mulVec_apply]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)

omit [Nonempty V] [DecidableEq V] in
theorem abs_norm_eq (x : V → ℝ) : (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = x ⬝ᵥ x := by
  simp [dotProduct,← sq]

omit [Nonempty V] in
theorem ev_ne (i : V) : ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i).ofLp ≠ 0 :=
  fun h => (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.orthonormal.ne_zero i
    (WithLp.ofLp_injective 2 h)

theorem mu_eigen : ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = mu G • x := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues
  refine ⟨_,ev_ne G i,?_⟩
  rw [mu,hi]
  exact (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis _

theorem ev_abs_bound (i : V) : |(G.isHermitian_adjMatrix ℝ).eigenvalues i| ≤ mu G := by
  let x := ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i).ofLp
  have hx : 0 < x ⬝ᵥ x := by
    simpa using (dotProduct_star_self_pos_iff.mpr (ev_ne G i))
  have h := (abs_rayleigh G x).trans (rayleigh G _)
  rw [abs_norm_eq,show G.adjMatrix ℝ *ᵥ x = _ from
    (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis i,
    dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos hx] at h
  exact le_of_mul_le_mul_right h hx

theorem mu_nonneg : 0 ≤ mu G :=
  (abs_nonneg _).trans (ev_abs_bound G (Classical.arbitrary V))

theorem perron : ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    G.adjMatrix ℝ *ᵥ x = mu G • x := by
  obtain ⟨y,hy,ey⟩ := mu_eigen G
  let z := fun i => |y i|
  have ez : G.adjMatrix ℝ *ᵥ z = mu G • z := by
    apply rayleigh_eq
    have h := (le_abs_self _).trans (abs_rayleigh G y)
    rw [ey,dotProduct_smul,smul_eq_mul] at h
    simpa only [z,abs_norm_eq] using h
  have sp : 0 < ∑ i, z i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => abs_nonneg (y i)) ?_
    intro he
    have hw := (sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (y i)).mp he.symm
    exact hy (funext fun i => abs_eq_zero.mp (hw i (mem_univ _)))
  refine ⟨(∑ i, z i)⁻¹ • z,fun i => mul_nonneg (inv_nonneg.mpr sp.le) (abs_nonneg _),?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ sp.ne']
  · rw [mulVec_smul,ez,smul_comm]

theorem perron_pos (hc : G.Connected) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) (he : G.adjMatrix ℝ *ᵥ x = mu G • x) (i : V) : 0 < x i := by
  by_contra! h
  have step (a b : V) (ha : x a = 0) (hab : G.Adj a b) : x b = 0 := by
    have hrow := congrFun he a
    rw [adjMatrix_mulVec_apply,Pi.smul_apply,ha,smul_zero] at hrow
    exact (sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hrow b (by simpa using hab)
  have prop (a b : V) (p : G.Walk a b) : x a = 0 → x b = 0 := by
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (step _ _ ha hab)
  have z (j : V) : x j = 0 := prop i j (hc i j).some (le_antisymm h (hx i))
  simp [z] at hs

omit [Nonempty V] [DecidableEq V] in
theorem degree_vec : G.adjMatrix ℝ *ᵥ (fun _ => 1) = fun i => (G.degree i : ℝ) := by
  ext i
  simp [adjMatrix_mulVec_apply]

omit [Nonempty V] [DecidableEq V] in
theorem adj_swap (x y : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,← mulVec_transpose, G.isSymm_adjMatrix.eq]

omit [Nonempty V] [DecidableEq V] in
theorem degree_sum : ∑ i, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem avg_le : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ mu G := by
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := V))).mpr
  have h := rayleigh G (fun _ => 1)
  simpa [degree_vec,dotProduct,degree_sum] using h

theorem mu_degree {x : V → ℝ} (hs : ∑ i, x i = 1)
    (he : G.adjMatrix ℝ *ᵥ x = mu G • x) :
    ∑ i, (G.degree i : ℝ) * x i = mu G := by
  have hh := adj_swap G (fun _ => 1) x
  rw [degree_vec,he,dotProduct_smul,smul_eq_mul] at hh
  simpa [dotProduct,hs] using hh.symm

theorem mu_le_max : mu G ≤ G.maxDegree := by
  obtain ⟨x,hx,hs,he⟩ := perron G
  calc
    _ = ∑ i, (G.degree i : ℝ) * x i := (mu_degree G hs he).symm
    _ ≤ ∑ i, (G.maxDegree : ℝ) * x i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree i) (hx i)
    _ = _ := by rw [← mul_sum,hs,mul_one]

theorem mu_eq_max (hc : G.Connected) :
    mu G = G.maxDegree ↔ G.IsRegularOfDegree G.maxDegree := by
  obtain ⟨x,hx,hs,he⟩ := perron G
  have h := mu_degree G hs he
  constructor
  · intro eq i
    have le (j : V) (_ : j ∈ univ) : (G.degree j : ℝ) * x j ≤ (G.maxDegree : ℝ) * x j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree j) (hx j)
    have so := (sum_eq_sum_iff_of_le le).mp (by rw [h,eq,← mul_sum,hs,mul_one]) i (mem_univ i)
    exact_mod_cast mul_right_cancel₀ (perron_pos G hc hx hs he i).ne' so
  · intro hr
    simp_rw [hr.degree_eq] at h
    rw [← mul_sum,hs,mul_one] at h
    exact h.symm

theorem square_psd :
    (mu G ^ 2 • (1 : Matrix V V ℝ) - (G.adjMatrix ℝ)^2).PosSemidef := by
  let h := G.isHermitian_adjMatrix ℝ
  let U := h.eigenvectorUnitary
  let v : V → ℝ := fun _ => mu G ^ 2
  have d : (diagonal v - diagonal ((RCLike.ofReal ∘ h.eigenvalues) ^ 2)).PosSemidef := by
    rw [diagonal_sub, posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    change h.eigenvalues i ^ 2 ≤ mu G ^ 2
    exact sq_le_sq.mpr ((ev_abs_bound G i).trans (le_abs_self _))
  have pos := d.mul_mul_conjTranspose_same (U : Matrix V V ℝ)
  have dv : diagonal v = mu G ^ 2 • (1 : Matrix V V ℝ) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    ext
    simp [v]
  rw [Matrix.mul_sub, Matrix.sub_mul, dv, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    ← star_eq_conjTranspose, U.property.2] at pos
  conv => arg 1; rhs; rw [h.spectral_theorem, ← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply]
  exact pos

theorem hofmeister : (1 / (Fintype.card V : ℝ)) * (∑ i, (G.degree i : ℝ)^2) ≤ mu G ^ 2 := by
  have h := (square_psd G).dotProduct_mulVec_nonneg (fun _ => 1)
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg,pow_two (G.adjMatrix ℝ),← mulVec_mulVec,adj_swap,degree_vec] at h
  rw [one_div,inv_mul_eq_div]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := V))).mpr
  simpa [dotProduct,sq] using h

variable {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
  (H : SimpleGraph W) [DecidableRel H.Adj] (J : SimpleGraph Z) [DecidableRel J.Adj]

def kc (s : ℕ) : ℕ := (H.cliqueFinset s).card

theorem kc_zero : kc H 0 = 1 := by
  have h : H.cliqueFinset 0 = {∅} := by
    ext x
    simp [mem_cliqueFinset_iff, isNClique_zero]
  simp [kc,h]

theorem cliques_one : H.cliqueFinset 1 = univ.image (fun a : W => ({a} : Finset W)) := by
  ext x
  simp [mem_cliqueFinset_iff,isNClique_one,eq_comm]

theorem kc_one : kc H 1 = Fintype.card W := by
  rw [kc,cliques_one,card_image_of_injective _ (by intro a b ab; simpa using ab),card_univ]

theorem kc_zero_big {s : ℕ} (h : Fintype.card W < s) : kc H s = 0 :=
  Nat.eq_zero_of_le_zero (H.card_cliqueFinset_le.trans_eq (Nat.choose_eq_zero_of_lt h))

omit [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [DecidableRel H.Adj]
  [DecidableRel J.Adj] in
theorem lift_clique (e : Z ↪ W) (h : ∀ i j, J.Adj i j ↔ H.Adj (e i) (e j))
    {s : ℕ} {S : Finset Z} : J.IsNClique s S ↔ H.IsNClique s (S.map e) := by
  rw [isNClique_iff,isNClique_iff,card_map,coe_map]
  refine and_congr_left fun _ => ⟨fun hc => ?_,fun hc a ha b hb hab => ?_⟩
  · apply Set.Pairwise.image
    exact fun a ha b hb hab => (h a b).mp (hc ha hb hab)
  · exact (h a b).mpr (hc (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb)
      (e.injective.ne hab))

theorem kc_lift (e : Z ↪ W) (h : ∀ i j, J.Adj i j ↔ H.Adj (e i) (e j))
    (p : W → Prop) [DecidablePred p] (hp : ∀ i, p i ↔ ∃ j, e j = i) (s : ℕ) :
    kc J s = ((H.cliqueFinset s).filter fun S => ∀ i ∈ S, p i).card := by
  apply card_bij (fun S _ => S.map e)
  · intro S hS
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ((lift_clique H J e h).mp
      (mem_cliqueFinset_iff.mp hS)),?_⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (hp _).mpr ⟨j,rfl⟩
  · exact fun _ _ _ _ hh => map_injective e hh
  · intro S hS
    obtain ⟨hS,hpS⟩ := mem_filter.mp hS
    let R := univ.filter (fun j => e j ∈ S)
    have hm : R.map e = S := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact (mem_filter.mp hj).2
      · intro hi
        obtain ⟨j,rfl⟩ := (hp _).mp (hpS _ hi)
        exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    refine ⟨R,mem_cliqueFinset_iff.mpr ((lift_clique H J e h).mpr ?_),hm⟩
    rw [hm]
    exact mem_cliqueFinset_iff.mp hS

theorem count_extensions (u : W) (t : ℕ) :
    ((H.cliqueFinset t).filter fun S => ∀ v ∈ S, H.Adj u v).card =
    ((H.cliqueFinset (t+1)).filter fun S => u ∈ S).card := by
  refine card_bij' (fun S _ => insert u S) (fun S _ => S.erase u) ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨hc,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hc).insert ha),
      mem_insert_self ..⟩
  · intro S h
    obtain ⟨hc,hu⟩ := mem_filter.mp h
    have hh := mem_cliqueFinset_iff.mp hc
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (hh.erase_of_mem hu),?_⟩
    intro v hv
    exact hh.1 hu (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm
  · exact fun S h => erase_insert fun hu => (mem_filter.mp h).2 u hu |>.ne rfl
  · exact fun S h => insert_erase (mem_filter.mp h).2

theorem kc_split (u : W) (t : ℕ) :
    kc H (t+1) =
      ((H.cliqueFinset (t+1)).filter fun S => ∀ v ∈ S, v ≠ u).card +
      ((H.cliqueFinset t).filter fun S => ∀ v ∈ S, H.Adj u v).card := by
  rw [count_extensions]
  have em : ((H.cliqueFinset (t+1)).filter fun S => ∀ v ∈ S, v ≠ u) =
      (H.cliqueFinset (t+1)).filter fun S => u ∉ S := by
    ext S
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun hh hu => hh _ hu rfl, fun hu v hv huv => hu (huv ▸ hv)⟩
  rw [em]
  symm
  exact (Nat.add_comm ..).trans (card_filter_add_card_filter_not (s := H.cliqueFinset (t+1)) (fun S => u ∈ S))

theorem kc_induce (u : W) (t : ℕ) :
    kc H (t+1) = kc (H.induce ({u}ᶜ : Set W)) (t+1) +
      kc (H.induce (H.neighborSet u)) t := by
  rw [kc_split H u t]
  congr 1
  · symm
    exact kc_lift H (H.induce ({u}ᶜ : Set W)) (.subtype _) (fun _ _ => Iff.rfl) (· ≠ u)
      (fun i => ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨⟨j,hj⟩,rfl⟩; exact hj⟩) _
  · symm
    exact kc_lift H (H.induce (H.neighborSet u)) (.subtype _) (fun _ _ => Iff.rfl) (H.Adj u)
      (fun i => ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨⟨j,hj⟩,rfl⟩; exact hj⟩) _

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
theorem delete_free (u : W) {r : ℕ} (hf : H.CliqueFree r) :
    (H.induce ({u}ᶜ : Set W)).CliqueFree r := by
  intro S hS
  exact hf _ ((isNClique_induce_iff _ _ _).mp hS)

omit [Fintype W] [DecidableRel H.Adj] in
theorem link_free (u : W) {r : ℕ} (hf : H.CliqueFree (r+1)) :
    (H.induce (H.neighborSet u)).CliqueFree r := by
  intro S hS
  apply hf _ (((isNClique_induce_iff _ _ _).mp hS).insert (a := u) ?_)
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  exact i.property

def cutoff (n r : ℕ) := n - n / r

theorem cutoff_mono {r : ℕ} (_hr : 0 < r) : Monotone (fun n => cutoff n r) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold cutoff
  rw [Nat.succ_div]
  split <;> omega

theorem cutoff_lower {r n s : ℕ} (hr : s < r) (hn : s ≤ n) : s ≤ cutoff n r := by
  have h := cutoff_mono (r := r) (by omega) hn
  simpa [cutoff,Nat.div_eq_of_lt hr] using h

def skipBlock (b j : ℕ) := j % b + 1 + j / b * (b+1)

theorem skipBlock_mod {b : ℕ} (hb : 0 < b) (j : ℕ) :
    skipBlock b j % (b+1) = j % b + 1 := by
  rw [skipBlock,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.mod_lt j hb))]

theorem skipBlock_rank {b : ℕ} (hb : 0 < b) (j : ℕ) :
    cutoff (skipBlock b j - 1) (b+1) = j := by
  have h : skipBlock b j - 1 = j % b + j / b * (b+1) := by unfold skipBlock; omega
  rw [cutoff,h,Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt (Nat.mod_lt j hb)),zero_add,Nat.mul_add,mul_one]
  have hd := Nat.mod_add_div j b
  rw [mul_comm b] at hd
  omega

theorem skipBlock_inv {b i : ℕ} (hb : 0 < b) (hi : i % (b+1) ≠ 0) :
    skipBlock b (cutoff (i-1) (b+1)) = i := by
  have h := Nat.mod_add_div i (b+1)
  have hm : i % (b+1) < b+1 := Nat.mod_lt i (by omega)
  rw [mul_comm (b+1)] at h
  let t := i % (b+1) - 1
  have ht : t < b := by unfold t; omega
  have hd : i - 1 = t + i / (b+1) * (b+1) := by unfold t; omega
  have he : cutoff (i-1) (b+1) = t + i/(b+1)*b := by
    rw [cutoff,hd,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega : t < b+1),
      zero_add,Nat.mul_add,mul_one]
    omega
  rw [he,skipBlock,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ hb,
    Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht,zero_add]
  unfold t
  omega

def denseEmb (n b : ℕ) (hb : 0 < b) : Fin (cutoff n (b+1)) ↪ Fin (n+1) where
  toFun j := ⟨skipBlock b j, by
    by_contra! hk
    have h := cutoff_mono (r := b+1) (by omega) (show n ≤ skipBlock b j - 1 by omega)
    dsimp only at h
    rw [skipBlock_rank hb] at h
    exact (Nat.not_le_of_lt j.isLt) h⟩
  inj' := by
    intro j k h
    have h' : skipBlock b j = skipBlock b k := congrArg Fin.val h
    apply Fin.ext
    rw [← skipBlock_rank hb j,h',skipBlock_rank hb]

theorem denseEmb_range (n b : ℕ) (hb : 0 < b) (i : Fin (n+1)) :
    (turanGraph (n+1) (b+1)).Adj 0 i ↔ ∃ j, denseEmb n b hb j = i := by
  rw [turanGraph_adj,Fin.val_zero,Nat.zero_mod]
  constructor
  · intro hi
    have h0 : 0 < i.val := by
      by_contra! h
      exact hi (by rw [Nat.eq_zero_of_le_zero h,Nat.zero_mod])
    have hk : cutoff (i.val-1) (b+1) < cutoff n (b+1) := by
      have h := cutoff_mono (r := b+1) (by omega) (show i.val ≤ n by omega)
      refine lt_of_lt_of_le ?_ h
      have hn : ¬ b+1 ∣ i.val := fun hd => hi (Nat.mod_eq_zero_of_dvd hd).symm
      have he := Nat.succ_div (a := i.val-1) (b := b+1)
      rw [Nat.sub_add_cancel h0,ite_eq_right hn] at he
      have hv := Nat.div_le_self (i.val - 1) (b+1)
      change cutoff (i.val-1) (b+1) < cutoff i.val (b+1)
      unfold cutoff
      rw [he]
      omega
    exact ⟨⟨_,hk⟩,Fin.ext (skipBlock_inv hb (Ne.symm hi))⟩
  · rintro ⟨j,rfl⟩
    change 0 ≠ skipBlock b j % (b+1)
    rw [skipBlock_mod hb]
    omega

theorem turan_split (n b t : ℕ) (hb : 0 < b) :
    kc (turanGraph (n+1) (b+1)) (t+1) =
    kc (turanGraph n (b+1)) (t+1) +
    kc (turanGraph (cutoff n (b+1)) b) t := by
  rw [kc_split _ 0]
  congr 1
  · symm
    apply kc_lift _ _ (Fin.succEmb n) _ _ (fun _ => Fin.exists_succ_eq.symm)
    intro i j
    change i.val % (b+1) ≠ j.val % (b+1) ↔ (i.val+1) % (b+1) ≠ (j.val+1) % (b+1)
    apply not_congr
    exact ⟨Nat.ModEq.add_right 1, Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)⟩
  · symm
    apply kc_lift _ _ (denseEmb n b hb) _ _ (denseEmb_range n b hb)
    intro i j
    change i.val % b ≠ j.val % b ↔ skipBlock b i % (b+1) ≠ skipBlock b j % (b+1)
    rw [skipBlock_mod hb,skipBlock_mod hb]
    omega

theorem kc_two_aux (n : ℕ) : ∀ {A : Type} [Fintype A] [DecidableEq A] (Q : SimpleGraph A)
    [DecidableRel Q.Adj], Fintype.card A = n → kc Q 2 = Q.edgeFinset.card := by
  induction n with
  | zero =>
    intro A fa da Q dq hn
    rw [kc_zero_big Q (by omega : Fintype.card A < 2)]
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hn
    have h := Q.sum_degrees_eq_twice_card_edges
    symm
    simpa using h.symm
  | succ n ih =>
    intro A fa da Q dq hn
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let u := Classical.arbitrary A
    have hh : Fintype.card ({u}ᶜ : Set A) = n := by rw [Fintype.card_compl_set,hn]; simp
    rw [kc_induce Q u 1,ih _ hh,kc_one,Q.card_neighborSet_eq_degree,
      card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
    exact Nat.sub_add_cancel (Q.degree_le_card_edgeFinset u)

theorem kc_two : kc H 2 = H.edgeFinset.card := kc_two_aux _ H rfl

theorem turan_succ (n b : ℕ) (hb : 0 < b) :
    turanNumber (n+1) (b+1) = turanNumber n (b+1) + cutoff n (b+1) := by
  have h := turan_split n b 1 hb
  rw [kc_two,kc_two,kc_one,Fintype.card_fin] at h
  exact h

omit [DecidableEq W] in
theorem min_le_cut {n b : ℕ} (hcard : Fintype.card W = n+1) (hf : H.CliqueFree (b+1+1)) :
    H.minDegree ≤ cutoff n (b+1) := by
  have hdeg : (n+1) * H.minDegree ≤ 2 * H.edgeFinset.card := by
    have h := sum_le_sum (s := univ) (fun i _ => H.minDegree_le_degree i)
    rwa [H.sum_degrees_eq_twice_card_edges,sum_const,card_univ,smul_eq_mul,hcard] at h
  have hed := hf.card_edgeFinset_le
  rw [hcard] at hed
  have ht := mul_turanNumber_le (n := n+1) (r := b+1)
  rw [Nat.add_sub_cancel] at ht
  have hd : (b+1) * H.minDegree ≤ b * (n+1) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < n+1)
    calc
      _ = (b+1)*((n+1)*H.minDegree) := by ring
      _ ≤ (b+1)*(2*turanNumber (n+1) (b+1)) :=
        Nat.mul_le_mul_left _ (hdeg.trans (Nat.mul_le_mul_left _ hed))
      _ = 2*(b+1)*turanNumber (n+1) (b+1) := by ring
      _ ≤ _ := by convert ht using 1; ring
  unfold cutoff
  have hdv := Nat.div_mul_le_self n (b+1)
  have hx : H.minDegree + n / (b+1) < n+1 := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ b+1)
    nlinarith
  omega

theorem turan_pos (n r t : ℕ) (ht : t ≤ n) (hr : t ≤ r) :
    0 < kc (turanGraph n r) t := by
  let e : Fin t ↪ Fin n := Fin.castLEEmb ht
  apply card_pos.mpr
  refine ⟨univ.map e,mem_cliqueFinset_iff.mpr ⟨?_,by simp⟩⟩
  intro i hi j hj hij
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  obtain ⟨b,_,rfl⟩ := mem_map.mp hj
  change a.val % r ≠ b.val % r
  rw [Nat.mod_eq_of_lt (a.isLt.trans_le hr),Nat.mod_eq_of_lt (b.isLt.trans_le hr)]
  exact fun h => hij (congrArg e (Fin.ext h))

theorem zykov_aux (n : ℕ) :
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Q : SimpleGraph A)
      [DecidableRel Q.Adj] (r s : ℕ), Q.CliqueFree (r+1) → Fintype.card A ≤ n → 1 ≤ s → s ≤ r →
    kc Q s ≤ kc (turanGraph n r) s ∧
    (s ≤ n → (Fintype.card A < n ∨ (2 ≤ s ∧ Q.edgeFinset.card < turanNumber n r)) →
      kc Q s < kc (turanGraph n r) s) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A fa da Q dq r s hf hn hs hr
    by_cases hsn : n < s
    · rw [kc_zero_big Q (by omega)]
      exact ⟨Nat.zero_le _,fun h => False.elim (by omega)⟩
    by_cases hs1 : s = 1
    · subst s
      rw [kc_one,kc_one,Fintype.card_fin]
      exact ⟨hn, by omega⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hb : 0 < b := by omega
    have hsmall : cutoff n (b+1) < n+1 := Nat.lt_succ_of_le (Nat.sub_le ..)
    have hbig : t ≤ cutoff n (b+1) := cutoff_lower (by omega) (by omega)
    rw [turan_split n b t hb]
    rcases lt_or_eq_of_le hn with hlt|he
    · have h₁ := (ih n (by omega) Q _ _ hf (by omega) hs hr).1
      have h₂ := turan_pos _ b t hbig (by omega)
      have hlt' := Nat.lt_add_of_pos_right h₂ (n := kc (turanGraph n (b+1)) (t+1))
      exact ⟨h₁.trans hlt'.le,fun _ _ => lt_of_le_of_lt h₁ hlt'⟩
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u,hu⟩ := Q.exists_minimal_degree_vertex
    have hd : Q.degree u ≤ cutoff n (b+1) := hu ▸ min_le_cut Q he hf
    have hdel : Fintype.card ({u}ᶜ : Set A) = n := by rw [Fintype.card_compl_set,he]; simp
    have hnbr : Fintype.card (Q.neighborSet u) ≤ cutoff n (b+1) := by
      rw [Q.card_neighborSet_eq_degree]
      exact hd
    obtain ⟨a,a'⟩ := ih n (by omega) _ _ _ (delete_free Q u hf) hdel.le hs hr
    obtain ⟨c,c'⟩ := ih _ hsmall _ b t (link_free Q u hf) hnbr (by omega) (by omega)
    rw [kc_induce Q u t]
    refine ⟨Nat.add_le_add a c,?_⟩
    intro _ hstrict
    rcases lt_or_eq_of_le hd with hd'|hd'
    · exact Nat.add_lt_add_of_le_of_lt a (c' hbig (Or.inl (by
        rw [Q.card_neighborSet_eq_degree]; exact hd')))
    · have qe : Q.edgeFinset.card < turanNumber (n+1) (b+1) := (hstrict.resolve_left (by omega)).2
      have hne := qe
      rw [turan_succ n b hb] at qe
      have qd := Q.degree_le_card_edgeFinset u
      have fd : (Q.induce ({u}ᶜ : Set A)).edgeFinset.card < turanNumber n (b+1) := by
        rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
        omega
      by_cases htn : t+1 ≤ n
      · exact Nat.add_lt_add_of_lt_of_le (a' htn (Or.inr ⟨by omega,fd⟩)) c
      · have hdv : n = cutoff n (b+1) := by omega
        have hall (v : A) : Q.degree v = n := by
          have l := Q.minDegree_le_degree v
          have k := Q.degree_lt_card_verts v
          omega
        have hsum := Q.sum_degrees_eq_twice_card_edges
        simp only [hall,sum_const,card_univ,smul_eq_mul,he] at hsum
        let T := turanGraph (n+1) (b+1)
        have hh : ∑ v, T.degree v ≤ ∑ _v : Fin (n+1), n :=
          sum_le_sum fun v _ => Nat.le_of_lt_succ (by simpa using T.degree_lt_card_verts v)
        rw [T.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
        change 2 * turanNumber (n+1) (b+1) ≤ _ at hh
        change (n+1)*n = 2 * Q.edgeFinset.card at hsum
        exact False.elim ((not_le_of_gt (Nat.mul_lt_mul_of_pos_left hne (by decide : 0 < 2))) (hh.trans_eq hsum))

theorem zykov_strict {r s : ℕ} (hf : H.CliqueFree (r+1)) (hs : 2 ≤ s) (hsr : s ≤ r)
    (hsn : s ≤ Fintype.card W) (hne : ¬ Nonempty (H ≃g turanGraph (Fintype.card W) r)) :
    kc H s < kc (turanGraph (Fintype.card W) r) s := by
  have he : H.edgeFinset.card < turanNumber (Fintype.card W) r := by
    by_contra! h
    apply hne
    apply (isTuranMaximal_iff_nonempty_iso_turanGraph (by omega : 0 < r)).mp
    exact ⟨hf,fun _ _ hk => hk.card_edgeFinset_le.trans h⟩
  exact (zykov_aux _ H r s hf le_rfl (by omega) hsr).2 hsn (Or.inr ⟨hs,he⟩)

def claim_1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ), H.cliqueNum = r → ¬ Nonempty (H ≃g turanGraph (Fintype.card W) r) →
    ∀ s, 2 ≤ s → s ≤ r → kc H s < kc (turanGraph (Fintype.card W) r) s

theorem prove_claim_1 : claim_1 := by
  intro A fa da Q dq r hq hne s hs hsr
  subst r
  have hn := Q.cliqueNum_le_natCard
  rw [Nat.card_eq_fintype_card] at hn
  refine zykov_strict Q ?_ hs hsr (hsr.trans hn) hne
  intro S hS
  have hh := hS.isClique.card_le_cliqueNum (t := S)
  rw [hS.card_eq] at hh
  omega

noncomputable def kw (x : W → ℝ) (s : ℕ) : ℝ :=
  ∑ S ∈ H.cliqueFinset s, ∑ v ∈ S, x v

theorem kw_one (x : W → ℝ) : kw H x 1 = ∑ i, x i := by
  rw [kw,cliques_one,sum_image]
  · simp
  · intro i _ j _ hij
    simpa using hij

theorem kw_succ (x : W → ℝ) (s : ℕ) :
    kw H x (s+1) =
      ∑ S ∈ H.cliqueFinset s, ∑ v : W, if ∀ u ∈ S, H.Adj v u then x v else 0 := by
  have he (S : Finset W) : ∑ v ∈ S, x v = ∑ v : W, if v ∈ S then x v else 0 := by
    rw [← sum_filter]
    simp
  unfold kw
  simp_rw [he]
  rw [sum_comm, sum_comm (s := H.cliqueFinset s)]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,← sum_filter,sum_const,sum_const,count_extensions]

omit [Fintype W] [DecidableEq W] in
theorem count_on (u : W) (S : Finset W) :
    ((S.filter (H.Adj u)).card : ℝ) = ∑ i ∈ S, if H.Adj i u then (1:ℝ) else 0 := by
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : H.Adj i u
  · simp [h,h.symm]
  · simp [h,show ¬H.Adj u i from fun a => h a.symm]

omit [DecidableEq W] in
theorem weight_row (x : W → ℝ) (S : Finset W) :
    ∑ i ∈ S, (H.adjMatrix ℝ *ᵥ x) i =
      ∑ v, ((S.filter (H.Adj v)).card : ℝ) * x v := by
  simp_rw [count_on,Finset.sum_mul,mulVec,dotProduct,adjMatrix_apply]
  rw [sum_comm]

theorem kw_step (x : W → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (a : ℝ)
    (he : H.adjMatrix ℝ *ᵥ x = a • x) (s : ℕ) :
    a * kw H x s ≤ (s - 1 : ℝ) * kc H s + kw H x (s+1) := by
  rw [kw_succ,kw,mul_sum]
  have cc : (s - 1 : ℝ) * kc H s = ∑ _ ∈ H.cliqueFinset s, (s - 1 : ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm,kc]
  rw [cc,← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have hcard := (mem_cliqueFinset_iff.mp hS).card_eq
  have cd : (s - 1 : ℝ) = ∑ v, (s - 1 : ℝ) * x v := by rw [← mul_sum,hs,mul_one]
  have cw := weight_row H x S
  rw [he] at cw
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at cw
  rw [cw,cd,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  split
  next h =>
    rw [card_filter_eq_iff.mpr h,hcard]
    exact le_of_eq (by ring)
  next h =>
    have lt := (card_filter_le S (H.Adj v)).lt_of_ne (mt card_filter_eq_iff.mp h)
    rw [hcard] at lt
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (by exact_mod_cast lt)) (hx v)

noncomputable def clSum (r : ℕ) (x : ℝ) : ℝ :=
  ∑ s ∈ Icc 2 r, ((s:ℝ) - 1) * kc H s * x^(r-s)

theorem clSum_succ (r : ℕ) (a : ℝ) :
    clSum H (r+1) a = a * clSum H r a + (r : ℝ) * kc H (r+1) := by
  by_cases h : r = 0
  · subst r
    simp [clSum]
  have hI : Icc 2 (r+1) = insert (r+1) (Icc 2 r) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [clSum,clSum,hI,sum_insert (by simp),mul_sum]
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro s hs
    obtain ⟨_,hs'⟩ := mem_Icc.mp hs
    rw [show r+1-s = r-s+1 by omega,pow_succ]
    ring
  · simp

theorem poly_step (x : W → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (a : ℝ)
    (ha : 0 ≤ a) (he : H.adjMatrix ℝ *ᵥ x = a • x) (r : ℕ) :
    a ^ r ≤ clSum H r a + kw H x (r+1) := by
  induction r with
  | zero => simp [clSum,kw_one,hs]
  | succ r ih =>
    have hh := kw_step H x hx hs a he (r+1)
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh
    rw [pow_succ',clSum_succ,add_assoc]
    exact (mul_le_mul_of_nonneg_left ih ha).trans (by rw [mul_add]; exact add_le_add_right hh _)

theorem nik_poly {r : ℕ} (hf : G.CliqueFree (r+1)) :
    mu G ^ r ≤ clSum G r (mu G) := by
  obtain ⟨x,hx,hs,he⟩ := perron G
  have hh := poly_step G x hx hs _ (mu_nonneg G) he r
  simpa only [kw,hf.cliqueFinset,sum_empty,add_zero] using hh

def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), 0 < r → G.CliqueFree (r+1) →
    mu G ^ r ≤ clSum G r (mu G)

theorem prove_claim_2 : claim_2 := fun _ _ _ _ G _ _ _ hf => nik_poly G hf

theorem signed_minor (n r : ℕ) (S : Finset (Fin n)) :
    let H := turanGraph n r
    let M := (H.adjMatrix ℝ).submatrix (fun i : S => i.val) (fun i : S => i.val)
    (-1:ℝ)^S.card * M.det = if H.IsClique S then 1 - (S.card : ℝ) else 0 := by
  intro T M
  split
  next hc =>
    let u := fun _ : S => (-1:ℝ)
    let v := fun _ : S => (1:ℝ)
    have hm : -M = (1 : Matrix S S ℝ) + replicateCol Unit u * replicateRow Unit v := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [M,T,adjMatrix_apply,Matrix.mul_apply,u,v]
      · have h := hc i.property j.property (fun eq => hij (Subtype.ext eq))
        simp [M,adjMatrix_apply,h,Matrix.mul_apply,u,v,hij]
    rw [← Fintype.card_coe (s := S),← det_neg,hm,det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,u,v,sub_eq_add_neg]
  next hc =>
    rw [isClique_iff,Set.Pairwise] at hc
    push Not at hc
    obtain ⟨i,hi,j,hj,hij,ha⟩ := hc
    have h : i.val % r = j.val % r := not_ne_iff.mp (mt turanGraph_adj.mpr ha)
    have he : M ⟨i,hi⟩ = M ⟨j,hj⟩ := by
      ext k
      simp only [M,T,submatrix_apply,adjMatrix_apply,turanGraph_adj,h]
    rw [det_zero_of_row_eq (fun eq => hij (congrArg Subtype.val eq)) he,mul_zero]

theorem turan_coeff (n r k : ℕ) (hk : k ≤ n) :
    ((turanGraph n r).adjMatrix ℝ).charpoly.coeff (n-k) =
      (1-(k:ℝ)) * kc (turanGraph n r) k := by
  let T := turanGraph n r
  have h := charpoly_coeff_eq_sum_minors (T.adjMatrix ℝ) k (by simpa)
  rw [Fintype.card_fin,mul_sum] at h
  rw [h]
  have hf : ((powersetCard k (univ : Finset (Fin n))).filter fun s : Finset (Fin n) => T.IsClique s) =
      T.cliqueFinset k := by
    ext s
    simp [mem_powersetCard,mem_cliqueFinset_iff,isNClique_iff,and_comm]
  calc
    _ = ∑ s ∈ powersetCard k (univ : Finset (Fin n)), if T.IsClique s then 1 - (k:ℝ) else 0 := by
      apply sum_congr rfl
      intro s hs
      have hsk := (mem_powersetCard.mp hs).2
      simpa only [hsk] using signed_minor n r s
    _ = _ := by rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_comm]; rfl

open Polynomial

omit [Nonempty V] in
theorem char_at (x : ℝ) :
    (G.adjMatrix ℝ).charpoly.eval x =
    ∏ i, (x - (G.isHermitian_adjMatrix ℝ).eigenvalues i) := by
  have h := G.isHermitian_adjMatrix ℝ
  conv_lhs => rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply,charpoly_mul_comm,
    ← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul,charpoly_diagonal]
  rw [eval_prod]
  simp

theorem char_pos {x : ℝ} (hx : mu G < x) : 0 < (G.adjMatrix ℝ).charpoly.eval x := by
  rw [char_at]
  exact prod_pos fun i _ => sub_pos.mpr ((mu_bound G i).trans_lt hx)

theorem char_nonneg {x : ℝ} (hx : mu G ≤ x) : 0 ≤ (G.adjMatrix ℝ).charpoly.eval x := by
  rw [char_at]
  exact prod_nonneg fun i _ => sub_nonneg.mpr ((mu_bound G i).trans hx)

theorem char_mu : (G.adjMatrix ℝ).charpoly.eval (mu G) = 0 := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues
  rw [char_at]
  exact prod_eq_zero hi (sub_eq_zero.mpr he)

theorem turan_eval (n r : ℕ) (hn : 0 < n) (x : ℝ) :
    ((turanGraph n r).adjMatrix ℝ).charpoly.eval x = x^n - clSum (turanGraph n r) n x := by
  let T := turanGraph n r
  rw [eval_eq_sum_range,charpoly_natDegree_eq_dim,Fintype.card_fin,← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑ j ∈ range (n+1), (1 - (j:ℝ)) * kc T j * x^(n-j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [turan_coeff n r j (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := by
      rw [← sum_range_add_sum_Ico _ (show 2 ≤ n+1 by omega),sum_range_succ,sum_range_one]
      have hi : Ico 2 (n+1) = Icc 2 n := by ext; simp
      rw [hi]
      simp only [Nat.cast_zero,sub_zero,kc_zero,Nat.cast_one,mul_one,one_mul,Nat.sub_zero,
        sub_self,zero_mul,add_zero]
      rw [sub_eq_add_neg,clSum,← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      unfold T
      ring

theorem clSum_scale {a b : ℕ} (hab : a ≤ b) (hf : H.CliqueFree (a+1)) (x : ℝ) :
    clSum H b x = x^(b-a) * clSum H a x := by
  unfold clSum
  rw [mul_sum]
  symm
  calc
    _ = ∑ s ∈ Icc 2 a, ((s:ℝ)-1)*kc H s*x^(b-s) := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨_,hs⟩ := mem_Icc.mp hs
      rw [show b-s = (b-a)+(a-s) by omega,pow_add]
      ring
    _ = _ := by
      apply sum_subset (Icc_subset_Icc_right hab)
      intro i hi hn
      have hf' := hf.mono (n := i) (by simp only [mem_Icc] at hi hn; omega)
      simp [kc,hf'.cliqueFinset]

theorem turan_factor {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hle : r ≤ n) (x : ℝ) :
    ((turanGraph n r).adjMatrix ℝ).charpoly.eval x =
    x^(n-r) * (x^r - clSum (turanGraph n r) r x) := by
  rw [turan_eval n r hn,clSum_scale _ hle (turanGraph_cliqueFree hr),mul_sub,← pow_add,
    Nat.sub_add_cancel hle]

theorem turan_mu_pos {n r : ℕ} [NeZero n] (hn : 2 ≤ n) (hr : 2 ≤ r) :
    0 < mu (turanGraph n r) := by
  have hp := turan_pos n r 2 hn hr
  rw [kc_two] at hp
  exact lt_of_lt_of_le (by positivity) (avg_le (turanGraph n r))

theorem turan_root {n r : ℕ} [NeZero n] (hr : 0 < r) (hle : r ≤ n) :
    IsGreatest {x : ℝ | x^r = clSum (turanGraph n r) r x} (mu (turanGraph n r)) := by
  let T := turanGraph n r
  have hn : 0 < n := hr.trans_le hle
  constructor
  · change mu T ^ r = clSum T r (mu T)
    by_cases hr1 : r = 1
    · subst r
      have hh := nik_poly T (turanGraph_cliqueFree (by decide : 0 < 1))
      simp [clSum] at hh ⊢
      exact le_antisymm hh (mu_nonneg T)
    have hz := char_mu T
    rw [turan_factor hn hr hle] at hz
    have hpos := turan_mu_pos (n := n) (r := r) (by omega) (by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hpos.ne'))
  · intro x hx
    change x^r = clSum T r x at hx
    by_contra! h
    have hp := char_pos T h
    rw [turan_factor hn hr hle,hx,sub_self,mul_zero] at hp
    exact lt_irrefl _ hp

omit [DecidableEq W] in
theorem r_two {r : ℕ} (hr : 0 < r) (hf : H.CliqueFree (r+1))
    (hne : ¬ Nonempty (H ≃g turanGraph (Fintype.card W) r)) : 2 ≤ r := by
  by_contra! h
  have he : r = 1 := by omega
  subst r
  apply hne
  apply (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 1)).mp
  refine ⟨hf,?_⟩
  intro Q dq hq
  exact card_le_card (edgeFinset_mono (le_trans (le_of_eq (cliqueFree_two.mp hq)) bot_le))

theorem strict_poly {r : ℕ} (hr : 0 < r) (hle : r ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    mu G ^ r < clSum (turanGraph (Fintype.card V) r) r (mu G) := by
  have hr2 := r_two G hr hf hne
  apply lt_of_le_of_lt (nik_poly G hf)
  unfold clSum
  apply sum_lt_sum
  · intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    have hc := zykov_strict G hf hi₁ hi₂ (hi₂.trans hle) hne
    have h0 : 0 ≤ (i:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ i))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hc.le) h0)
      (pow_nonneg (mu_nonneg G) _)
  · refine ⟨r,mem_Icc.mpr ⟨hr2,le_rfl⟩,?_⟩
    have hc := zykov_strict G hf hr2 le_rfl hle hne
    rw [Nat.sub_self,pow_zero,mul_one,mul_one]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hc)
      (sub_pos.mpr (by exact_mod_cast (by omega : 1 < r)))

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), 0 < r → r ≤ Fintype.card V → G.CliqueFree (r+1) →
    ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r) →
    mu G ^ r < clSum (turanGraph (Fintype.card V) r) r (mu G)

theorem prove_claim_3 : claim_3 := fun _ _ _ _ G _ _ hr hl hf h => strict_poly G hr hl hf h

def claim_4 : Prop :=
  ∀ (n : ℕ) [NeZero n] (r : ℕ), 0 < r → r ≤ n →
    IsGreatest {x : ℝ | x^r = clSum (turanGraph n r) r x} (mu (turanGraph n r))

theorem prove_claim_4 : claim_4 := fun _ _ _ hr hl =>
  turan_root hr hl

theorem spectral_turan_small {r : ℕ} (hr : 0 < r) (hle : r ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    mu G < mu (turanGraph (Fintype.card V) r) := by
  by_contra! h
  have hr2 := r_two G hr hf hne
  have hp := lt_of_lt_of_le (turan_mu_pos (hr2.trans hle) hr2) h
  have hh := char_nonneg (turanGraph (Fintype.card V) r) h
  rw [turan_factor (hr.trans_le hle) hr hle] at hh
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg (pow_pos hp _)
    (sub_neg.mpr (strict_poly G hr hle hf hne)))

theorem mu_congr (R S : SimpleGraph V) [dr : DecidableRel R.Adj] [ds : DecidableRel S.Adj]
    (h : R = S) : mu R = mu S := by
  subst S
  cases Subsingleton.elim dr ds
  rfl

theorem spectral_turan {r : ℕ} (hr : 0 < r) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    mu G < mu (turanGraph (Fintype.card V) r) := by
  rcases le_or_gt r (Fintype.card V) with hl|hl
  · exact spectral_turan_small G hr hl hf hne
  have ht : turanGraph (Fintype.card V) r = turanGraph (Fintype.card V) (Fintype.card V) :=
    (turanGraph_eq_top.mpr (Or.inr hl.le)).trans (turanGraph_eq_top.mpr (Or.inr le_rfl)).symm
  have hn : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) (Fintype.card V)) := by
    rwa [ht] at hne
  have hi := spectral_turan_small G Fintype.card_pos le_rfl
    (cliqueFree_of_card_lt (Nat.lt_succ_self _)) hn
  have htmu := mu_congr (turanGraph (Fintype.card V) r)
    (turanGraph (Fintype.card V) (Fintype.card V)) ht
  exact hi.trans_eq htmu.symm

def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), 0 < r → G.CliqueFree (r+1) →
    ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r) →
    mu G < mu (turanGraph (Fintype.card V) r)

theorem prove_claim_5 : claim_5 := fun _ _ _ _ G _ _ hr hf h => spectral_turan G hr hf h

def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), 0 < r → G.Colorable r →
    ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r) →
    mu G < mu (turanGraph (Fintype.card V) r)

theorem prove_claim_6 : claim_6 := fun _ _ _ _ G _ r hr hc h =>
  spectral_turan G hr (hc.cliqueFree (Nat.lt_succ_self r)) h

theorem wilf_colored {r : ℕ} (hr : 0 < r) (f : V → Fin r)
    (hc : ∀ i j, G.Adj i j → f i ≠ f j) :
    mu G ≤ (1 - 1/(r:ℝ)) * Fintype.card V := by
  obtain ⟨x,hx,hs,he⟩ := perron G
  let y (c : Fin r) := ∑ i : V with f i = c, x i
  have sy : ∑ c, y c = 1 := (sum_fiberwise univ f x).trans hs
  have sqy := sq_sum_le_card_mul_sum_sq (s := univ) (f := y)
  rw [sy,one_pow,card_univ,Fintype.card_fin,mul_comm] at sqy
  have sqx := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
  rw [hs,one_pow,card_univ] at sqx
  have up (i : V) : mu G * x i ≤ 1 - y (f i) := by
    have hi := congrFun he i
    rw [adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at hi
    have h := sum_filter_add_sum_filter_not univ (fun j => f j = f i) x
    rw [hs] at h
    rw [← hi,← h,add_sub_cancel_left]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hx j)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hc _ _ ((G.mem_neighborFinset i j).mp hj).symm⟩
  have hdot : ∑ i, y (f i) * x i = ∑ c, (y c)^2 := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun c _ => ?_
    conv_rhs => rw [sq]; rhs; unfold y
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have hsum : mu G * ∑ i, (x i)^2 ≤ 1 - ∑ c, (y c)^2 := by
    rw [mul_sum,← hdot,← hs,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    simpa only [sq,← mul_assoc,sub_mul,one_mul] using mul_le_mul_of_nonneg_right (up i) (hx i)
  have hy : 1 / (r:ℝ) ≤ ∑ c, (y c)^2 := (div_le_iff₀ (by positivity)).mpr sqy
  calc
    _ ≤ mu G * ((Fintype.card V:ℝ) * ∑ i, x i ^ 2) := by
      simpa using mul_le_mul_of_nonneg_left sqx (mu_nonneg G)
    _ = (mu G * ∑ i, x i ^ 2) * Fintype.card V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsum.trans (sub_le_sub_left hy _)) (by positivity)

def claim_7 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), 0 < r → G.CliqueFree (r+1) →
    mu G ≤ (1 - 1/(r:ℝ)) * Fintype.card V

theorem prove_claim_7 : claim_7 := by
  intro V fv nv dv G dg r hr hf
  by_cases h : Nonempty (G ≃g turanGraph (Fintype.card V) r)
  · obtain ⟨e⟩ := h
    exact wilf_colored G hr (fun i => ⟨(e i).val % r, Nat.mod_lt _ hr⟩)
      (fun _ _ hij he => turanGraph_adj.mp (e.map_adj_iff.mpr hij) (congrArg Fin.val he))
  · apply le_trans (spectral_turan G hr hf h).le
    simpa only [Fintype.card_fin] using wilf_colored (turanGraph (Fintype.card V) r) hr
      (fun i => ⟨i.val % r, Nat.mod_lt _ hr⟩)
      (fun _ _ hij he => turanGraph_adj.mp hij (congrArg Fin.val he))

def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], mu G ≥ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V

theorem prove_claim_8 : claim_8 := fun _ _ _ _ G _ => avg_le G

def claim_9 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], mu G ^ 2 ≥ (1 / (Fintype.card V : ℝ)) * ∑ i, (G.degree i : ℝ)^2

theorem prove_claim_9 : claim_9 := fun _ _ _ _ G _ => hofmeister G

def high (H : SimpleGraph W) [DecidableRel H.Adj] : Finset W :=
  univ.filter fun i => H.degree i = H.maxDegree

def gapOne (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  H.maxDegree = H.minDegree + 1

def subregular (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  gapOne H ∧ ((high H).card = 1 ∨ Fintype.card W - (high H).card = 1)

noncomputable def meanD (H : SimpleGraph W) [DecidableRel H.Adj] : ℝ :=
  2 * (H.edgeFinset.card : ℝ) / Fintype.card W

noncomputable def varSum (H : SimpleGraph W) [DecidableRel H.Adj] : ℝ :=
  ∑ i, ((H.degree i : ℝ) - meanD H)^2

noncomputable def thresh (n m : ℝ) : ℝ :=
  2*m/(m+n) + n / (4*(m+n)^2)

def strongBound : Prop :=
  mu G - meanD G > 1/(2*(G.edgeFinset.card:ℝ) + 2*Fintype.card V)

def deltaBound : Prop :=
  mu G - meanD G > 1/((Fintype.card V:ℝ) * G.maxDegree + 2*Fintype.card V)

omit [Nonempty V] [DecidableEq V] in
theorem var_formula : varSum G = ∑ i, (G.degree i : ℝ)^2 -
    (Fintype.card V:ℝ)*(meanD G)^2 := by
  have h : 2 * (G.edgeFinset.card:ℝ) = (Fintype.card V:ℝ) * meanD G := by
    by_cases hn : Fintype.card V = 0
    · have hh := degree_sum G
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      rw [← hh,hn]
      simp
    unfold meanD
    field_simp
  unfold varSum
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    degree_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [h]
  ring

theorem hof_chain :
    Real.sqrt (1 / (Fintype.card V : ℝ) * ∑ i, (G.degree i : ℝ)^2) ≤ mu G ∧
    (1 / (Fintype.card V : ℝ) * ∑ i, (G.degree i : ℝ)^2) =
      1 / (Fintype.card V : ℝ) * varSum G + 4*(G.edgeFinset.card:ℝ)^2/(Fintype.card V:ℝ)^2 := by
  refine ⟨(Real.sqrt_le_iff.mpr ⟨mu_nonneg G,hofmeister G⟩),?_⟩
  rw [var_formula,meanD]
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  field_simp
  ring

theorem thresh_lt_two {n m : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m) : thresh n m < 2 := by
  have hn0 : 0 < n := by linarith
  unfold thresh
  field_simp
  nlinarith

theorem thresh_iff {n m z : ℝ} (hn : 0 < n) (hm : 0 ≤ m) :
    thresh n m < z ↔ 2*m/n + 1/(2*m+2*n) < Real.sqrt (1/n*z + 4*m^2/n^2) := by
  rw [show 2*m+2*n = 2*(m+n) by ring]
  conv_rhs => rw [← not_le, Real.sqrt_le_iff, and_iff_right (by positivity),not_le]
  unfold thresh
  field_simp
  constructor
  · intro h
    linarith only [mul_lt_mul_of_pos_left h hn]
  · intro h
    by_contra! he
    linarith only [h,mul_le_mul_of_nonneg_left he hn.le]

theorem from_spread (h : thresh (Fintype.card V) G.edgeFinset.card < varSum G) :
    strongBound G := by
  have hh := (thresh_iff (by positivity : 0 < (Fintype.card V:ℝ)) (by positivity)).mp h
  rw [← (hof_chain G).2] at hh
  unfold strongBound meanD
  exact lt_sub_iff_add_lt'.mpr (hh.trans_le (hof_chain G).1)

theorem spread_two (h : G.minDegree + 2 ≤ G.maxDegree) : 2 ≤ varSum G := by
  obtain ⟨u,hu⟩ := G.exists_minimal_degree_vertex
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  have hd : (G.degree u : ℝ) + 2 ≤ G.degree v := by
    rw [hu,hv] at h
    exact_mod_cast h
  have huv : u ≠ v := fun e => by rw [e] at hd; linarith
  have ha : 2 ≤ ((G.degree u : ℝ)-meanD G)^2 + ((G.degree v : ℝ)-meanD G)^2 := by
    nlinarith [sq_nonneg ((G.degree u:ℝ) + G.degree v - 2*meanD G)]
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => ((G.degree i : ℝ)-meanD G)^2)
    (subset_univ ({u,v} : Finset V)) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair huv] at hh
  exact ha.trans hh

def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → G.minDegree + 2 ≤ G.maxDegree →
    let n := (Fintype.card V:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    varSum G ≥ 2 ∧ 2 > thresh n m ∧
    mu G ≥ Real.sqrt (1/n*∑ i, (G.degree i:ℝ)^2) ∧
    Real.sqrt (1/n*∑ i, (G.degree i:ℝ)^2) = Real.sqrt (1/n*varSum G+4*m^2/n^2) ∧
    Real.sqrt (1/n*varSum G+4*m^2/n^2) > 2*m/n+1/(2*m+2*n)

theorem prove_claim_10 : claim_10 := by
  intro V fv nv dv G dg hn h n m
  have h1 : 1 ≤ n := by unfold n; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hm : 0 ≤ m := by unfold m; positivity
  have hh := spread_two G h
  have ht := thresh_lt_two h1 hm
  exact ⟨hh,ht,(hof_chain G).1,congrArg Real.sqrt (hof_chain G).2,
    (thresh_iff (by linarith : 0 < n) hm).mp (ht.trans_le hh)⟩

omit [Nonempty V] [DecidableEq V] in
theorem low_deg (hg : gapOne G) (u : V) (h : G.degree u ≠ G.maxDegree) :
    G.degree u = G.minDegree := by
  unfold gapOne at hg
  have hn := G.minDegree_le_degree u
  have hx := G.degree_le_maxDegree u
  omega

omit [Nonempty V] [DecidableEq V] in
theorem high_prop (hg : gapOne G) :
    0 < (high G).card ∧ (high G).card < Fintype.card V := by
  unfold gapOne at hg
  by_cases hn : Nonempty V
  · obtain ⟨u,hu⟩ := G.exists_minimal_degree_vertex
    obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
    constructor
    · exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ v,hv.symm⟩⟩
    · rw [← card_univ]
      exact lt_of_le_of_ne (card_filter_le _ _) (fun h => by
        have hh := card_filter_eq_iff.mp h u (mem_univ _); omega)
  · have : IsEmpty V := not_nonempty_iff.mp hn
    simp [SimpleGraph.minDegree,SimpleGraph.maxDegree] at hg

omit [Nonempty V] [DecidableEq V] in
theorem split_degrees (hg : gapOne G) (f : ℕ → ℝ) :
    ∑ i, f (G.degree i) = ((Fintype.card V : ℝ) - (high G).card) * f G.minDegree +
      (high G).card * f G.maxDegree := by
  let L := univ.filter fun i => ¬ G.degree i = G.maxDegree
  have hL : (L.card:ℝ) = (Fintype.card V:ℝ) - (high G).card := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact_mod_cast (card_filter_add_card_filter_not (s := univ)
      (fun i => G.degree i = G.maxDegree)).trans card_univ
  rw [← sum_filter_add_sum_filter_not univ (fun i => G.degree i = G.maxDegree),
    ← hL,add_comm]
  congr 1
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => congrArg f (low_deg G hg i (mem_filter.mp hi).2)
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2

omit [Nonempty V] [DecidableEq V] in
theorem sum_gap (hg : gapOne G) : 2 * (G.edgeFinset.card:ℝ) =
    (G.minDegree:ℝ) * Fintype.card V + (high G).card := by
  rw [← degree_sum, split_degrees G hg (fun x => x), show G.maxDegree = _ from hg,
    Nat.cast_add,Nat.cast_one]
  ring

omit [DecidableEq V] in
theorem var_gap (hg : gapOne G) :
    let n := (Fintype.card V:ℝ)
    let k := ((high G).card:ℝ)
    meanD G = G.minDegree + k/n ∧
    1/n * varSum G = (n-k)/n * (k/n)^2 + k/n * ((n-k)/n)^2 ∧
    (n-k)/n * (k/n)^2 + k/n * ((n-k)/n)^2 = k*(n-k)/n^2 := by
  intro n k
  have hn : 0 < n := by unfold n; positivity
  have he : meanD G = G.minDegree + k/n := by
    rw [meanD,sum_gap G hg]
    unfold n k
    field_simp
  refine ⟨he,?_,?_⟩
  · rw [varSum,split_degrees G hg (fun d => ((d:ℝ)-meanD G)^2), he,show G.maxDegree = _ from hg,
      Nat.cast_add,Nat.cast_one]
    change 1/n * ((n-k)*((G.minDegree:ℝ)-(G.minDegree+k/n))^2+
      k*(G.minDegree+1-(G.minDegree+k/n))^2) = _
    field_simp
    ring
  · field_simp
    ring

def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ Fintype.card V → gapOne G →
    let n := (Fintype.card V:ℝ)
    let k := ((high G).card:ℝ)
    meanD G = G.minDegree + k/n ∧
    1/n * varSum G = (n-k)/n * (k/n)^2 + k/n * ((n-k)/n)^2 ∧
    (n-k)/n * (k/n)^2 + k/n * ((n-k)/n)^2 = k*(n-k)/n^2

theorem prove_claim_11 : claim_11 := fun _ _ _ G _ _ hg => var_gap G hg

def condition7 (n m k : ℝ) : Prop :=
  k*(n-k)/n^2 > 2*m/(n*(m+n)) + 1/(4*(m+n)^2)

theorem cond_equiv {n m k : ℝ} (hn : 0 < n) (hm : 0 ≤ m) :
    condition7 n m k ↔ thresh n m < k*(n-k)/n := by
  unfold condition7 thresh
  field_simp

def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → gapOne G → ¬ subregular G →
    condition7 (Fintype.card V) G.edgeFinset.card (high G).card → strongBound G

theorem prove_claim_12 : claim_12 := by
  intro V fv nv dv G dg _ hg _ hc
  apply from_spread
  rw [(cond_equiv (by positivity) (by positivity))] at hc
  have hh := (var_gap G hg).2.1.trans (var_gap G hg).2.2
  have hn : (0:ℝ) < Fintype.card V := by positivity
  apply hc.trans_eq
  field_simp at hh ⊢
  linarith

noncomputable def level (n a : ℝ) := 2 - 4*n/a + n/a^2

theorem thresh_rewrite {n m : ℝ} (hn : 0 < n) (hm : 0 ≤ m) :
    thresh n m = level n (2*m+2*n) := by
  rw [show 2*m+2*n = 2*(m+n) by ring]
  unfold thresh level
  field_simp
  ring

theorem level_strict {n a b : ℝ} (hn : 0 < n) (ha : 1 ≤ a) (hab : a < b) :
    level n a < level n b := by
  have hp : 0 < a := by linarith
  have hb : 0 < b := hp.trans hab
  have hq : 0 < 4*a*b-a-b := by nlinarith
  have hz := mul_pos (mul_pos hn (sub_pos.mpr hab)) hq
  unfold level
  field_simp
  linarith only [hz]

theorem level_mono {n a b : ℝ} (hn : 0 < n) (ha : 1 ≤ a) (hab : a ≤ b) :
    level n a ≤ level n b :=
  hab.eq_or_lt.elim (fun h => by rw [h]) (fun h => (level_strict hn ha h).le)

def claim_13 : Prop :=
  ∀ (n m k : ℝ), 4 ≤ n → 0 ≤ m → (k = 2 ∨ n-k = 2) → ¬ condition7 n m k →
    2 - 4/n = (n-2)*2/n ∧ (n-2)*2/n ≤ k*(n-k)/n ∧
    k*(n-k)/n ≤ 2*m/(m+n) + n/(4*(m+n)^2) ∧
    2*m/(m+n) + n/(4*(m+n)^2) = 2 - 2*n/(m+n) + n/(4*(m+n)^2)

theorem prove_claim_13 : claim_13 := by
  intro n m k hn hm hk hf
  have hn' : 0 < n := by linarith
  rw [cond_equiv hn' hm] at hf
  refine ⟨by field_simp; ring,?_,le_of_not_gt hf,?_⟩
  · rcases hk with h|h
    · rw [h,mul_comm (n-2)]
    · rw [h, show k = n-2 by linarith]
  · field_simp
    ring

def claim_14 : Prop :=
  ∀ n : ℝ, 4 ≤ n → StrictMonoOn (fun m : ℝ => 2 - 2*n/(m+n) + n/(4*(m+n)^2))
    (Set.Ici 0)

theorem prove_claim_14 : claim_14 := by
  intro n hn a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hn' : 0 < n := by linarith
  have h := level_strict hn' (show 1 ≤ 2*a+2*n by linarith)
    (show 2*a+2*n < 2*b+2*n by linarith)
  unfold level at h
  rw [show 2*a+2*n = 2*(a+n) by ring,show 2*b+2*n = 2*(b+n) by ring] at h
  change 2 - 2*n/(a+n)+n/(4*(a+n)^2) < 2 - 2*n/(b+n)+n/(4*(b+n)^2)
  convert h using 1 <;> field_simp <;> ring

theorem small_two {n : ℝ} (hn : 4 ≤ n) :
    -4/(n^2-2) + 1/(n^2-2)^2 < -4/n^2 := by
  have hn0 : 0 < n := by linarith
  have hq : 0 < n^2-2 := by nlinarith
  field_simp
  nlinarith

theorem large_three {n : ℝ} (hn : 6 ≤ n) :
    level n (n^2+n-3) < 3-9/n := by
  have hn0 : 0 < n := by linarith
  have hq : 0 < n^2+n-3 := by nlinarith
  let a := n-6
  have ha : 0 ≤ a := sub_nonneg.mpr hn
  have hp : 0 < a^5 + 27*a^4 + 269*a^3 + 1196*a^2 + 2211*a + 1017 := by positivity
  unfold a at hp
  let d := n^2+n-3
  have hd : 0 < d := hq
  change level n d < _
  unfold level
  field_simp
  unfold d
  linarith only [hp]

def claim_15 : Prop :=
  ∀ n m k δ : ℕ, 4 ≤ n → 0 < m → 0 < k →
    (k = 2 ∨ n - k = 2) → δ ≤ n - 3 → 2*m = δ*n + k →
    2*m ≤ n^2 - 2*n - 2 →
    ¬ ((-4 : ℝ) / (n : ℝ)^2 ≤
      -4 / ((n : ℝ)^2 - 2) + 1 / ((n : ℝ)^2 - 2)^2)

theorem prove_claim_15 : claim_15 := by
  intro n m k δ hn _ _ _ _ _ _
  have h : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  exact not_le.mpr (small_two h)

def twoClassEstimate : Prop :=
  ∀ (n m k : ℝ), 4 ≤ n → 0 ≤ m → (k = 2 ∨ n-k = 2) →
    2*m ≤ n^2-2*n-2 →
    -4/(n^2-2) + 1/(n^2-2)^2 < -4/n^2 ∧ condition7 n m k

theorem two_class_estimate : twoClassEstimate := by
  intro n m k hn hm hk he
  have hn0 : 0 < n := by linarith
  have hq : 0 < n^2-2 := by nlinarith
  refine ⟨small_two hn,?_⟩
  rw [cond_equiv hn0 hm,thresh_rewrite hn0 hm]
  apply lt_of_le_of_lt (level_mono hn0 (by linarith) (by linarith : 2*m+2*n ≤ n^2-2))
  have ht : k*(n-k)/n = 2-4/n := by
    rcases hk with h|h
    · rw [h]; field_simp; ring
    · rw [h,show k = n-2 by linarith]; field_simp; ring
  rw [ht,level]
  have hp := mul_lt_mul_of_pos_left (small_two hn) hn0
  have hh : n * (-4/n^2) = -4/n := by field_simp
  rw [hh] at hp
  convert add_lt_add_right hp 2 using 1 <;> ring

def claim_16 : Prop :=
  ∀ (n m k : ℝ), 3 ≤ k → 3 ≤ n-k → 0 ≤ m →
    2*m ≤ (n-2)*n+n-3 →
    3-9/n ≤ (n-k)*k/n ∧
    2-2*n/(m+n)+n/(4*(m+n)^2) ≤ 2-4*n/(n^2+n-3)+n/(n^2+n-3)^2 ∧
    2-4*n/(n^2+n-3)+n/(n^2+n-3)^2 < 3-9/n ∧ condition7 n m k

theorem prove_claim_16 : claim_16 := by
  intro n m k hk hl hm he
  have hn : 6 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hk' : 3-9/n ≤ (n-k)*k/n := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)]
  have hb := level_mono hn0 (by linarith) (by linarith : 2*m+2*n ≤ n^2+n-3)
  have hc : 2-2*n/(m+n)+n/(4*(m+n)^2) = level n (2*m+2*n) := by
    unfold level
    rw [show 2*m+2*n = 2*(m+n) by ring]
    field_simp
    ring
  refine ⟨hk',hc.trans_le hb,large_three hn,?_⟩
  rw [cond_equiv hn0 hm,thresh_rewrite hn0 hm,mul_comm k]
  exact hb.trans_lt ((large_three hn).trans_le hk')

omit [Nonempty V] [DecidableEq V] in
theorem full_nbr (u : V) (hu : G.degree u = Fintype.card V - 1) (v : V) (hv : v ≠ u) :
    G.Adj u v := by
  by_contra h
  have hx : Gᶜ.Adj u v := ⟨hv.symm,h⟩
  have hh := hx.degree_pos_left
  rw [G.degree_compl,hu] at hh
  omega

theorem complete_rows (x : V → ℝ) (hs : ∑ i, x i = 1)
    (he : G.adjMatrix ℝ *ᵥ x = mu G • x) (i : V) (hi : G.degree i = Fintype.card V - 1) :
    (mu G + 1) * x i = 1 := by
  have hne : G.neighborFinset i = univ.erase i := by
    ext j
    rw [G.mem_neighborFinset,mem_erase]
    exact ⟨fun a => ⟨a.ne.symm,mem_univ _⟩,fun h => full_nbr G i hi j h.1⟩
  have h := congrFun he i
  rw [adjMatrix_mulVec_apply,hne,Pi.smul_apply,smul_eq_mul] at h
  rw [add_mul,one_mul,← h,sum_erase_add _ _ (mem_univ _),hs]

theorem almost_complete_eq (hn : 4 ≤ Fintype.card V) (hg : gapOne G)
    (hd : G.minDegree = Fintype.card V - 2) :
    (mu G - ((Fintype.card V:ℝ)-2)) * (mu G+1) = (high G).card := by
  have hma : G.maxDegree = Fintype.card V - 1 := by unfold gapOne at hg; omega
  have hδ : (G.minDegree : ℝ) = (Fintype.card V:ℝ) - 2 := by
    rw [hd,Nat.cast_sub (by omega)]
    norm_num
  have hΔ : (G.maxDegree : ℝ) = G.minDegree + 1 := by rw [show G.maxDegree = _ from hg]; simp
  obtain ⟨x,hx,hs,he⟩ := perron G
  have hh : mu G = (G.minDegree:ℝ) + ∑ i ∈ high G, x i := by
    rw [← mu_degree G hs he]
    have hsum : (G.minDegree:ℝ) = ∑ i, (G.minDegree:ℝ)*x i := by rw [← mul_sum,hs,mul_one]
    rw [hsum,high,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split
    next h => rw [h,hΔ]; ring
    next h => rw [low_deg G hg i h,add_zero]
  rw [← hδ,hh,add_sub_cancel_left,← hh,mul_comm,mul_sum]
  have hsum : ∑ i ∈ high G, (mu G+1)*x i = ∑ _i ∈ high G, (1:ℝ) :=
    sum_congr rfl fun i hi => complete_rows G x hs he i ((mem_filter.mp hi).2.trans hma)
  rw [hsum]
  simp

def profile (H : SimpleGraph W) [DecidableRel H.Adj] (a b : ℕ) : Prop :=
  (univ.filter fun v => H.degree v = Fintype.card W - 1).card = a ∧
  (univ.filter fun v => H.degree v = Fintype.card W - 2).card = b

omit [DecidableEq V] in
theorem profile_iff (hn : 4 ≤ Fintype.card V) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b = Fintype.card V) :
    profile G a b ↔ gapOne G ∧ G.minDegree = Fintype.card V - 2 ∧ (high G).card = a := by
  let U := univ.filter (fun i => G.degree i = Fintype.card V - 1)
  let L := univ.filter (fun i => G.degree i = Fintype.card V - 2)
  have hdis : Disjoint U L := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he := (mem_filter.mp hi).2
    have hd := (mem_filter.mp hj).2
    omega
  constructor
  · rintro ⟨ha',hb'⟩
    change U.card = a at ha'
    change L.card = b at hb'
    have hh : U ∪ L = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_union_of_disjoint hdis,ha',hb',hs,card_univ])
    obtain ⟨u,hu⟩ := card_pos.mp (ha'.symm ▸ ha : 0 < U.card)
    obtain ⟨v,hv⟩ := card_pos.mp (hb'.symm ▸ hb : 0 < L.card)
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have hma := G.maxDegree_lt_card_verts
    have hu'' := G.degree_le_maxDegree u
    have hv'' := G.minDegree_le_degree v
    have hm : G.maxDegree = Fintype.card V - 1 := by omega
    have hl : G.minDegree = Fintype.card V - 2 := by
      obtain ⟨i,hi⟩ := G.exists_minimal_degree_vertex
      rcases mem_union.mp (show i ∈ U ∪ L by rw [hh]; exact mem_univ i) with hi'|hi'
        <;> have he := (mem_filter.mp hi').2 <;> omega
    refine ⟨by unfold gapOne; omega,hl,?_⟩
    rw [high,hm]
    exact ha'
  · rintro ⟨hg,hd,hc⟩
    have hh : G.maxDegree = Fintype.card V - 1 := by unfold gapOne at hg; omega
    have he : L = univ.filter fun i => ¬ G.degree i = G.maxDegree := by
      ext i
      simp only [L,mem_filter]
      exact and_congr_right fun _ => ⟨by omega,fun h => (low_deg G hg i h).trans hd⟩
    unfold profile
    rw [← hh]
    refine ⟨hc,?_⟩
    have h := card_filter_add_card_filter_not (s := univ) (fun i => G.degree i = G.maxDegree)
    rw [← he,card_univ] at h
    change (high G).card + L.card = _ at h
    change L.card = b
    omega

omit [Nonempty V] in
theorem complement_matching (hn : 4 ≤ Fintype.card V) (hg : gapOne G)
    (hd : G.minDegree = Fintype.card V - 2) :
    (∀ i, Gᶜ.degree i ≤ 1) ∧ 2 * Gᶜ.edgeFinset.card = Fintype.card V - (high G).card := by
  have he (i : V) : Gᶜ.degree i = if ¬ G.degree i = G.maxDegree then 1 else 0 := by
    rw [G.degree_compl]
    have hm := G.degree_le_maxDegree i
    have hl := G.minDegree_le_degree i
    unfold gapOne at hg
    split <;> omega
  constructor
  · intro i
    rw [he]
    split <;> omega
  · rw [← Gᶜ.sum_degrees_eq_twice_card_edges]
    have h := card_filter_add_card_filter_not (s := univ) (fun i => G.degree i = G.maxDegree)
    rw [card_univ] at h
    simp_rw [he,← card_filter]
    unfold high
    omega

theorem near_roots {n k x : ℝ} (hn : 4 ≤ n) (hk : 0 < k) (hx : 0 ≤ x)
    (he : (x-(n-2))*(x+1) = k) :
    x = (n-3+Real.sqrt ((n-1)^2+4*k))/2 := by
  have hx' : n-2 < x := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith : 0 ≤ x+1)
    linarith
  have hr : (n-1)^2+4*k = (2*x-(n-3))^2 := by linarith only [he]
  rw [hr,Real.sqrt_sq (by linarith)]
  ring

theorem near_data (hn : 4 ≤ Fintype.card V) (hg : gapOne G)
    (hd : G.minDegree = Fintype.card V - 2) :
    let n := (Fintype.card V:ℝ)
    let k := ((high G).card:ℝ)
    2*(G.edgeFinset.card:ℝ) = n^2-2*n+k ∧
    mu G = (n-3+Real.sqrt ((n-1)^2+4*k))/2 := by
  intro n k
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  have hm : (G.minDegree:ℝ) = n-2 := by
    rw [hd,Nat.cast_sub (by omega)]
    norm_num [n]
  refine ⟨?_,near_roots hn' (by unfold k; exact_mod_cast (high_prop G hg).1) (mu_nonneg G)
    (almost_complete_eq G hn hg hd)⟩
  rw [sum_gap G hg,hm]
  unfold n k
  ring

theorem rational_gap {n s t : ℝ} (hn : 4 ≤ n) (hs : 0 ≤ s) (ht : 0 < t) (hsn : s < n+1)
    (he : n^2*(s^2-t^2) = 8*n-16) :
    (s-t)/2 = (4*n-8)/(n^2*(s+t)) ∧ (4*n-8)/(n^2*(s+t)) >
      (4*n-8)/(n^2*(n+1+t)) := by
  have hp : 0 < n := by linarith
  refine ⟨?_,div_lt_div_of_pos_left (by linarith) (by positivity)
    (mul_lt_mul_of_pos_left (by linarith) (by positivity))⟩
  field_simp
  linarith only [he]

theorem p4_arith {n m x : ℝ} (hn : 4 ≤ n) (hm : 2*m = n^2-n-2)
    (hx : x = (n-3+Real.sqrt (n^2+2*n-7))/2) :
    let s := Real.sqrt (n^2+2*n-7)
    let t := n+1-4/n
    x - 2*m/n = (s-t)/2 ∧
    (s-t)/2 = (4*n-8)/(n^2*(s+t)) ∧
    (4*n-8)/(n^2*(s+t)) > (4*n-8)/(n^2*(n+1+t)) ∧
    (4*n-8)/(n^2*(n+1+t)) ≥ (2*n-4)/(n*(n^2+n-2)) ∧
    (2*n-4)/(n*(n^2+n-2)) ≥ 1/(n^2+n-2) ∧
    1/(n^2+n-2) = 1/(2*m+2*n) := by
  intro s t
  have hp : 0 < n := by linarith
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 < t := by unfold t; field_simp; nlinarith
  have hsq : s^2 = n^2+2*n-7 := Real.sq_sqrt (by nlinarith)
  have hsn : s < n+1 := by nlinarith
  have he : n^2*(s^2-t^2) = 8*n-16 := by
    rw [hsq]; unfold t; field_simp; ring
  have h := rational_gap hn hs ht hsn he
  have hd : 0 < n^2+n-2 := by nlinarith
  refine ⟨?_,h.1,h.2,?_,?_,?_⟩
  · rw [hx,hm]
    unfold s t
    field_simp
    ring
  · apply le_of_eq
    rw [show n^2*(n+1+t) = 2*(n*(n^2+n-2)) by unfold t; field_simp; ring]
    rw [show 4*n-8 = 2*(2*n-4) by ring,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · apply (div_le_div_iff₀ hd (mul_pos hp hd)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hd.le]
  · rw [hm]; ring

theorem p5_arith {n m x : ℝ} (hn : 4 ≤ n) (hm : 2*m = n^2-2*n+2)
    (hx : x = (n-3+Real.sqrt (n^2-2*n+9))/2) :
    let s := Real.sqrt (n^2-2*n+9)
    let t := n-1+4/n
    x - 2*m/n = (s-t)/2 ∧
    (s-t)/2 = (4*n-8)/(n^2*(s+t)) ∧
    (4*n-8)/(n^2*(s+t)) > (4*n-8)/(n^2*(n+1+t)) ∧
    (4*n-8)/(n^2*(n+1+t)) = (2*n-4)/(n*(n^2+2)) ∧
    (2*n-4)/(n*(n^2+2)) ≥ 1/(n^2+2) ∧
    1/(n^2+2) = 1/(2*m+2*n) := by
  intro s t
  have hp : 0 < n := by linarith
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 < t := by
    unfold t
    have : 0 < n-1 := by linarith
    positivity
  have hsq : s^2 = n^2-2*n+9 := Real.sq_sqrt (by nlinarith)
  have hsn : s < n+1 := by nlinarith
  have he : n^2*(s^2-t^2) = 8*n-16 := by
    rw [hsq]; unfold t; field_simp; ring
  have h := rational_gap hn hs ht hsn he
  have hd : 0 < n^2+2 := by positivity
  refine ⟨?_,h.1,h.2,?_,?_,?_⟩
  · rw [hx,hm]
    unfold s t
    field_simp
    ring
  · rw [show n^2*(n+1+t) = 2*(n*(n^2+2)) by unfold t; field_simp; ring]
    rw [show 4*n-8 = 2*(2*n-4) by ring,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · apply (div_le_div_iff₀ hd (mul_pos hp hd)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hd.le]
  · rw [hm]; ring

def claim_17 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    profile G (Fintype.card V - 2) 2 →
    let n := (Fintype.card V:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    Gᶜ.edgeFinset.card = 1 ∧
    2*m = n^2-n-2 ∧ mu G = (n-3+Real.sqrt (n^2+2*n-7))/2

theorem prove_claim_17 : claim_17 := by
  intro V fv nv dv G dg hn hp n m
  obtain ⟨hg,hd,hk⟩ := (profile_iff G hn (by omega) (by omega) (by omega)).mp hp
  obtain ⟨hj,he⟩ := complement_matching G hn hg hd
  obtain ⟨hm,hx⟩ := near_data G hn hg hd
  rw [hk,Nat.cast_sub (by omega),Nat.cast_ofNat] at hm hx
  refine ⟨by omega,?_,?_⟩
  · unfold m n
    linarith
  · unfold n
    rw [hx]
    congr 3
    ring

def claim_18 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    profile G (Fintype.card V - 2) 2 →
    let n := (Fintype.card V:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    let s := Real.sqrt (n^2+2*n-7)
    let t := n+1-4/n
    mu G - 2*m/n = (s-t)/2 ∧
    (s-t)/2 = (4*n-8)/(n^2*(s+t)) ∧
    (4*n-8)/(n^2*(s+t)) > (4*n-8)/(n^2*(n+1+t)) ∧
    (4*n-8)/(n^2*(n+1+t)) ≥ (2*n-4)/(n*(n^2+n-2)) ∧
    (2*n-4)/(n*(n^2+n-2)) ≥ 1/(n^2+n-2) ∧ 1/(n^2+n-2) = 1/(2*m+2*n)

theorem prove_claim_18 : claim_18 := by
  intro V fv nv dv G dg hn hp
  obtain ⟨_,hm,hx⟩ := prove_claim_17 V G hn hp
  exact p4_arith (by exact_mod_cast hn) hm hx

def claim_19 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    profile G (Fintype.card V - 2) 2 → strongBound G

theorem prove_claim_19 : claim_19 := by
  intro V fv nv dv G dg hn hp
  obtain ⟨e₁,e₂,h₃,h₄,h₅,e₆⟩ := prove_claim_18 V G hn hp
  exact (e₆.symm.trans_le h₅).trans_lt ((h₄).trans_lt (h₃.trans_eq (e₁.trans e₂).symm))

def claim_20 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    profile G 2 (Fintype.card V - 2) →
    let n := (Fintype.card V:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    (∃ k : ℕ, Fintype.card V = 2*k ∧ Gᶜ.edgeFinset.card = k-1) ∧
    (∀ i, Gᶜ.degree i ≤ 1) ∧
    2*m = n^2-2*n+2 ∧ mu G = (n-3+Real.sqrt (n^2-2*n+9))/2

theorem prove_claim_20 : claim_20 := by
  intro V fv nv dv G dg hn hp n m
  obtain ⟨hg,hd,hk⟩ := (profile_iff G hn (by omega) (by omega) (by omega)).mp hp
  obtain ⟨hj,he⟩ := complement_matching G hn hg hd
  obtain ⟨hm,hx⟩ := near_data G hn hg hd
  rw [hk,Nat.cast_ofNat] at hm hx
  refine ⟨⟨Gᶜ.edgeFinset.card+1,by omega,by omega⟩,hj,?_,?_⟩
  · unfold m n
    linarith
  · unfold n
    rw [hx]
    congr 3
    ring

def claim_21 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    profile G 2 (Fintype.card V - 2) →
    let n := (Fintype.card V:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    let s := Real.sqrt (n^2-2*n+9)
    let t := n-1+4/n
    mu G - 2*m/n = (s-t)/2 ∧
    (s-t)/2 = (4*n-8)/(n^2*(s+t)) ∧
    (4*n-8)/(n^2*(s+t)) > (4*n-8)/(n^2*(n+1+t)) ∧
    (4*n-8)/(n^2*(n+1+t)) = (2*n-4)/(n*(n^2+2)) ∧
    (2*n-4)/(n*(n^2+2)) ≥ 1/(n^2+2) ∧ 1/(n^2+2) = 1/(2*m+2*n)

theorem prove_claim_21 : claim_21 := by
  intro V fv nv dv G dg hn hp
  obtain ⟨_,_,hm,hx⟩ := prove_claim_20 V G hn hp
  exact p5_arith (by exact_mod_cast hn) hm hx

def claim_22 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    profile G 2 (Fintype.card V - 2) → strongBound G

theorem prove_claim_22 : claim_22 := by
  intro V fv nv dv G dg hn hp
  obtain ⟨e₁,e₂,h₃,h₄,h₅,e₆⟩ := prove_claim_21 V G hn hp
  exact (e₆.symm.trans_le h₅).trans_lt ((h₄.ge).trans_lt (h₃.trans_eq (e₁.trans e₂).symm))

def claim_23 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → gapOne G → ¬ subregular G →
    ¬ profile G (Fintype.card V - 2) 2 → ¬ profile G 2 (Fintype.card V - 2) →
    let n := (Fintype.card V:ℝ)
    let k := ((high G).card:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    let δ := (G.minDegree:ℝ)
    2*m = δ*n + k ∧
    ((k=2 ∨ n-k=2) → δ ≤ n-3 ∧ 2*m ≤ δ*n+n-2 ∧ δ*n+n-2 ≤ n^2-2*n-2) ∧
    ((3 ≤ k ∧ 3 ≤ n-k) → 6 ≤ n ∧ 2*m ≤ δ*n+n-3 ∧ δ*n+n-3 ≤ (n-2)*n+n-3) ∧
    condition7 n m k

theorem prove_claim_23 : claim_23 := by
  intro V fv nv dv G dg h4 hg hns ha hb n k m δ
  have hΔ := G.maxDegree_lt_card_verts
  have hgap : G.maxDegree = G.minDegree+1 := hg
  have nk := high_prop G hg
  have hh : (high G).card ≠ 1 ∧ Fintype.card V - (high G).card ≠ 1 :=
    not_or.mp (fun h => hns ⟨hg,h⟩)
  have hn : 4 ≤ n := by unfold n; exact_mod_cast h4
  have hk : 2 ≤ k := by unfold k; exact_mod_cast (by omega : 2 ≤ (high G).card)
  have hr : 2 ≤ n-k := by
    rw [le_sub_iff_add_le]
    unfold n k
    exact_mod_cast (by omega : 2 + (high G).card ≤ Fintype.card V)
  have hm : 0 ≤ m := by unfold m; positivity
  have he : 2*m = δ*n+k := sum_gap G hg
  have hd : δ ≤ n-2 := by
    rw [le_sub_iff_add_le]
    unfold n δ
    exact_mod_cast (by omega : G.minDegree + 2 ≤ Fintype.card V)
  have sm (h : k=2 ∨ n-k=2) :
      δ ≤ n-3 ∧ 2*m ≤ δ*n+n-2 ∧ δ*n+n-2 ≤ n^2-2*n-2 := by
    have hl : G.minDegree + 3 ≤ Fintype.card V := by
      by_contra! hlt
      have hd' : G.minDegree = Fintype.card V - 2 := by omega
      rcases h with h|h
      · have hk' : (high G).card = 2 := by unfold k at h; exact_mod_cast h
        exact hb ((profile_iff G h4 (by omega) (by omega) (by omega)).mpr ⟨hg,hd',hk'⟩)
      · have hk' : (high G).card + 2 = Fintype.card V := by
          have he' : k+2=n := by linarith
          unfold k n at he'
          exact_mod_cast he'
        exact ha ((profile_iff G h4 (by omega) (by omega) (by omega)).mpr ⟨hg,hd',by omega⟩)
    have hδ : δ ≤ n-3 := by
      rw [le_sub_iff_add_le]
      unfold n δ
      exact_mod_cast hl
    exact ⟨hδ,by linarith,by nlinarith⟩
  have lg (h : 3 ≤ k ∧ 3 ≤ n-k) :
      6 ≤ n ∧ 2*m ≤ δ*n+n-3 ∧ δ*n+n-3 ≤ (n-2)*n+n-3 :=
    ⟨by linarith,by linarith,by nlinarith⟩
  refine ⟨he,sm,lg,?_⟩
  by_cases h : k=2 ∨ n-k=2
  · have ht := sm h
    exact (two_class_estimate n m k hn hm h (ht.2.1.trans ht.2.2)).2
  · have hs : 3 ≤ k ∧ 3 ≤ n-k := by
      have hk3 : 3 ≤ (high G).card := by
        by_contra! hlt
        have hk2 : (high G).card = 2 := by omega
        exact h (Or.inl (by unfold k; exact_mod_cast hk2))
      have hr3 : (high G).card + 3 ≤ Fintype.card V := by
        by_contra! hlt
        have hr2 : (high G).card + 2 = Fintype.card V := by omega
        exact h (Or.inr (by
          rw [sub_eq_iff_eq_add]
          unfold k n
          exact_mod_cast (by omega : Fintype.card V = 2+(high G).card)))
      rw [le_sub_iff_add_le,add_comm (3:ℝ)]
      unfold k n
      exact_mod_cast And.intro hk3 hr3
    have ht := lg hs
    exact (prove_claim_16 n m k hs.1 hs.2 hm (ht.2.1.trans ht.2.2)).2.2.2

def claim_24 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → G.minDegree < G.maxDegree →
    ¬ subregular G → strongBound G

theorem prove_claim_24 : claim_24 := by
  intro V fv nv dv G dg h4 hi hns
  by_cases h : G.minDegree + 2 ≤ G.maxDegree
  · have hc := prove_claim_10 V G h4 h
    exact from_spread G (hc.2.1.trans_le hc.1)
  have hg : gapOne G := by unfold gapOne; omega
  by_cases ha : profile G (Fintype.card V - 2) 2
  · exact prove_claim_19 V G h4 ha
  by_cases hb : profile G 2 (Fintype.card V - 2)
  · exact prove_claim_22 V G h4 hb
  exact prove_claim_12 V G h4 hg hns (prove_claim_23 V G h4 hg hns ha hb).2.2.2

def exceptional (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) (k d : ℕ) : Prop :=
  H.degree u = d ∧ ∀ v, v ≠ u → H.degree v = k

def claim_25 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → subregular G →
    1 ≤ G.minDegree ∧ (G.edgeFinset.card:ℝ) > Fintype.card V / 2

abbrev pairGraph : SimpleGraph (Fin 5) :=
  edge 1 2 ⊔ edge 3 4

abbrev lowGraph : SimpleGraph (Fin 5) :=
  (edge 0 1 ⊔ edge 0 2 ⊔ edge 3 4)ᶜ

theorem pair_degrees : ∀ i : Fin 5, pairGraph.degree i = if i = 0 then 0 else 1 := by
  simp_rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  intro i
  fin_cases i <;> norm_num [pairGraph,edge_adj]

theorem low_degrees : exceptional lowGraph 0 3 2 := by
  have hd : ∀ i : Fin 5, lowGraph.degree i = if i = 0 then 2 else 3 := by
    simp_rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    intro i
    fin_cases i <;> norm_num [lowGraph,edge_adj]
  exact ⟨by simp [hd],fun v hv => by simp [hd,hv]⟩

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  have hd : pairGraph.minDegree = 0 := by
    exact Nat.eq_zero_of_le_zero (by simpa [pair_degrees] using pairGraph.minDegree_le_degree 0)
  have hx : pairGraph.maxDegree = 1 := by
    obtain ⟨v,hv⟩ := pairGraph.exists_maximal_degree_vertex
    have hu := pairGraph.degree_le_maxDegree 1
    rw [pair_degrees] at hv hu
    norm_num at hu
    split at hv <;> omega
  have hh : (high pairGraph).card = 4 := by
    unfold high
    rw [card_filter]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,hx,pair_degrees]
    norm_num
  have ht : subregular pairGraph :=
    ⟨by unfold gapOne; rw [hx,hd],Or.inr (by rw [hh]; simp)⟩
  have hu := (h (Fin 5) pairGraph (by simp) ht).1
  omega

omit [Nonempty V] in
theorem exc_sum {u : V} {k d : ℕ} (h : exceptional G u k d) :
    2 * (G.edgeFinset.card:ℝ) = (Fintype.card V - 1:ℝ) * k + d := by
  rw [← degree_sum,← sum_erase_add _ _ (mem_univ u),h.1]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [sum_congr rfl (show ∀ i ∈ univ.erase u, (G.degree i:ℝ) = k from
    fun i hi => by rw [h.2 i (ne_of_mem_erase hi)]),sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub hn,Nat.cast_one]

theorem ray_one (u : V) (t : ℝ) :
    2 * (G.edgeFinset.card:ℝ) + 2*(t-1)*G.degree u ≤
    mu G * ((Fintype.card V:ℝ)-1+t^2) := by
  let a := fun _ : V => (1:ℝ)
  let b : V → ℝ := Pi.single u (t-1)
  have hnorm : (a+b) ⬝ᵥ (a+b) = (Fintype.card V:ℝ)-1+t^2 := by
    have h : a ⬝ᵥ a = (Fintype.card V:ℝ) := by simp [a,dotProduct]
    rw [add_dotProduct,dotProduct_add,dotProduct_add,h]
    simp only [a,b,single_dotProduct,dotProduct_single,Pi.single_eq_same]
    ring
  have ha : a ⬝ᵥ (G.adjMatrix ℝ *ᵥ a) = 2 * (G.edgeFinset.card:ℝ) := by
    unfold a
    simp [dotProduct,degree_sum]
  have hb : b ⬝ᵥ (G.adjMatrix ℝ *ᵥ a) = (t-1)*G.degree u := by
    unfold a b
    rw [degree_vec,single_dotProduct]
  have hc : a ⬝ᵥ (G.adjMatrix ℝ *ᵥ b) = (t-1)*G.degree u := by
    rw [adj_swap,dotProduct_comm,hb]
  have hd : b ⬝ᵥ (G.adjMatrix ℝ *ᵥ b) = 0 := by
    unfold b
    rw [single_dotProduct,mulVec,dotProduct_single]
    simp
  have h := rayleigh G (a+b)
  rw [hnorm,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,ha,hb,hc,hd] at h
  linarith

noncomputable def quotient (n k d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0,d/(n-1);d,k-d/(n-1)]

noncomputable def qpoly (n k d x : ℝ) := x * (x - (k-d/(n-1))) - d^2/(n-1)

theorem qpoly_eval (n k d x : ℝ) :
    (quotient n k d).charpoly.eval x = qpoly n k d x := by
  rw [Matrix.charpoly_fin_two]
  simp [trace,Fin.sum_univ_two,det_fin_two,quotient,qpoly]
  ring

theorem mu_pos_of_edges (h : 0 < G.edgeFinset.card) : 0 < mu G :=
  lt_of_lt_of_le (by positivity) (avg_le G)

theorem compression_nonneg {u : V} {k d : ℕ} (hn : 4 ≤ Fintype.card V)
    (h : exceptional G u k d) (hk : 1 ≤ k) :
    0 ≤ qpoly (Fintype.card V) k d (mu G) := by
  let n : ℝ := Fintype.card V
  have hn' : (4:ℝ) ≤ n := by unfold n; exact_mod_cast hn
  have hpos : 0 < n-1 := by linarith
  have hsum : 2*(G.edgeFinset.card:ℝ) = (n-1)*k + d := exc_sum G h
  have hmu : 0 < mu G := by
    apply mu_pos_of_edges
    have hk' : 0 < (k:ℝ) := by positivity
    have hh : 0 < 2*(G.edgeFinset.card:ℝ) := by rw [hsum]; positivity
    exact_mod_cast (show 0 < (G.edgeFinset.card:ℝ) by linarith)
  have ht := ray_one G u ((d:ℝ)/mu G)
  rw [hsum,h.1] at ht
  change (n-1)*k + d + 2*((d:ℝ)/mu G-1)*d ≤ mu G * (n-1+((d:ℝ)/mu G)^2) at ht
  change 0 ≤ qpoly n k d (mu G)
  unfold qpoly
  field_simp at ht ⊢
  linarith only [ht]

omit [Nonempty V] [DecidableEq V] in
theorem exc_not_full {u : V} {k d : ℕ} (h : exceptional G u k d) (hl : d < k)
    (hk : k ≤ Fintype.card V - 1) : k ≤ Fintype.card V - 2 := by
  by_contra! hf
  have hi : k = Fintype.card V - 1 := by omega
  have hpos : 0 < Gᶜ.degree u := by rw [degree_compl,h.1]; omega
  obtain ⟨v,hv⟩ := (Gᶜ.degree_pos_iff_exists_adj u).mp hpos
  exact hv.2 (full_nbr G v ((h.2 v hv.ne.symm).trans hi) u hv.ne).symm

omit [Nonempty V] [DecidableEq V] in
theorem exc_high {u : V} {k : ℕ} (h : exceptional G u k (k+1)) :
    1 ≤ k ∧ k ≤ Fintype.card V - 2 := by
  have hi := G.degree_lt_card_verts u
  rw [h.1] at hi
  refine ⟨?_,by omega⟩
  obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [h.1]; omega)
  have hp := hv.symm.degree_pos_left
  rw [h.2 _ hv.ne.symm] at hp
  exact hp

omit [Nonempty V] [DecidableEq V] in
theorem high_exception (hg : gapOne G) (h : (high G).card = 1) :
    ∃ u, exceptional G u G.minDegree (G.minDegree+1) := by
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  have hc : u ∈ high G := by rw [hu]; simp
  refine ⟨u,((mem_filter.mp hc).2.trans hg),?_⟩
  intro v hv
  exact low_deg G hg v fun hh => hv (mem_singleton.mp (hu ▸
    (show v ∈ high G from mem_filter.mpr ⟨mem_univ _,hh⟩)))

omit [Nonempty V] [DecidableEq V] in
theorem low_exception (hg : gapOne G) (h : Fintype.card V - (high G).card = 1) :
    ∃ u, exceptional G u G.maxDegree (G.maxDegree-1) := by
  let L := univ.filter fun i => ¬ G.degree i = G.maxDegree
  have hc : (high G).card + L.card = Fintype.card V :=
    (card_filter_add_card_filter_not (s := univ) (fun i => G.degree i = G.maxDegree)).trans card_univ
  obtain ⟨u,hu⟩ := card_eq_one.mp (show L.card = 1 by omega)
  have hl : u ∈ L := by rw [hu]; simp
  have hd := low_deg G hg u (mem_filter.mp hl).2
  unfold gapOne at hg
  refine ⟨u,by omega,?_⟩
  intro v hv
  by_contra hh
  have hvl : v ∈ L := mem_filter.mpr ⟨mem_univ _,hh⟩
  rw [hu] at hvl
  exact hv (mem_singleton.mp hvl)

noncomputable def blockAvg (R S : Finset V) : ℝ :=
  (∑ j ∈ S, ∑ i ∈ R, G.adjMatrix ℝ i j) / S.card

noncomputable def vertexQuot (u : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  let U := ({u} : Finset V)
  let R := univ.erase u
  !![blockAvg G U U, blockAvg G U R; blockAvg G R U, blockAvg G R R]

omit [Nonempty V] [DecidableEq V] in
theorem sum_adj_row (u : V) : ∑ i, G.adjMatrix ℝ u i = (G.degree u:ℝ) := by
  simpa [mulVec,dotProduct] using congrFun (degree_vec G) u

omit [Nonempty V] in
theorem quotient_eq {u : V} {k d : ℕ} (hn : 4 ≤ Fintype.card V)
    (h : exceptional G u k d) :
    vertexQuot G u = quotient (Fintype.card V) k d := by
  let R := univ.erase u
  have hr : (R.card:ℝ) = (Fintype.card V:ℝ) - 1 := by
    rw [show R = _ from rfl,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega),
      Nat.cast_one]
  have hR : ∑ j ∈ R, G.adjMatrix ℝ u j = (d:ℝ) := by
    have he := sum_erase_add univ (G.adjMatrix ℝ u) (mem_univ u)
    rw [sum_adj_row,h.1] at he
    simpa [R] using he
  have hS : ∑ i ∈ R, G.adjMatrix ℝ i u = (d:ℝ) := by
    convert hR using 1
    apply sum_congr rfl
    intro i _
    simp [adjMatrix_apply,adj_comm]
  have hRR : ∑ j ∈ R, ∑ i ∈ R, G.adjMatrix ℝ i j = (R.card:ℝ)*k - d := by
    rw [← hR,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have ht := sum_erase_add univ (fun i => G.adjMatrix ℝ i j) (mem_univ u)
    rw [eq_sub_iff_add_eq]
    apply ht.trans
    rw [← h.2 j (ne_of_mem_erase hj),← sum_adj_row]
    exact sum_congr rfl fun i _ => by simp [adjMatrix_apply,adj_comm]
  have hp : 0 < (Fintype.card V:ℝ)-1 := by
    have : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hb : blockAvg G R R = (k:ℝ) - d/((Fintype.card V:ℝ)-1) := by
    unfold blockAvg
    rw [hRR,hr]
    field_simp
  have hu : blockAvg G {u} R = (d:ℝ)/((Fintype.card V:ℝ)-1) := by
    simp only [blockAvg,sum_singleton,hR,hr]
  have hv : blockAvg G R {u} = (d:ℝ) := by simp only [blockAvg,sum_singleton,hS,card_singleton,Nat.cast_one,div_one]
  have hz : blockAvg G {u} {u} = 0 := by simp [blockAvg]
  unfold vertexQuot quotient
  dsimp only
  rw [hz,hu,hv,hb]

def claim_26 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → ∀ (u : V) (k d : ℕ),
    1 ≤ k → (d = k+1 ∨ d+1 = k) → exceptional G u k d →
    let n := (Fintype.card V:ℝ)
    vertexQuot G u = quotient n k d ∧
    (∀ x : ℝ, (vertexQuot G u).charpoly.eval x = qpoly n k d x) ∧
    0 ≤ (vertexQuot G u).charpoly.eval (mu G)

theorem prove_claim_26 : claim_26 := by
  intro V fv nv dv G dg hn u k d hk _ he n
  have hq := quotient_eq G hn he
  refine ⟨hq,fun x => ?_,?_⟩
  · rw [hq,qpoly_eval]
  · rw [hq,qpoly_eval]
    exact compression_nonneg G hn he hk

theorem compare_root {n k d c x : ℝ} (hn : 1 < n) (hc : 0 < c) (hx : 0 < x)
    (hpc : qpoly n k d c < 0) (hpx : 0 ≤ qpoly n k d x) : c < x := by
  have hn' : 0 < n-1 := by linarith
  have hp : 0 ≤ d^2/(n-1) := by positivity
  unfold qpoly at hpx hpc
  have hq : 0 ≤ x-(k-d/(n-1)) :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ x*(x-(k-d/(n-1)))) hx
  by_contra! h
  have hm := mul_le_mul h (sub_le_sub h (le_refl (k-d/(n-1)))) hq hc.le
  linarith

noncomputable def cHigh (n k : ℝ) := k+(k+4)/(n*(k+3))

noncomputable def cLow (n k : ℝ) := k-(k+1)/(n*(k+2))

noncomputable def hiLast (n k : ℝ) :=
  1/(n^2*(k+3)) * (-3*n+2*k+6+1/(k+3)+(k+1)/(n-1))

noncomputable def loLast (n k : ℝ) :=
  1/(n^2*(k+2)) * (-2*n+2*k+1+1/(k+2)+(k-1)/(n-1))

theorem high_algebra {n k : ℝ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    let a := (k+4)/(n*(k+3))
    let b := k*a + 1/n^2*((k+4)/(k+3))^2 + a*((k+1)/(n-1)) - (k+1)/(n-1)
    let c := -3/(n*(k+3)) + 1/n^2*((k+4)/(k+3))^2 + (k+1)/(n*(n-1)*(k+3))
    qpoly n k (k+1) (cHigh n k) = b ∧ b = c ∧ c = hiLast n k := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hd : 0 < n-1 := by linarith
  dsimp only [qpoly,cHigh,hiLast]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem low_algebra {n k : ℝ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    let b := -k*(k+1)/(n*(k+2)) + 1/n^2*((k+1)/(k+2))^2 +
      (k-1)/(n*(n-1)*(k+2)) + (k-1)/n
    let c := -2/(n*(k+2)) + 1/n^2*((k+1)/(k+2))^2 + (k-1)/(n*(n-1)*(k+2))
    qpoly n k (k-1) (cLow n k) = b ∧ b = c ∧ c + 2/(n^2*(k+2)) = loLast n k := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hd : 0 < n-1 := by linarith
  dsimp only [qpoly,cLow,loLast]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem hi_sign {n k : ℝ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n-2) :
    let t := 1/(n^2*(k+3))*(-3*n+2*(n-2)+6+1/4+1)
    hiLast n k ≤ t ∧ t < 0 := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hd : 0 < n-1 := by linarith
  have a : 1/(k+3) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b : (k+1)/(n-1) ≤ 1 := (div_le_one hd).mpr (by linarith)
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity),
    mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩

theorem lo_sign {n k : ℝ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n-2) :
    let t := 1/(n^2*(k+2))*(-2*n+2*(n-2)+1+1/(1+2)+1)
    loLast n k < t ∧ t < 0 := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hd : 0 < n-1 := by linarith
  have a : 1/(k+2) ≤ 1/(1+2) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have b : (k-1)/(n-1) < 1 := (div_lt_one hd).mpr (by linarith)
  exact ⟨mul_lt_mul_of_pos_left (by linarith) (by positivity),
    mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩

omit [Nonempty V] [DecidableEq V] in
theorem exc_high_degree {u : V} {k : ℕ} (h : exceptional G u k (k+1)) :
    G.maxDegree = k+1 := by
  have : Nonempty V := ⟨u⟩
  have hu := G.degree_le_maxDegree u
  rw [h.1] at hu
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  by_cases hvu : v = u
  · exact hv.trans (hvu ▸ h.1)
  · rw [h.2 v hvu] at hv
    omega

omit [Nonempty V] [DecidableEq V] in
theorem exc_low_degree {u : V} {k : ℕ} (hn : 4 ≤ Fintype.card V) (hk : 1 ≤ k)
    (h : exceptional G u k (k-1)) : G.maxDegree = k ∧ k ≤ Fintype.card V - 2 := by
  have : Nonempty V := ⟨u⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w,hw⟩ := exists_ne u
  have hw' := G.degree_le_maxDegree w
  rw [h.2 w hw] at hw'
  have ht := G.maxDegree_lt_card_verts
  refine ⟨?_,exc_not_full G h (by omega) (by omega)⟩
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  by_cases hvu : v = u
  · rw [hvu,h.1] at hv
    omega
  · rw [h.2 v hvu] at hv
    omega

def claim_27 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (k : ℕ), exceptional G u k (k+1) →
    let n := (Fintype.card V:ℝ)
    let m := (G.edgeFinset.card:ℝ)
    let a := (k:ℝ)
    1 ≤ a ∧ a ≤ n-2 ∧ 2*m = n*a+1 ∧
    (n*a+1)/n + 1/(n*(a+3)) = cHigh n a ∧
    (deltaBound G ↔ mu G > cHigh n a)

theorem prove_claim_27 : claim_27 := by
  intro V fv nv dv G dg hn u k he n m a
  obtain ⟨hk,hkn⟩ := exc_high G he
  have hn0 : 0 < n := by unfold n; positivity
  have hk0 : 0 < a := by unfold a; positivity
  have hx : 2*m = n*a+1 := by
    have h := exc_sum G he
    rw [Nat.cast_add,Nat.cast_one] at h
    unfold n m a
    linarith
  have hc : (n*a+1)/n + 1/(n*(a+3)) = cHigh n a := by
    unfold cHigh
    field_simp
    ring
  refine ⟨by unfold a; exact_mod_cast hk,?_,hx,hc,?_⟩
  · rw [le_sub_iff_add_le]
    unfold a n
    exact_mod_cast (by omega : k+2 ≤ Fintype.card V)
  · rw [deltaBound,meanD,exc_high_degree G he,Nat.cast_add,Nat.cast_one,← hc]
    change mu G - 2*m/n > 1/(n*(a+1)+2*n) ↔ _
    rw [hx,show n*(a+1)+2*n = n*(a+3) by ring]
    exact lt_sub_iff_add_lt'

def claim_28 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), exceptional G u j (j+1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    let a := (k+4)/(n*(k+3))
    let b := k*a + 1/n^2*((k+4)/(k+3))^2 + a*((k+1)/(n-1)) - (k+1)/(n-1)
    let c := -3/(n*(k+3)) + 1/n^2*((k+4)/(k+3))^2 + (k+1)/(n*(n-1)*(k+3))
    let t := 1/(n^2*(k+3))*(-3*n+2*(n-2)+6+1/4+1)
    (vertexQuot G u).charpoly.eval (cHigh n k) = qpoly n k (k+1) (cHigh n k) ∧
    qpoly n k (k+1) (cHigh n k) = b ∧ b = c ∧ c = hiLast n k ∧ hiLast n k ≤ t ∧ t < 0

theorem prove_claim_28 : claim_28 := by
  intro V fv nv dv G dg hn u j h n k a b c t
  obtain ⟨hk,hkn,_⟩ := prove_claim_27 V G hn u j h
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  obtain ⟨h₁,h₂,h₃⟩ := high_algebra hn' hk
  refine ⟨?_,h₁,h₂,h₃,hi_sign hn' hk hkn⟩
  rw [quotient_eq G hn h,qpoly_eval,Nat.cast_add,Nat.cast_one]

theorem exc_pos {u : V} {k d : ℕ} (hn : 4 ≤ Fintype.card V)
    (he : exceptional G u k d) (hk : 1 ≤ k) : 0 < mu G := by
  have he' := exc_sum G he
  have hn' : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hd : 0 < (Fintype.card V:ℝ) - 1 := by linarith
  have hpos : 0 < 2 * (G.edgeFinset.card:ℝ) := by rw [he']; positivity
  apply mu_pos_of_edges
  exact_mod_cast (show 0 < (G.edgeFinset.card:ℝ) by linarith)

def claim_29 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (k : ℕ), exceptional G u k (k+1) →
    let P := (vertexQuot G u).charpoly
    let c := cHigh (Fintype.card V) k
    0 ≤ P.eval (mu G) ∧ P.eval c < 0 ∧ c < mu G ∧ deltaBound G

theorem prove_claim_29 : claim_29 := by
  intro V fv nv dv G dg hn u k he P c
  obtain ⟨hk,_⟩ := exc_high G he
  obtain ⟨eq,ha,hb,hc,hle,hlt⟩ := prove_claim_28 V G hn u k he
  have hp : P.eval c < 0 := (eq.trans (ha.trans (hb.trans hc))).trans_lt (hle.trans_lt hlt)
  have hn' : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hm : 0 ≤ P.eval (mu G) := (prove_claim_26 V G hn u k _ hk (Or.inl rfl) he).2.2
  have h : c < mu G := by
    have heq (t) : P.eval t = qpoly (Fintype.card V) k (↑(k+1 : ℕ)) t := by
      unfold P
      rw [quotient_eq G hn he,qpoly_eval]
    rw [heq] at hp hm
    exact compare_root (by linarith) (by unfold c cHigh; positivity) (exc_pos G hn he hk) hp hm
  exact ⟨hm,hp,h,(prove_claim_27 V G hn u k he).2.2.2.2.mpr h⟩

def claim_30 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), 1 ≤ j → exceptional G u j (j-1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    k ≤ n-2 ∧ 2*(G.edgeFinset.card:ℝ) = n*k-1 ∧
    (deltaBound G ↔ mu G > cLow n k)

theorem prove_claim_30 : claim_30 := by
  intro V fv nv dv G dg hn u j hj he n k
  obtain ⟨heq,hk⟩ := exc_low_degree G hn hj he
  have hn0 : 0 < n := by unfold n; positivity
  have hk0 : 0 < k := by unfold k; positivity
  have hx : 2*(G.edgeFinset.card:ℝ) = n*k-1 := by
    have h := exc_sum G he
    rw [Nat.cast_sub hj,Nat.cast_one] at h
    unfold n k
    linarith
  refine ⟨?_,hx,?_⟩
  · rw [le_sub_iff_add_le]
    unfold n k
    exact_mod_cast (by omega : j+2 ≤ Fintype.card V)
  · rw [deltaBound,meanD,heq,hx,gt_iff_lt,lt_sub_iff_add_lt']
    change (n*k-1)/n + 1/(n*k + 2*n) < mu G ↔ cLow n k < mu G
    rw [show n*k+2*n = n*(k+2) by ring]
    have hc : (n*k-1)/n + 1/(n*(k+2)) = cLow n k := by
      unfold cLow
      field_simp
      ring
    rw [hc]

def claim_31 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), 1 ≤ j → exceptional G u j (j-1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    (n*k-1)/n + 1/(n*(k+3)) = cLow n k

theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  have hh := h (Fin 5) lowGraph (by simp) 0 3 (by decide) low_degrees
  norm_num [cLow] at hh

def claim_32 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), 1 ≤ j → exceptional G u j (j-1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    let b := -k*(k+1)/(n*(k+2)) + 1/n^2*((k+1)/(k+2))^2 +
      (k-1)/(n*(n-1)*(k+2)) + (k-1)/n
    let c := -2/(n*(k+2)) + 1/n^2*((k+1)/(k+2))^2 + (k-1)/(n*(n-1)*(k+2))
    (vertexQuot G u).charpoly.eval (cLow n k) = qpoly n k (k-1) (cLow n k) ∧
    qpoly n k (k-1) (cLow n k) = b ∧ b = c

theorem prove_claim_32 : claim_32 := by
  intro V fv nv dv G dg hn u j hj he n k b c
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  have hk' : 1 ≤ k := by unfold k; exact_mod_cast hj
  obtain ⟨ha,hb,_⟩ := low_algebra hn' hk'
  refine ⟨?_,ha,hb⟩
  rw [quotient_eq G hn he,qpoly_eval,Nat.cast_sub hj,Nat.cast_one]

def claim_33 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), 1 ≤ j → exceptional G u j (j-1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    (-2)/(n*(k+2)) + 1/n^2*((k+1)/(k+2))^2 + (k-1)/(n*(n-1)*(k+2)) =
      1/(n^2*(k+2))*(-2*n+2*k+1+1/(k+2)+(k-1)/(n-1))

theorem refute_claim_33 : ¬ claim_33 := by
  intro h
  have hh := h (Fin 5) lowGraph (by simp) 0 3 (by decide) low_degrees
  norm_num at hh

def claim_34 : Prop :=
  ∀ n k : ℝ, 4 ≤ n → 2 ≤ k → k ≤ n-2 →
    let t := 1/(n^2*(k+2))*(-2*n+2*(n-2)+1+1/(1+2)+1)
    loLast n k < t ∧ t < 0

theorem prove_claim_34 : claim_34 := by
  intro n k hn hk hkn
  exact lo_sign hn (show 1 ≤ k by linarith) hkn

theorem lo_sign_graph :
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), 1 ≤ j → exceptional G u j (j-1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    let t := 1/(n^2*(k+2))*(-2*n+2*(n-2)+1+1/(1+2)+1)
    loLast n k < t ∧ t < 0 := by
  intro V fv nv dv G dg hn u j hj he n k
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  have hk' : 1 ≤ k := by unfold k; exact_mod_cast hj
  have hkn : k ≤ n-2 := (prove_claim_30 V G hn u j hj he).1
  by_cases h : 2 ≤ k
  · exact prove_claim_34 n k hn' h hkn
  exact lo_sign hn' hk' hkn

def claim_35 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    ∀ (u : V) (j : ℕ), 1 ≤ j → exceptional G u j (j-1) →
    let n := (Fintype.card V:ℝ)
    let k := (j:ℝ)
    let P := (vertexQuot G u).charpoly
    let c := cLow n k
    0 ≤ P.eval (mu G) ∧ P.eval c < 0 ∧ c < mu G ∧ deltaBound G

theorem prove_claim_35 : claim_35 := by
  intro V fv nv dv G dg hn u j hj he n k P c
  obtain ⟨eq,ha,hb⟩ := prove_claim_32 V G hn u j hj he
  obtain ⟨h₁,h₂⟩ := lo_sign_graph V G hn u j hj he
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  have hk' : 1 ≤ k := by unfold k; exact_mod_cast hj
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have h₃ := (low_algebra hn' hk').2.2
  have h₄ : loLast n k < 0 := h₁.trans h₂
  have hp : P.eval c < 0 := by
    have hh : P.eval c + 2/(n^2*(k+2)) = loLast n k := by rw [eq,ha,hb]; exact h₃
    linarith only [hh,h₄,show 0 < 2/(n^2*(k+2)) by positivity]
  have hm : 0 ≤ P.eval (mu G) :=
    (prove_claim_26 V G hn u j _ hj (Or.inr (by omega)) he).2.2
  have hc : 0 < c := by
    unfold c cLow
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ k*(k+2) by positivity)]
  have h : c < mu G := by
    have heq (t) : P.eval t = qpoly n k (↑(j-1 : ℕ)) t := by
      unfold P
      rw [quotient_eq G hn he,qpoly_eval]
    rw [heq] at hp hm
    exact compare_root (by linarith) hc (exc_pos G hn he hj) hp hm
  exact ⟨hm,hp,h,(prove_claim_30 V G hn u j hj he).2.2.mpr h⟩

def claim_36 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → subregular G → deltaBound G

theorem prove_claim_36 : claim_36 := by
  rintro V fv nv dv G dg hn ⟨hg,hh|hl⟩
  · obtain ⟨u,hu⟩ := high_exception G hg hh
    exact (prove_claim_29 V G hn u G.minDegree hu).2.2.2
  · obtain ⟨u,hu⟩ := low_exception G hg hl
    have hk : 1 ≤ G.maxDegree := by unfold gapOne at hg; omega
    exact (prove_claim_35 V G hn u G.maxDegree hk hu).2.2.2

def claim_37 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    G.minDegree < G.maxDegree → deltaBound G

theorem prove_claim_37 : claim_37 := by
  intro V fv nv dv G dg hn hi
  by_cases h : subregular G
  · exact prove_claim_36 V G hn h
  have hh := prove_claim_24 V G hn hi h
  have hd : 2*(G.edgeFinset.card:ℝ) ≤ (Fintype.card V:ℝ)*G.maxDegree := by
    rw [← degree_sum]
    exact (sum_le_sum (fun i _ => (show (G.degree i:ℝ) ≤ G.maxDegree by
      exact_mod_cast G.degree_le_maxDegree i))).trans_eq (by simp)
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left hd (2*(Fintype.card V:ℝ)))) hh

def pairPattern (b : Bool) (t : ℕ) : SimpleGraph (Bool ⊕ Fin t) where
  Adj x y := match x,y with
    | .inl i, .inl j => b = true ∧ i ≠ j
    | .inr _, .inr _ => False
    | _, _ => True
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [ne_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp

def cn (i j : V) : ℕ := Fintype.card (G.commonNeighbors i j)

def containsPattern (b : Bool) (t : ℕ) : Prop :=
  ∃ f : Bool ⊕ Fin t → V, Function.Injective f ∧
    ∀ u v, (pairPattern b t).Adj u v → G.Adj (f u) (f v)

def avoids (k l : ℕ) : Prop :=
  ¬containsPattern G true (k+1) ∧ ¬containsPattern G false (l+1)

omit [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj] in
theorem containsPattern_iff (b : Bool) (t : ℕ) :
    containsPattern G b t ↔ (pairPattern b t).IsContained G := by
  constructor
  · rintro ⟨f,hi,h⟩
    exact ⟨⟨⟨f,fun {x y} => h x y⟩,hi⟩⟩
  rintro ⟨f⟩
  exact ⟨f.toHom,f.injective,fun _ _ h => f.toHom.map_adj h⟩

def target (k l : ℕ) (i j : V) : ℕ := if G.Adj i j then k else l

def sharpPairs (k l : ℕ) : Prop := ∀ i j : V, i ≠ j → cn G i j = target G k l i j

omit [Nonempty V] [DecidableEq V] in
theorem pattern_copy (b : Bool) (t : ℕ) :
    (pairPattern b t).IsContained G ↔
    ∃ i j, i ≠ j ∧ (b = true → G.Adj i j) ∧ t ≤ cn G i j := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toHom (.inl false), f.toHom (.inl true),
      fun h => Bool.false_ne_true (Sum.inl.inj (f.injective h)),
      fun h => f.toHom.map_adj ⟨h, Bool.false_ne_true⟩, ?_⟩
    let g : Fin t → G.commonNeighbors (f.toHom (.inl false)) (f.toHom (.inl true)) :=
      fun a => ⟨f.toHom (.inr a), f.toHom.map_adj trivial, f.toHom.map_adj trivial⟩
    have hi : Function.Injective g :=
      fun _ _ h => Sum.inr.inj (f.injective (congrArg Subtype.val h))
    simpa only [Fintype.card_fin,cn] using Fintype.card_le_of_injective g hi
  · rintro ⟨i,j,hij,hb,hn⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin t) ≤ Fintype.card (G.commonNeighbors i j) by simpa [cn] using hn)
    let f : Bool ⊕ Fin t → V := Sum.elim (fun a => if a then j else i) (fun a => (e a).val)
    have hf : ∀ x y, (pairPattern b t).Adj x y → G.Adj (f x) (f y) := by
      rintro (a|a) (c|c) h
      · change b = true ∧ a ≠ c at h
        cases a <;> cases c
        · exact (h.2 rfl).elim
        · exact hb h.1
        · exact (hb h.1).symm
        · exact (h.2 rfl).elim
      · cases a
        · exact (e c).property.1
        · exact (e c).property.2
      · cases c
        · exact (e a).property.1.symm
        · exact (e a).property.2.symm
      · contradiction
    refine ⟨⟨⟨f, fun {x y} => hf x y⟩, ?_⟩⟩
    change Function.Injective f
    rintro (a|a) (c|c) h
    · cases a <;> cases c <;> simp_all [f,Ne.symm hij]
    · exact ((hf (.inl a) (.inr c) trivial).ne h).elim
    · exact ((hf (.inr a) (.inl c) trivial).ne h).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))

omit [Nonempty V] [DecidableEq V] in
theorem avoids_iff {k l : ℕ} (hkl : k ≤ l) :
    avoids G k l ↔ ∀ i j, i ≠ j → cn G i j ≤ target G k l i j := by
  rw [avoids,containsPattern_iff,containsPattern_iff,pattern_copy,pattern_copy]
  constructor
  · rintro ⟨ha,hb⟩ i j hij
    unfold target
    split_ifs with h
    · exact Nat.le_of_not_lt fun hn => ha ⟨i,j,hij,fun _ => h,hn⟩
    · exact Nat.le_of_not_lt fun hn => hb ⟨i,j,hij,by simp,hn⟩
  · intro h
    constructor
    · rintro ⟨i,j,hij,hb,hm⟩
      have := h i j hij
      rw [target,ite_eq_left (hb rfl)] at this
      omega
    · rintro ⟨i,j,hij,_,hm⟩
      have := h i j hij
      unfold target at this
      split at this <;> omega

def others (u : V) : Finset V := (univ.erase u) \ G.neighborFinset u

noncomputable def between (s t : Finset V) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, G.adjMatrix ℝ i j

omit [Nonempty V] in
theorem inter_card (u v : V) : (G.neighborFinset v ∩ G.neighborFinset u).card = cn G u v := by
  unfold cn
  rw [Fintype.card_subtype]
  congr 1
  ext i
  simp [mem_commonNeighbors,and_comm]

omit [Nonempty V] in
theorem adj_count (v : V) (s : Finset V) :
    (∑ j ∈ s, G.adjMatrix ℝ v j) = ((G.neighborFinset v ∩ s).card : ℝ) := by
  simp_rw [adjMatrix_apply]
  rw [sum_boole]
  congr 2
  ext i
  simp [and_comm]

omit [Nonempty V] in
theorem base_sum (u : V) (f : V → ℝ) :
    (∑ v ∈ others G u, f v) + (∑ v ∈ G.neighborFinset u, f v) + f u = ∑ v, f v := by
  have h : G.neighborFinset u ⊆ univ.erase u := by
    intro v hv
    exact mem_erase.mpr ⟨(G.mem_neighborFinset u v |>.mp hv).ne.symm,mem_univ _⟩
  rw [others,sum_sdiff h,sum_erase_add _ _ (mem_univ _)]

omit [Nonempty V] in
theorem others_card (u : V) :
    ((others G u).card : ℝ) = Fintype.card V - (G.degree u:ℝ) - 1 := by
  have h := base_sum G u (fun _ => 1)
  simp at h
  linarith

omit [Nonempty V] in
theorem adj_across (u v : V) (h : G.Adj u v) :
    ((G.neighborFinset v ∩ others G u).card : ℝ) =
      (G.degree v : ℝ) - cn G u v - 1 := by
  have hs := base_sum G u (G.adjMatrix ℝ v)
  rw [adj_count, adj_count, inter_card, adj_count, inter_univ,card_neighborFinset_eq_degree,
    adjMatrix_apply,ite_eq_left h.symm] at hs
  linarith

omit [Nonempty V] in
theorem between_split (u : V) :
    (∑ v ∈ G.neighborFinset u, ((G.neighborFinset v ∩ others G u).card:ℝ)) =
        between G (G.neighborFinset u) (others G u) ∧
    between G (G.neighborFinset u) (others G u) = ∑ v ∈ others G u, (cn G u v:ℝ) := by
  unfold between
  constructor
  · simp_rw [adj_count]
  rw [Finset.sum_comm (f := fun i j => G.adjMatrix ℝ i j)]
  refine sum_congr rfl fun v _ => ?_
  rw [← inter_card,← adj_count]
  exact sum_congr rfl fun w _ => congrFun (congrFun (G.isSymm_adjMatrix (α := ℝ)).eq.symm w) v

def claim_38 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → ∀ u,
    let A := G.neighborFinset u
    let B := others G u
    (∑ v ∈ A, ((G.degree v:ℝ) - k - 1)) ≤ ∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ)) = between G A B ∧
    between G A B = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ)) ≤
      ((Fintype.card V:ℝ) - G.degree u - 1) * l

theorem refute_claim_38 : ¬ claim_38 := by
  intro h
  let H : SimpleGraph (Fin 3) := ⊤
  have hc (i j : Fin 3) (hne : i ≠ j) : cn H i j = 1 := by
    simp [H, cn, card_commonNeighbors_top hne]
  have hn : avoids H 1 1 := (avoids_iff H le_rfl).mpr fun i j hij => by
    simp [target,hc i j hij]
  have hb := (h (Fin 3) H 1 1 le_rfl hn 0).2.2.2
  have ht (v) (hv : v ∈ H.neighborFinset 0) :
      ((H.neighborFinset v ∩ H.neighborFinset 0).card:ℝ) = 1 := by
    rw [inter_card, hc _ _ ((H.mem_neighborFinset _ _).mp hv).ne, Nat.cast_one]
  rw [sum_congr rfl ht] at hb
  norm_num [H] at hb

noncomputable def coeffA (k l : ℕ) : ℝ := (k:ℝ) + 1 - l
noncomputable def coeffB (n l : ℕ) : ℝ := ((n:ℝ) - 1) * l
noncomputable def qa (a b x : ℝ) := x^2 - a*x - b
noncomputable def rightRoot (a b : ℝ) := (a + Real.sqrt (a^2+4*b))/2
noncomputable def matC (k l : ℕ) : Matrix V V ℝ :=
  (G.adjMatrix ℝ)^2 - coeffA k l • G.adjMatrix ℝ -
    coeffB (Fintype.card V) l • (1 : Matrix V V ℝ)
noncomputable def rowC (k l : ℕ) (u : V) : ℝ := (matC G k l *ᵥ (fun _ => 1)) u
noncomputable def lamC (k l : ℕ) : ℝ :=
  qa (coeffA k l) (coeffB (Fintype.card V) l) (mu G)
noncomputable def rootC (n k l : ℕ) := rightRoot (coeffA k l) (coeffB n l)
noncomputable def boundC (k l : ℕ) := min (G.maxDegree:ℝ) (rootC (Fintype.card V) k l)

def claim_39 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, ∀ u,
    rowC G k l u = (∑ v ∈ G.neighborFinset u, ((G.degree v:ℝ) - k - 1)) -
      ((Fintype.card V:ℝ) - 1 - G.degree u)*l

theorem prove_claim_39 : claim_39 := by
  intro V fv nv dv G dg k l u
  rw [rowC,matC,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    sq,← mulVec_mulVec,degree_vec]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,adjMatrix_mulVec_apply,
    sum_sub_distrib, sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,coeffA,coeffB]
  ring

theorem row_defects (k l : ℕ) (u : V) :
    rowC G k l u =
      ∑ v ∈ univ.erase u, ((cn G u v:ℝ) - target G k l u v) := by
  have eqA (v) (hv : v ∈ G.neighborFinset u) :
      (G.degree v:ℝ) - k - 1 =
        ((G.neighborFinset v ∩ others G u).card:ℝ) +
        ((cn G u v:ℝ) - target G k l u v) := by
    have h := (G.mem_neighborFinset _ _).mp hv
    rw [adj_across G u v h,target,ite_eq_left h]
    ring
  have eqB (v) (hv : v ∈ others G u) : target G k l u v = l := by
    rw [target,ite_eq_right (fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset _ _).mpr h))]
  have h : G.neighborFinset u ⊆ univ.erase u := by
    intro v hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hv).ne.symm,mem_univ _⟩
  let f := fun v => (cn G u v:ℝ) - target G k l u v
  have hB : ∑ v ∈ others G u, f v =
      (∑ v ∈ others G u, (cn G u v:ℝ)) - ((others G u).card:ℝ) * l := by
    unfold f
    rw [sum_sub_distrib]
    congr 1
    exact (sum_congr rfl fun v hv => congrArg (Nat.cast : ℕ → ℝ) (eqB v hv)).trans
      (by rw [sum_const,nsmul_eq_mul])
  rw [prove_claim_39 V G k l u,sum_congr rfl eqA,sum_add_distrib,
    (between_split G u).1,(between_split G u).2,← sum_sdiff (f := f) h]
  change _ = (∑ v ∈ others G u, f v) + ∑ v ∈ G.neighborFinset u, f v
  rw [hB,others_card]
  unfold f
  ring

theorem row_sign {k l : ℕ} (hkl : k ≤ l) (h : avoids G k l) (u : V) :
    rowC G k l u ≤ 0 ∧ (rowC G k l u = 0 ↔
      ∀ v, u ≠ v → cn G u v = target G k l u v) := by
  have hle (v) (hv : v ∈ univ.erase u) : (cn G u v:ℝ) - target G k l u v ≤ 0 :=
    sub_nonpos.mpr (by exact_mod_cast (avoids_iff G hkl).mp h u v (mem_erase.mp hv).1.symm)
  rw [row_defects]
  refine ⟨sum_nonpos hle, ?_⟩
  rw [sum_eq_zero_iff_of_nonpos hle]
  simp only [mem_erase,mem_univ,and_true,sub_eq_zero,Nat.cast_inj,ne_comm]

def claim_40 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → ∀ u, rowC G k l u ≤ 0

theorem prove_claim_40 : claim_40 := by
  intro V fv nv dv G dg k l hkl h u
  exact (row_sign G hkl h u).1

def claim_41 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, ∀ x : V → ℝ, x ≠ 0 →
    G.adjMatrix ℝ *ᵥ x = mu G • x → x ≠ 0 ∧ matC G k l *ᵥ x = lamC G k l • x

theorem prove_claim_41 : claim_41 := by
  intro V fv nv dv G dg k l x hx he
  refine ⟨hx,?_⟩
  rw [matC,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    sq,← mulVec_mulVec,he,mulVec_smul,he,smul_smul,smul_smul,lamC,qa,sq,sub_smul,sub_smul]

theorem row_combination (k l : ℕ) {x : V → ℝ} (hs : ∑ i, x i = 1)
    (he : G.adjMatrix ℝ *ᵥ x = mu G • x) :
    lamC G k l = ∑ i, x i * rowC G k l i := by
  have hn : x ≠ 0 := fun h => by simp [h] at hs
  have hc : (matC G k l)ᵀ = matC G k l := by
    rw [matC,transpose_sub,transpose_sub,transpose_pow,transpose_smul,transpose_smul,
      transpose_one,G.isSymm_adjMatrix.eq]
  change _ = x ⬝ᵥ (matC G k l *ᵥ (fun _ => 1))
  rw [dotProduct_mulVec,← mulVec_transpose,hc,(prove_claim_41 V G k l x hn he).2,
    smul_dotProduct,smul_eq_mul]
  simp [dotProduct,hs]

def claim_42 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → lamC G k l ≤ 0

theorem prove_claim_42 : claim_42 := by
  intro V fv nv dv G dg k l hkl h
  obtain ⟨x,hx,hs,he⟩ := perron G
  rw [row_combination G k l hs he]
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hx i)
    (prove_claim_40 V G k l hkl h i)

theorem sharp_iff {k l : ℕ} (hkl : k ≤ l) (h : avoids G k l) (hc : G.Connected) :
    lamC G k l = 0 ↔ sharpPairs G k l := by
  obtain ⟨x,hx,hs,he⟩ := perron G
  have hle (i) (_ : i ∈ univ) := mul_nonpos_of_nonneg_of_nonpos (hx i) (row_sign G hkl h i).1
  rw [row_combination G k l hs he,sum_eq_zero_iff_of_nonpos hle]
  constructor
  · intro heq i
    exact (row_sign G hkl h i).2.mp ((mul_eq_zero.mp (heq i (mem_univ i))).resolve_left
      (perron_pos G hc hx hs he i).ne')
  intro heq i _
  rw [(row_sign G hkl h i).2.mpr (heq i),mul_zero]

theorem root_nonneg {a b : ℝ} (hb : 0 ≤ b) : 0 ≤ rightRoot a b := by
  have h := Real.le_sqrt_of_sq_le (show (-a)^2 ≤ a^2+4*b by nlinarith)
  unfold rightRoot
  linarith

theorem root_identity {a b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    qa a b x = (x-rightRoot a b) * (x + (Real.sqrt (a^2+4*b)-a)/2) := by
  have h := Real.sq_sqrt (show 0 ≤ a^2+4*b by positivity)
  unfold qa rightRoot
  linarith

theorem qa_iff {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    qa a b x ≤ 0 ↔ x ≤ rightRoot a b := by
  have h := Real.le_sqrt_of_sq_le (show a^2 ≤ a^2+4*b by linarith)
  rw [root_identity hb]
  constructor
  · intro ht
    by_contra! hn
    have hp := lt_of_le_of_lt (root_nonneg hb) hn
    exact ht.not_gt (mul_pos (sub_pos.mpr hn) (by linarith))
  intro ht
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)

theorem qa_zero {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x) :
    qa a b x = 0 ↔ x = rightRoot a b := by
  have h := Real.le_sqrt_of_sq_le (show a^2 ≤ a^2+4*b by linarith)
  have hp : 0 < x + (Real.sqrt (a^2+4*b)-a)/2 := by linarith
  rw [root_identity hb,mul_eq_zero,or_iff_left hp.ne',sub_eq_zero]

theorem b_nonneg {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 ≤ coeffB n l :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (by positivity)

def claim_43 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l →
    mu G ≤ rootC (Fintype.card V) k l

theorem prove_claim_43 : claim_43 := by
  intro V fv nv dv G dg k l hkl h
  exact (qa_iff (b_nonneg Fintype.card_pos _) (mu_nonneg G)).mp
    (prove_claim_42 V G k l hkl h)

def claim_44 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → mu G ≤ boundC G k l

theorem prove_claim_44 : claim_44 := by
  intro V fv nv dv G dg k l hkl h
  exact le_min (mu_le_max G) (prove_claim_43 V G k l hkl h)

def firstCase (k l : ℕ) : Prop :=
  (G.maxDegree:ℝ)^2 - G.maxDegree * coeffA k l ≤ coeffB (Fintype.card V) l ∧
    G.IsRegularOfDegree G.maxDegree

def secondCase (k l : ℕ) : Prop :=
  coeffB (Fintype.card V) l < (G.maxDegree:ℝ)^2 - G.maxDegree * coeffA k l ∧ sharpPairs G k l

omit [DecidableEq V] in
theorem cut_iff (k l : ℕ) :
    (G.maxDegree:ℝ)^2 - G.maxDegree * coeffA k l ≤ coeffB (Fintype.card V) l ↔
    (G.maxDegree:ℝ) ≤ rootC (Fintype.card V) k l := by
  rw [rootC,← qa_iff (b_nonneg Fintype.card_pos _) (Nat.cast_nonneg _),qa,
    sub_nonpos,mul_comm (coeffA k l)]

theorem pos_when_large {k l : ℕ} (h : rootC (Fintype.card V) k l < (G.maxDegree:ℝ)) :
    0 < mu G := by
  have hd : 0 < (G.maxDegree:ℝ) := lt_of_le_of_lt
    (root_nonneg (b_nonneg Fintype.card_pos _)) h
  apply mu_pos_of_edges
  rw [card_pos,edgeFinset_nonempty,ne_eq,← G.maxDegree_eq_zero_iff]
  exact (show 0 < G.maxDegree by exact_mod_cast hd).ne'

def claim_45 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l →
    G.Connected → mu G = boundC G k l →
    ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧ G.adjMatrix ℝ *ᵥ x = mu G • x

theorem prove_claim_45 : claim_45 := by
  intro V fv nv dv G dg k l hkl h hc hm
  obtain ⟨x,hx,hs,he⟩ := perron G
  exact ⟨x,perron_pos G hc hx hs he,hs,he⟩

def claim_46 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → G.Connected →
    mu G = G.maxDegree → (G.maxDegree:ℝ) ≤ rootC (Fintype.card V) k l → firstCase G k l

theorem prove_claim_46 : claim_46 := by
  intro V fv nv dv G dg k l hkl h hc hm hd
  exact ⟨(cut_iff G k l).mpr hd,(mu_eq_max G hc).mp hm⟩

def claim_47 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → G.Connected →
    mu G = rootC (Fintype.card V) k l → rootC (Fintype.card V) k l < (G.maxDegree:ℝ) →
    coeffB (Fintype.card V) l < (G.maxDegree:ℝ)^2 - G.maxDegree * coeffA k l ∧
      lamC G k l = 0

theorem prove_claim_47 : claim_47 := by
  intro V fv nv dv G dg k l hkl h hc hm hd
  exact ⟨lt_of_not_ge fun ht => hd.not_ge ((cut_iff G k l).mp ht),
    (qa_zero (b_nonneg Fintype.card_pos _) (pos_when_large G hd)).mpr hm⟩

def claim_48 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → G.Connected →
    mu G = rootC (Fintype.card V) k l → rootC (Fintype.card V) k l < (G.maxDegree:ℝ) →
    ∀ x : V → ℝ, (∀ i, 0 < x i) → ∑ i, x i = 1 → G.adjMatrix ℝ *ᵥ x = mu G • x →
      lamC G k l = ∑ i, x i * rowC G k l i ∧
      (∀ i, rowC G k l i ≤ 0) ∧ (∀ i, rowC G k l i = 0) ∧ sharpPairs G k l

theorem prove_claim_48 : claim_48 := by
  intro V fv nv dv G dg k l hkl h hc hm hd x hx hs he
  have hz := (prove_claim_47 V G k l hkl h hc hm hd).2
  have heq := (sharp_iff G hkl h hc).mp hz
  exact ⟨row_combination G k l hs he,prove_claim_40 V G k l hkl h,
    fun i => (row_sign G hkl h i).2.mpr (heq i), heq⟩

def claim_49 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → G.Connected →
    (mu G = boundC G k l ↔ firstCase G k l ∨ secondCase G k l)

theorem prove_claim_49 : claim_49 := by
  intro V fv nv dv G dg k l hkl h hc
  rcases le_or_gt (G.maxDegree:ℝ) (rootC (Fintype.card V) k l) with hd|hd
  · rw [boundC,min_eq_left hd,firstCase,secondCase, and_iff_right ((cut_iff G k l).mpr hd),mu_eq_max G hc]
    have hn := ((cut_iff G k l).mpr hd).not_gt
    tauto
  rw [boundC,min_eq_right hd.le]
  have hq := (qa_zero (a := coeffA k l) (b_nonneg (n := Fintype.card V) Fintype.card_pos l)
    (pos_when_large G hd))
  change lamC G k l = 0 ↔ mu G = rootC (Fintype.card V) k l at hq
  have hg := mt (cut_iff G k l).mp hd.not_ge
  rw [← hq,sharp_iff G hkl h hc,firstCase,secondCase, and_iff_right (lt_of_not_ge hg)]
  tauto

noncomputable def oldC (k l : ℕ) :=
  rightRoot ((k:ℝ)-l) ((G.maxDegree:ℝ) + coeffB (Fintype.card V) l)

omit [DecidableEq V] in
theorem bound_compare (k l : ℕ) : boundC G k l ≤ oldC G k l := by
  have hb := b_nonneg (n := Fintype.card V) Fintype.card_pos l
  have hu : 0 ≤ boundC G k l :=
    le_min (by positivity) (root_nonneg hb)
  have hs := (qa_iff (a := coeffA k l) hb hu).mpr (min_le_right _ _)
  have hd : boundC G k l ≤ (G.maxDegree:ℝ) := min_le_left _ _
  apply (qa_iff (add_nonneg (Nat.cast_nonneg _) hb) hu).mp
  unfold qa coeffA at hs
  unfold qa
  linarith

def claim_50 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → l ≤ G.maxDegree →
    avoids G k l → G.Connected → mu G ≤ boundC G k l → mu G ≤ oldC G k l

theorem prove_claim_50 : claim_50 := by
  intro V fv nv dv G dg k l hkl hl h hc hm
  exact hm.trans (bound_compare G k l)

def claim_51 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → l ≤ G.maxDegree →
    avoids G k l → G.Connected → mu G ≤ oldC G k l

theorem prove_claim_51 : claim_51 := by
  intro V fv nv dv G dg k l hkl hl h hc
  exact prove_claim_50 V G k l hkl hl h hc (prove_claim_44 V G k l hkl h)

omit [Nonempty V] [DecidableEq V] in
theorem sharp_to_avoid {k l : ℕ} (hkl : k ≤ l) (hp : sharpPairs G k l) :
    avoids G k l := (avoids_iff G hkl).mpr fun i j hij => (hp i j hij).le

omit [Nonempty V] [DecidableEq V] in
theorem sharp_srg {d k l : ℕ} (h : G.IsSRGWith (Fintype.card V) d k l) :
    sharpPairs G k l := by
  intro i j hij
  unfold cn target
  split_ifs with he
  · exact h.of_adj i j he
  exact h.of_not_adj hij he

theorem srg_boundary {d k l : ℕ} (hkl : k ≤ l) (hc : G.Connected)
    (h : G.IsSRGWith (Fintype.card V) d k l) :
    (G.maxDegree:ℝ)^2 - G.maxDegree * coeffA k l = coeffB (Fintype.card V) l := by
  have hp := sharp_srg G h
  have hz := (sharp_iff G hkl (sharp_to_avoid G hkl hp) hc).mpr hp
  have hm : mu G = G.maxDegree := (mu_eq_max G hc).mpr (by rw [h.regular.maxDegree_eq]; exact h.regular)
  rw [lamC,qa,hm,mul_comm (coeffA k l),sub_eq_zero] at hz
  exact hz

def claim_52 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ d k l : ℕ, k ≤ l → G.Connected →
    G.IsSRGWith (Fintype.card V) d k l →
      (G.maxDegree:ℝ)^2 - G.maxDegree * coeffA k l > coeffB (Fintype.card V) l ∧
      ∀ i j : V, i ≠ j → cn G i j = if G.Adj i j then k else l

theorem refute_claim_52 : ¬ claim_52 := by
  intro h
  have hp : sharpPairs (cycleGraph 5) 0 1 := by
    intro i j hij
    rw [← inter_card,cycleGraph_neighborFinset,cycleGraph_neighborFinset]
    unfold target
    revert hij j i
    decide
  have hr : (cycleGraph 5).IsSRGWith (Fintype.card (Fin 5)) 2 0 1 := by
    refine ⟨rfl, fun i => cycleGraph_degree_three_le, ?_, ?_⟩
    · intro i j hij
      simpa [cn,target,hij] using hp i j hij.ne
    · intro i j hij hn
      simpa [cn,target,hn] using hp i j hij
  have h0 := Nat.zero_le 1
  have hc : (cycleGraph 5).Connected := connected_cycleGraph_add_one
  exact (h _ _ 2 0 1 h0 hc hr).1.ne (srg_boundary _ h0 hc hr).symm

omit [Nonempty V] in
theorem sharp_star (r : V) : sharpPairs (starGraph r) 0 1 := by
  intro i j hij
  rw [← inter_card,target]
  by_cases h : (starGraph r).Adj i j
  · rw [ite_eq_left h]
    have he : (starGraph r).neighborFinset j ∩ (starGraph r).neighborFinset i = ∅ := by
      ext x
      simp only [mem_inter,mem_neighborFinset,starGraph_adj,notMem_empty,iff_false]
      rw [starGraph_adj] at h
      grind
    rw [he,card_empty]
  rw [ite_eq_right h]
  have he : (starGraph r).neighborFinset j ∩ (starGraph r).neighborFinset i = {r} := by
    ext x
    simp only [mem_inter,mem_neighborFinset,starGraph_adj,mem_singleton]
    rw [starGraph_adj] at h
    grind
  rw [he,card_singleton]

omit [Nonempty V] in
theorem max_star (r : V) : (starGraph r).maxDegree = Fintype.card V - 1 := by
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro v
    have := (starGraph r).degree_lt_card_verts v
    omega
  rw [← degree_starGraph_center (r := r)]
  exact degree_le_maxDegree _ _

omit [Nonempty V] in
theorem star_strict (r : V) (hn : 3 ≤ Fintype.card V) : secondCase (starGraph r) 0 1 := by
  refine ⟨?_,sharp_star r⟩
  rw [max_star, Nat.cast_sub (by omega)]
  have h : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  norm_num [coeffA,coeffB]
  nlinarith

def claim_53 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : V), 3 ≤ Fintype.card V →
    (starGraph r).Connected ∧
    (starGraph r).minDegree < (starGraph r).maxDegree ∧ secondCase (starGraph r) 0 1

theorem prove_claim_53 : claim_53 := by
  intro V fv dv r hn
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne r
  refine ⟨connected_starGraph r,?_,star_strict r hn⟩
  apply lt_of_le_of_lt ((starGraph r).minDegree_le_degree v)
  rw [degree_starGraph_of_ne_center hv,max_star]
  omega

def mate {t : ℕ} (i : Fin t × Bool) : Fin t × Bool := (i.1, !i.2)

theorem mate_inv {t : ℕ} (i : Fin t × Bool) : mate (mate i) = i := by simp [mate]

theorem mate_ne {t : ℕ} (i : Fin t × Bool) : mate i ≠ i := by
  intro h
  have := congrArg Prod.snd h
  cases hi : i.2 <;> simp [mate,hi] at this

def friends (t : ℕ) : SimpleGraph (Option (Fin t × Bool)) where
  Adj x y := match x,y with
    | none, none => False
    | some i, some j => mate i = j
    | _, _ => True
  symm := by
    constructor
    rintro (_|i) (_|j) h
    · exact h
    · trivial
    · trivial
    · change mate i = j at h
      exact h ▸ mate_inv i
  loopless := by
    constructor
    rintro (_|i)
    · exact id
    · exact mate_ne i

theorem friends_center (t : ℕ) : (friends t).degree none = 2*t := by
  have h : (friends t).neighborFinset none = univ.erase none := by
    ext i
    rw [mem_neighborFinset]
    cases i <;> simp [friends]
  rw [← card_neighborFinset_eq_degree,h,card_erase_of_mem (mem_univ _)]
  simp [Fintype.card_option,mul_comm]

theorem friends_leaf {t : ℕ} (i : Fin t × Bool) :
    (friends t).neighborFinset (some i) = {none, some (mate i)} := by
  ext j
  rw [mem_neighborFinset]
  cases j <;> simp [friends,eq_comm]

theorem sharp_friends (t : ℕ) : sharpPairs (friends t) 1 1 := by
  intro i j hij
  rw [← inter_card,target,ite_self]
  rcases i with _|i <;> rcases j with _|j
  · contradiction
  · rw [friends_leaf]
    have he : ({none, some (mate j)} ∩ (friends t).neighborFinset none) =
        ({some (mate j)} : Finset (Option (Fin t × Bool))) := by
      ext x
      rw [mem_inter,mem_neighborFinset]
      cases x <;> simp [friends]
    rw [he,card_singleton]
  · rw [inter_comm,friends_leaf]
    have he : ({none, some (mate i)} ∩ (friends t).neighborFinset none) =
        ({some (mate i)} : Finset (Option (Fin t × Bool))) := by
      ext x
      rw [mem_inter,mem_neighborFinset]
      cases x <;> simp [friends]
    rw [he,card_singleton]
  · rw [friends_leaf,friends_leaf]
    have hm : mate i ≠ mate j := by
      intro he
      apply hij
      simpa [mate_inv] using congrArg (fun x => some (mate x)) he
    have he : ({none, some (mate j)} ∩ {none, some (mate i)}) =
        ({none} : Finset (Option (Fin t × Bool))) := by
      ext x
      simp
      grind
    rw [he,card_singleton]

def claim_54 : Prop :=
  ∀ t : ℕ, 2 ≤ t → (friends t).Connected ∧ (friends t).minDegree < (friends t).maxDegree ∧
    secondCase (friends t) 1 1

theorem prove_claim_54 : claim_54 := by
  intro t ht
  have hd : 2*t ≤ (friends t).maxDegree := by
    rw [← friends_center]
    exact degree_le_maxDegree _ _
  refine ⟨?_,?_,?_,sharp_friends t⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨none,?_⟩
    rintro (_|i)
    · exact Reachable.rfl
    exact Adj.reachable (show (friends t).Adj none (some i) from trivial)
  · let i : Fin t × Bool := (⟨0,by omega⟩,false)
    apply lt_of_le_of_lt ((friends t).minDegree_le_degree (some i))
    rw [← card_neighborFinset_eq_degree,friends_leaf,card_pair (by simp)]
    omega
  · have h1 : (2:ℝ)*t ≤ (friends t).maxDegree := by exact_mod_cast hd
    have h2 : (4:ℝ) ≤ (friends t).maxDegree := by exact_mod_cast (show 4 ≤ (friends t).maxDegree by omega)
    norm_num [coeffA,coeffB,Fintype.card_option]
    nlinarith

def claim_55 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k l : ℕ, k ≤ l → avoids G k l → G.Connected →
    mu G = rootC (Fintype.card V) k l → rootC (Fintype.card V) k l < (G.maxDegree:ℝ) →
    ∀ u,
    let A := G.neighborFinset u
    let B := others G u
    (∑ v ∈ A, ((G.degree v:ℝ) - k - 1)) = ∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ B).card:ℝ)) = between G A B ∧
    between G A B = ∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ) ∧
    (∑ v ∈ A, ((G.neighborFinset v ∩ A).card:ℝ)) =
      ((Fintype.card V:ℝ) - G.degree u - 1) * l

theorem refute_claim_55 : ¬ claim_55 := by
  intro h
  let H := starGraph (0 : Fin 4)
  have hp : secondCase H 0 1 := star_strict _ (by simp)
  have ha := sharp_to_avoid H (Nat.zero_le 1) hp.2
  have hc : H.Connected := connected_starGraph _
  have he := (prove_claim_49 (Fin 4) H 0 1 (Nat.zero_le _) ha hc).mpr (Or.inr hp)
  have hr : rootC (Fintype.card (Fin 4)) 0 1 < (H.maxDegree:ℝ) :=
    lt_of_not_ge fun hw => hp.1.not_ge ((cut_iff H 0 1).mpr hw)
  rw [boundC,min_eq_right hr.le] at he
  have hb := (h _ H 0 1 (Nat.zero_le _) ha hc he hr 1).2.2.2
  have ht (v) (hv : v ∈ H.neighborFinset 1) :
      ((H.neighborFinset v ∩ H.neighborFinset 1).card:ℝ) = 0 := by
    have hadj := (H.mem_neighborFinset _ _).mp hv
    rw [inter_card,hp.2 _ _ hadj.ne,target,ite_eq_left hadj,Nat.cast_zero]
  rw [sum_congr rfl ht] at hb
  have hd : H.degree 1 = 1 := degree_starGraph_of_ne_center (by decide : (1 : Fin 4) ≠ 0)
  norm_num [hd] at hb

omit [Nonempty V] [DecidableEq V] in
theorem bip_exclusion :
    ¬(pairPattern false (G.maxDegree+1)).IsContained G := by
  rw [pattern_copy]
  rintro ⟨i,j,_,_,h⟩
  exact (Nat.not_succ_le_self _) (h.trans
    ((G.card_commonNeighbors_le_degree_left i j).trans (G.degree_le_maxDegree i)))

theorem at_max_degree {k : ℕ} (hk : k ≤ G.maxDegree)
    (hb : ¬(pairPattern true (k+1)).IsContained G) :
    mu G ≤ boundC G k G.maxDegree ∧ boundC G k G.maxDegree ≤ oldC G k G.maxDegree :=
  ⟨prove_claim_44 V G k _ hk ⟨fun x => hb ((containsPattern_iff G _ _).mp x),fun x => bip_exclusion G ((containsPattern_iff G _ _).mp x)⟩,bound_compare G k _⟩

theorem triangle_free {l : ℕ} (h : G.CliqueFree 3)
    (hb : ¬(pairPattern false (l+1)).IsContained G) :
    mu G ≤ boundC G 0 l ∧ boundC G 0 l ≤ oldC G 0 l := by
  have ha : ¬(pairPattern true 1).IsContained G := by
    rw [pattern_copy]
    rintro ⟨i,j,hij,he,hn⟩
    obtain ⟨⟨v,hv⟩⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (G.commonNeighbors i j) from hn)
    exact h {i,j,v} (by
      refine ⟨?_,?_⟩
      · intro a ha b hb hab
        simp only [mem_coe,mem_insert,mem_singleton] at ha hb
        have hij' := he rfl
        have hv' := (G.mem_commonNeighbors.mp hv)
        grind [SimpleGraph.adj_comm]
      · rw [card_insert_of_notMem (by simp [hij,hv.1.ne]),card_pair hv.2.ne])
  exact ⟨prove_claim_44 V G 0 _ (Nat.zero_le _) ⟨fun x => ha ((containsPattern_iff G _ _).mp x),fun x => hb ((containsPattern_iff G _ _).mp x)⟩,bound_compare G 0 _⟩

def claim_56 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V → subregular G →
    (∃ u, exceptional G u G.minDegree (G.minDegree+1)) ∨
    (∃ u, exceptional G u G.maxDegree (G.maxDegree-1))

theorem prove_claim_56 : claim_56 := by
  rintro V fv nv dv G dg hn ⟨hg,hh|hl⟩
  · exact Or.inl (high_exception G hg hh)
  exact Or.inr (low_exception G hg hl)

def claim_57 : Prop :=
  ∀ (n : ℕ) [NeZero n] (r : ℕ), 0 < r → r ≤ n → ∀ x : ℝ,
    (((turanGraph n r).adjMatrix ℝ).charpoly.eval x = 0 ↔
      x^r = clSum (turanGraph n r) r x)

theorem refute_claim_57 : ¬ claim_57 := by
  intro h
  have hz := h 3 2 (by decide) (by decide) 0
  rw [turan_factor (by decide) (by decide) (by decide)] at hz
  have hs := hz.mp (by norm_num)
  rw [clSum,Icc_self,sum_singleton] at hs
  have hpos := turan_pos 3 2 2 (by decide) le_rfl
  norm_num at hs
  exact (show (0:ℝ) < kc (turanGraph 3 2) 2 by exact_mod_cast hpos).ne hs

end Audit.A3835
