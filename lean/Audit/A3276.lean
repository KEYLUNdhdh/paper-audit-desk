import Mathlib

set_option autoImplicit false

namespace Audit.A3276

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def nbh (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∈ S ∨ ∃ u ∈ S, G.Adj v u

noncomputable def rem (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ \ nbh G S

theorem mem_nbh {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ nbh G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj v u := by
  classical
  simp only [nbh, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_rem {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ rem G S ↔ v ∉ nbh G S := by
  classical
  simp only [rem, Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem nbh_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) : nbh G S ⊆ nbh G T := by
  classical
  intro v hv
  rw [mem_nbh] at hv ⊢
  rcases hv with h1 | ⟨u, hu, ha⟩
  · exact Or.inl (h h1)
  · exact Or.inr ⟨u, h hu, ha⟩

theorem nbh_empty (G : SimpleGraph V) : nbh G (∅ : Finset V) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  rw [mem_nbh] at hv
  rcases hv with h | ⟨u, hu, ha⟩
  · exact absurd h (Finset.notMem_empty v)
  · exact absurd hu (Finset.notMem_empty u)

theorem rem_empty (G : SimpleGraph V) : rem G (∅ : Finset V) = Finset.univ := by
  classical
  unfold rem
  rw [nbh_empty, Finset.sdiff_empty]

theorem rem_univ (G : SimpleGraph V) : rem G (Finset.univ : Finset V) = ∅ := by
  classical
  unfold rem
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  rw [Finset.mem_sdiff] at hv
  exact hv.2 (by rw [mem_nbh]; exact Or.inl (Finset.mem_univ v))

theorem nbh_union (G : SimpleGraph V) (S T : Finset V) :
    nbh G (S ∪ T) = nbh G S ∪ nbh G T := by
  classical
  ext v
  simp only [mem_nbh, Finset.mem_union]
  constructor
  · rintro (h | ⟨u, hu, ha⟩)
    · rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases hu with hu | hu
      · exact Or.inl (Or.inr ⟨u, hu, ha⟩)
      · exact Or.inr (Or.inr ⟨u, hu, ha⟩)
  · rintro (h | h)
    · rcases h with h | ⟨u, hu, ha⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨u, Or.inl hu, ha⟩
    · rcases h with h | ⟨u, hu, ha⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨u, Or.inr hu, ha⟩

theorem rem_union (G : SimpleGraph V) (S T : Finset V) :
    rem G (S ∪ T) = rem G S \ nbh G T := by
  classical
  unfold rem
  rw [nbh_union]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]

noncomputable def nbIn (G : SimpleGraph V) (T : Finset V) (v : V) : Finset V := by
  classical
  exact T.filter fun u => G.Adj v u

noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (nbIn G Finset.univ v).card

theorem mem_nbIn {G : SimpleGraph V} {T : Finset V} {v u : V} :
    u ∈ nbIn G T v ↔ u ∈ T ∧ G.Adj v u := by
  classical
  simp only [nbIn, Finset.mem_filter]

def IndepOn (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ v ∈ T, ∀ u ∈ T, ¬ G.Adj v u

def MaxDegOn (G : SimpleGraph V) (T : Finset V) (k : ℕ) : Prop :=
  ∀ v ∈ T, (nbIn G T v).card ≤ k

def IsolSet (G : SimpleGraph V) (S : Finset V) : Prop := IndepOn G (rem G S)

def IsolSetK (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop := MaxDegOn G (rem G S) k

def IsDom (G : SimpleGraph V) (S : Finset V) : Prop := ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u

theorem rem_eq_empty_of_dom {G : SimpleGraph V} {S : Finset V} (h : IsDom G S) :
    rem G S = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  rw [mem_rem, mem_nbh] at hv
  rcases Classical.em (v ∈ S) with hS | hS
  · exact hv (Or.inl hS)
  · obtain ⟨u, hu, ha⟩ := h v hS
    exact hv (Or.inr ⟨u, hu, ha⟩)

theorem exists_isol (G : SimpleGraph V) :
    ∃ k, ∃ S : Finset V, S.card = k ∧ IsolSet G S := by
  classical
  refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
  show IndepOn G (rem G Finset.univ)
  rw [rem_univ]
  exact fun v hv => absurd hv (Finset.notMem_empty v)

theorem exists_isolK (G : SimpleGraph V) (k : ℕ) :
    ∃ j, ∃ S : Finset V, S.card = j ∧ IsolSetK G k S := by
  classical
  refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
  show MaxDegOn G (rem G Finset.univ) k
  rw [rem_univ]
  exact fun v hv => absurd hv (Finset.notMem_empty v)

theorem exists_dom (G : SimpleGraph V) :
    ∃ k, ∃ S : Finset V, S.card = k ∧ IsDom G S := by
  classical
  refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
  intro v hv
  exact absurd (Finset.mem_univ v) hv

noncomputable def iota (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_isol G)

theorem iota_spec (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = iota G ∧ IsolSet G S := by
  classical
  exact Nat.find_spec (exists_isol G)

theorem iota_le (G : SimpleGraph V) {S : Finset V} (h : IsolSet G S) : iota G ≤ S.card := by
  classical
  exact Nat.find_min' (exists_isol G) ⟨S, rfl, h⟩

noncomputable def iotak (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_isolK G k)

theorem iotak_spec (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Finset V, S.card = iotak G k ∧ IsolSetK G k S := by
  classical
  exact Nat.find_spec (exists_isolK G k)

theorem iotak_le (G : SimpleGraph V) (k : ℕ) {S : Finset V} (h : IsolSetK G k S) :
    iotak G k ≤ S.card := by
  classical
  exact Nat.find_min' (exists_isolK G k) ⟨S, rfl, h⟩

noncomputable def gamma (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_dom G)

theorem gamma_spec (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = gamma G ∧ IsDom G S := by
  classical
  exact Nat.find_spec (exists_dom G)

theorem gamma_le (G : SimpleGraph V) {S : Finset V} (h : IsDom G S) : gamma G ≤ S.card := by
  classical
  exact Nat.find_min' (exists_dom G) ⟨S, rfl, h⟩

def GraphTy : Type := Σ m : ℕ, SimpleGraph (Fin (m + 1))

def Occurs (G : SimpleGraph V) (T : Finset V) (H : GraphTy) : Prop :=
  ∃ f : Fin (H.1 + 1) → V, (∀ i, f i ∈ T) ∧ Function.Injective f ∧
    ∀ i j : Fin (H.1 + 1), H.2.Adj i j → G.Adj (f i) (f j)

def IsolSetF (G : SimpleGraph V) (Fam : Set GraphTy) (S : Finset V) : Prop :=
  ∀ H ∈ Fam, ¬ Occurs G (rem G S) H

theorem exists_isolF (G : SimpleGraph V) (Fam : Set GraphTy) :
    ∃ k, ∃ S : Finset V, S.card = k ∧ IsolSetF G Fam S := by
  classical
  refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
  intro H _ hocc
  obtain ⟨f, hf, -⟩ := hocc
  rw [rem_univ] at hf
  exact absurd (hf 0) (Finset.notMem_empty _)

noncomputable def iotaF (G : SimpleGraph V) (Fam : Set GraphTy) : ℕ := by
  classical
  exact Nat.find (exists_isolF G Fam)

theorem iotaF_spec (G : SimpleGraph V) (Fam : Set GraphTy) :
    ∃ S : Finset V, S.card = iotaF G Fam ∧ IsolSetF G Fam S := by
  classical
  exact Nat.find_spec (exists_isolF G Fam)

theorem iotaF_le (G : SimpleGraph V) (Fam : Set GraphTy) {S : Finset V}
    (h : IsolSetF G Fam S) : iotaF G Fam ≤ S.card := by
  classical
  exact Nat.find_min' (exists_isolF G Fam) ⟨S, rfl, h⟩

def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (Fam Fam' : Set GraphTy), Fam' ⊆ Fam → iotaF G Fam' ≤ iotaF G Fam

def claim_2 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) (Fam : Set GraphTy),
    iotaF G Fam ≤ gamma G

def claim_3 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → k ≤ n - 1 →
    iotak (⊤ : SimpleGraph (Fin n)) k = 1 ∧ iotak (⊥ : SimpleGraph (Fin n)) k = 0

def claim_4 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
    iota G = 0 ↔ ∀ u v : α, ¬ G.Adj u v

def claim_5 : Prop :=
  (∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      (∀ u v : α, G.Reachable u v) → 3 ≤ Fintype.card α →
        ¬ (Fintype.card α = 5 ∧ ∀ v, deg G v = 2) → 3 * iota G ≤ Fintype.card α)
    ∧ (∀ m : ℕ, 1 ≤ m → ∃ (G : SimpleGraph (Fin (3 * m))),
        (∀ u v : Fin (3 * m), G.Reachable u v) ∧ iota G = m)

def claim_6 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) (D : ℕ),
    (∀ v, D ≤ deg G v) → (∃ v, deg G v = D) →
      3 ≤ iota (Gᶜ) → iota G + iota (Gᶜ) ≤ D + 1

def claim_7 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) (k : ℕ) (Fam : Set GraphTy),
    (∀ H ∈ Fam, ∃ i : Fin (H.1 + 1), k + 1 ≤ deg H.2 i) →
      iotaF G Fam ≤ iotak G k

def claim_8 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) (D : ℕ),
    (∀ v, D ≤ deg G v) → (∃ v, deg G v = D) → D ≤ 1 → iota (Gᶜ) = 1

theorem prove_claim_1 : claim_1 := by
  intro α _ _ G Fam Fam' h
  obtain ⟨S, hcard, hiso⟩ := iotaF_spec G Fam
  have hle : iotaF G Fam' ≤ S.card := by
    apply iotaF_le G Fam'
    intro H hH
    exact hiso H (h hH)
  omega

theorem prove_claim_2 : claim_2 := by
  intro α _ _ G Fam
  obtain ⟨S, hcard, hdom⟩ := gamma_spec G
  have hle : iotaF G Fam ≤ S.card := by
    apply iotaF_le G Fam
    intro H _ hocc
    rw [rem_eq_empty_of_dom (G := G) hdom] at hocc
    obtain ⟨f, hf, -⟩ := hocc
    exact absurd (hf 0) (Finset.notMem_empty _)
  omega

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h1 := (h 2 1 (by norm_num) (by norm_num)).1
  have h0 : iotak (⊤ : SimpleGraph (Fin 2)) 1 = 0 := by
    have hle : iotak (⊤ : SimpleGraph (Fin 2)) 1 ≤ 0 := by
      have h1' : iotak (⊤ : SimpleGraph (Fin 2)) 1 ≤ 0 := by
        have hb := iotak_le (G := (⊤ : SimpleGraph (Fin 2))) (k := 1) (S := (∅ : Finset (Fin 2)))
          (show MaxDegOn (⊤ : SimpleGraph (Fin 2)) (rem (⊤ : SimpleGraph (Fin 2)) ∅) 1 from by
            intro v hv
            have hsub : nbIn (⊤ : SimpleGraph (Fin 2))
                (rem (⊤ : SimpleGraph (Fin 2)) (∅ : Finset (Fin 2))) v
                ⊆ Finset.univ.erase v := by
              intro u hu
              rw [rem_empty] at hu
              obtain ⟨-, hadj⟩ := mem_nbIn.mp hu
              exact Finset.mem_erase.mpr
                ⟨Ne.symm ((SimpleGraph.top_adj v u).mp hadj), Finset.mem_univ u⟩
            have hc := Finset.card_le_card hsub
            have hc2 : (Finset.univ.erase v).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                Fintype.card_fin]
            omega)
        simpa using hb
      omega
    omega
  omega

theorem prove_claim_4 : claim_4 := by
  intro α _ _ G
  constructor
  · intro h
    obtain ⟨S, hcard, hiso⟩ := iota_spec G
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    intro u v huv
    have hu : u ∈ rem G (∅ : Finset α) := by
      rw [rem_empty]; exact Finset.mem_univ u
    have hv : v ∈ rem G (∅ : Finset α) := by
      rw [rem_empty]; exact Finset.mem_univ v
    exact hiso u hu v hv huv
  · intro h
    have hle : iota G ≤ 0 := by
      have h1 := iota_le G (S := (∅ : Finset α)) (by
        show IndepOn G (rem G ∅)
        rw [rem_empty]
        intro u _ v _ huv
        exact h u v huv)
      simpa using h1
    omega

theorem nbIn_top (n : ℕ) (v : Fin n) :
    nbIn (⊤ : SimpleGraph (Fin n)) (Finset.univ : Finset (Fin n)) v = Finset.univ.erase v := by
  classical
  ext u
  rw [mem_nbIn, Finset.mem_erase]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨((SimpleGraph.top_adj v u).mp h).symm, Finset.mem_univ u⟩
  · rintro ⟨h, -⟩
    exact ⟨Finset.mem_univ u, (SimpleGraph.top_adj v u).mpr (Ne.symm h)⟩

theorem deg_top (n : ℕ) (v : Fin n) : deg (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  classical
  unfold deg
  rw [nbIn_top, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem prove_claim_7 : claim_7 := by
  intro α _ _ G k Fam hdeg
  obtain ⟨S, hcard, hiso⟩ := iotak_spec G k
  have hle : iotaF G Fam ≤ S.card := by
    apply iotaF_le G Fam
    intro H hH hocc
    obtain ⟨f, hfT, hinj, hadj⟩ := hocc
    obtain ⟨i, hi⟩ := hdeg H hH
    have hi' : k + 1 ≤ (nbIn H.2 (Finset.univ : Finset (Fin (H.1 + 1))) i).card := hi
    have himg : (nbIn H.2 (Finset.univ : Finset (Fin (H.1 + 1))) i).image f
        ⊆ nbIn G (rem G S) (f i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact mem_nbIn.mpr ⟨hfT j, hadj i j (mem_nbIn.mp hj).2⟩
    have hcimg : ((nbIn H.2 (Finset.univ : Finset (Fin (H.1 + 1))) i).image f).card
        = (nbIn H.2 (Finset.univ : Finset (Fin (H.1 + 1))) i).card :=
      Finset.card_image_of_injOn (fun x _ y _ hxy => hinj hxy)
    have hcle := Finset.card_le_card himg
    have hk : (nbIn G (rem G S) (f i)).card ≤ k := hiso (f i) (hfT i)
    omega
  omega

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hd : ∀ v : Fin 2, 1 ≤ deg (⊤ : SimpleGraph (Fin 2)) v := by
    intro v
    rw [deg_top]
  have hex : ∃ v : Fin 2, deg (⊤ : SimpleGraph (Fin 2)) v = 1 :=
    ⟨0, by rw [deg_top]⟩
  have hone : iota ((⊤ : SimpleGraph (Fin 2))ᶜ) = 1 :=
    h (Fin 2) (⊤ : SimpleGraph (Fin 2)) 1 hd hex (by norm_num)
  have hzero : iota ((⊤ : SimpleGraph (Fin 2))ᶜ) = 0 := by
    have hle : iota ((⊤ : SimpleGraph (Fin 2))ᶜ) ≤ 0 := by
      have hb := iota_le ((⊤ : SimpleGraph (Fin 2))ᶜ) (S := (∅ : Finset (Fin 2)))
        (show IndepOn ((⊤ : SimpleGraph (Fin 2))ᶜ) (rem ((⊤ : SimpleGraph (Fin 2))ᶜ) ∅) from by
          rw [rem_empty]
          intro u _ v _ huv
          rw [SimpleGraph.compl_adj] at huv
          obtain ⟨hne, hnot⟩ := huv
          exact hnot ((SimpleGraph.top_adj u v).mpr hne))
      simpa using hb
    omega
  omega

end Audit.A3276
