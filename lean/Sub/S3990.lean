import Audit.A1744
import Audit.A1744s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3990

open Audit.A1744 Audit.A1744s1
open scoped Classical

theorem same_vertex (k : ℕ) (u : TriWord) :
    u ∈ sierpinskiWords k ↔ u.length = k := by
  induction k generalizing u with
  | zero => simp [sierpinskiWords]
  | succ k ih =>
    cases u <;> simp [sierpinskiWords,List.mem_flatMap,ih]

theorem same_edge (u v : TriWord) :
    sierpinskiAdj u v = true ↔ triAdj u v := by
  induction u generalizing v with
  | nil => simp [sierpinskiAdj,triAdj]
  | cons a s ih =>
    cases v with
    | nil => simp [sierpinskiAdj,triAdj]
    | cons b t =>
      by_cases e : a=b
      · simp [sierpinskiAdj,triAdj,e,ih]
      · rw [sierpinskiAdj,ite_eq_right e,triAdj]
        simp [e,List.eq_replicate_length,and_assoc]

theorem equal_length {u v : TriWord} (e : triAdj u v) : u.length = v.length := by
  induction u generalizing v with
  | nil => simp [triAdj] at e
  | cons a s ih =>
    cases v with
    | nil => simp [triAdj] at e
    | cons b t =>
      rw [triAdj] at e
      rcases e with ⟨_,h⟩|⟨_,h,_⟩
      · simp [ih h]
      · simp [h]

theorem same_walk (u v : TriWord) (l : List TriWord) :
    walkTo u v l = true ↔ (u::l).getLast? = some v ∧ (u::l).IsChain triAdj := by
  induction l generalizing u with
  | nil => simp [walkTo]
  | cons a l ih =>
    simp only [walkTo,Bool.and_eq_true,same_edge,ih,List.getLast?_cons_cons,
      List.isChain_cons_cons]
    tauto

theorem walk_lengths {k : ℕ} {u v : TriWord} (hu : u.length=k)
    {l : List TriWord} (p : walkTo u v l = true) :
    ∀ a ∈ u::l, a.length=k := by
  induction l generalizing u with
  | nil => simpa using hu
  | cons a l ih =>
    obtain ⟨e,r⟩ := Bool.and_eq_true_iff.mp p
    have ha := (equal_length ((same_edge _ _).mp e)).symm.trans hu
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact hu
    exact ih ha r _ m

theorem paths_upto (k : ℕ) (u v : TriWord) (hu : u.length=k) (d : ℕ) :
    canReach k u v d = true ↔ ∃ l, walkTo u v l = true ∧ l.length ≤ d := by
  induction d generalizing u with
  | zero => simp [canReach,walkTo]
  | succ d ih =>
    rw [canReach,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (e|⟨w,m,p⟩)
      · exact ⟨[],e,by simp⟩
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
      obtain ⟨l,r,f⟩ := (ih _ ((same_vertex _ _).mp m)).mp b
      exact ⟨w::l,by simp [walkTo,a,r],by simpa using f⟩
    · rintro ⟨_|⟨w,l⟩,p,c⟩
      · exact Or.inl p
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
      have hw := (equal_length ((same_edge _ _).mp a)).symm.trans hu
      exact Or.inr ⟨w,(same_vertex _ _).mpr hw,Bool.and_eq_true_iff.mpr
        ⟨a,(ih _ hw).mpr ⟨l,b,by simpa using c⟩⟩⟩

theorem pull_back {u v x : TriWord} {p l : List TriWord}
    (h : walkTo u v (p ++ x::l) = true) : walkTo x v l = true := by
  induction p generalizing u with
  | nil => exact (Bool.and_eq_true_iff.mp h).2
  | cons y p ih => exact ih (Bool.and_eq_true_iff.mp h).2

theorem clean_walk {u v : TriWord} {l : List TriWord} (p : walkTo u v l = true) :
    ∃ d, walkTo u v d = true ∧ (u::d).Nodup ∧ d.length ≤ l.length ∧
      (d.length = l.length → d=l) ∧ d ⊆ l := by
  induction l generalizing u with
  | nil => exact ⟨[],p,by simp,le_rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨e,r⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨d,g,k,z,imp,subd⟩ := ih r
    by_cases j : u ∈ a::d
    · obtain ⟨b,t,h⟩ := List.mem_iff_append.mp j
      have gd : walkTo u v (a::d) = true := Bool.and_eq_true_iff.mpr ⟨e,g⟩
      rw [h] at gd k
      have sub := congrArg List.length h
      simp only [List.length_cons,List.length_append] at sub
      exact ⟨t,pull_back gd,(List.nodup_append.mp k).2.1,by simp;omega,(by simp;omega),by
        have s := List.cons_subset_cons a subd
        rw [h] at s
        exact fun _ hh => s (List.mem_append_right _ (List.mem_cons_of_mem _ hh))⟩
    exact ⟨a::d,Bool.and_eq_true_iff.mpr ⟨e,g⟩,List.nodup_cons.mpr ⟨j,k⟩,
      (by simpa using z),fun eq => by rw [imp (by simpa using eq)],List.cons_subset_cons _ subd⟩

theorem from_walk {k : ℕ} {u v : TriWord} {l : List TriWord}
    (a : u.length = k) (p : walkTo u v l = true) (s : (u::l).Nodup) :
    triPath k u v (u::l) :=
  ⟨rfl,((same_walk _ _ _).mp p).1,s,walk_lengths a p,((same_walk _ _ _).mp p).2⟩

theorem to_walk {k : ℕ} {u v : TriWord} {p : List TriWord} (e : triPath k u v p) :
    ∃ l, p=u::l ∧ walkTo u v l = true := by
  cases p with
  | nil => simp [triPath] at e
  | cons x l =>
    have ex : x = u := by simpa using e.1
    subst x
    exact ⟨l,rfl,(same_walk _ _ _).mpr ⟨e.2.1,e.2.2.2.2⟩⟩

theorem shortest_iff {k : ℕ} {u v : TriWord} (a : u.length = k)
    (n : u ≠ v) (l : List TriWord) :
    (walkTo u v l = true ∧ canReach k u v (l.length-1) = false) ↔
    (triPath k u v (u::l) ∧
      ∀ p, triPath k u v p → (u::l).length ≤ p.length) := by
  constructor
  · rintro ⟨p,f⟩
    have m : ∀ d, walkTo u v d = true → l.length ≤ d.length := by
      intro d w
      by_contra! t
      have j := (paths_upto k u v a (l.length-1)).mpr ⟨d,w,by omega⟩
      simp [f] at j
    obtain ⟨d,w,s,h,c,_⟩ := clean_walk p
    have e := c (le_antisymm h (m _ w))
    subst d
    refine ⟨from_walk a p s,?_⟩
    intro r hr
    obtain ⟨d,rfl,t⟩ := to_walk hr
    simpa using m _ t
  · rintro ⟨t,h⟩
    have p := (same_walk _ _ _).mpr ⟨t.2.1,t.2.2.2.2⟩
    refine ⟨p,?_⟩
    by_contra! e
    have z : 0 < l.length := by
      cases l <;> simp_all [walkTo]
    obtain ⟨s,w,c⟩ := (paths_upto k u v a (l.length-1)).mp (by simpa using e)
    obtain ⟨d,r,b,le,_⟩ := clean_walk w
    have j := h _ (from_walk a r b)
    simp only [List.length_cons] at j
    omega

theorem solution : Audit.A1744.claim_1 ↔ Audit.A1744s1.claim_1 := by
  constructor
  · intro claim r i j ij s t a b l path opt
    obtain ⟨w,rfl,_⟩ := to_walk path
    have x : (j::s).length = r+1 := by simp [a]
    have n : j::s ≠ i::t := by simp [Ne.symm ij]
    obtain ⟨p,d⟩ := (shortest_iff x n w).mpr ⟨path,opt⟩
    exact claim r i j s t ij a b w p d
  · intro claim r i j s t ij a b l e f
    have x : (j::s).length = r+1 := by simp [a]
    have n : j::s ≠ i::t := by simp [Ne.symm ij]
    obtain ⟨p,d⟩ := (shortest_iff x n l).mp ⟨e,f⟩
    exact claim r i j ij s t a b ((j::s)::l) p d

end Sub.S3990
