import Mathlib

set_option autoImplicit false

namespace Audit.A3355

def ProperPrefix {α : Type*} (l₁ l₂ : List α) : Prop :=
  List.IsPrefix l₁ l₂ ∧ l₁.length < l₂.length

def EpSet {α : Type*} (E : Set (List α)) (sharp dollar : α) (w : ℕ) : Set (List α) :=
  E ∪ {[sharp], List.replicate w dollar}

def IsPhrase {α : Type*} (Ep : Set (List α)) (w : ℕ) (U d : List α) : Prop :=
  List.IsInfix d U ∧
  ∃ e₁ e₂, e₁ ∈ Ep ∧ e₂ ∈ Ep ∧ List.IsPrefix e₁ d ∧ e₁.length < d.length ∧
    List.IsSuffix e₂ d ∧ e₂.length = w ∧ e₂.length < d.length ∧
    ∀ k e, e ∈ Ep → List.IsPrefix e (d.drop k) → k = 0 ∨ k = d.length - w

def SuffixSet {α : Type*} (D : Set (List α)) (w : ℕ) : Set (List α) :=
  {s | ∃ d ∈ D, List.IsSuffix s d ∧ w < s.length}

def PfpSetup {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α) : Prop :=
  0 < w ∧ sharp ≠ dollar ∧ sharp ∉ Sigma ∧ dollar ∉ Sigma ∧
  (∀ c ∈ Sigma, sharp < c ∧ dollar < c) ∧
  (∀ e ∈ E, e.length = w ∧ ∀ c ∈ e, c ∈ Sigma) ∧
  (∀ c ∈ T, c ∈ Sigma) ∧
  (∀ c : α, c ∈ Sigma ∨ c = sharp ∨ c = dollar) ∧
  (∀ d, d ∈ D ↔ IsPhrase (EpSet E sharp dollar w) w
    (sharp :: (T ++ List.replicate w dollar)) d)

def EntA {α : Type*} (sharp dollar : α) (w : ℕ) (T : List α) (i : ℕ) : List α :=
  if i = T.length then sharp :: (T ++ List.replicate w dollar)
  else T.drop i ++ List.replicate w dollar

def EntB {α : Type*} (dollar : α) (T : List α) (i : ℕ) : List α :=
  (T ++ [dollar]).drop i

def prevChar {α : Type*} (S : List α) (d : α) (i : ℕ) : α :=
  S.getD ((i + S.length - 1) % S.length) d

def IsBWT {α : Type*} [LinearOrder α] (S : List α) (d : α) (bwt : List α) : Prop :=
  ∃ idx : List ℕ, List.Perm idx (List.range S.length) ∧
    List.Pairwise (fun i j => List.Lex (· < ·) (S.drop i) (S.drop j)) idx ∧
    bwt.length = S.length ∧
    ∀ k (hk : k < idx.length), bwt[k]? = some (prevChar S d (idx[k]'hk))

def loCountN (S Q : List ℕ) : ℕ :=
  (List.range S.length).countP (fun i => S.drop i < Q)

def hiCountN (S Q : List ℕ) : ℕ :=
  (List.range S.length).countP
    (fun i => S.drop i < Q ∨ (S.drop i).take Q.length = Q)

def rankBeforeN (S Q : List ℕ) (a d : ℕ) : ℕ :=
  (List.range S.length).countP (fun i => S.drop i < Q ∧ prevChar S d i = a)

def rankThroughN (S Q : List ℕ) (a d : ℕ) : ℕ :=
  (List.range S.length).countP
    (fun i => (S.drop i < Q ∨ (S.drop i).take Q.length = Q) ∧ prevChar S d i = a)

def cCountN (S : List ℕ) (c : ℕ) : ℕ :=
  S.countP (· < c)

def joinPhrases {α : Type*} (w : ℕ) : List (List α) → List α
  | [] => []
  | d :: ds => d ++ ds.flatMap (fun x => x.drop w)

theorem lex_irrefl {α : Type*} [LinearOrder α] (l : List α) :
    ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons h => exact ih h

theorem lex_head_le {α : Type*} [LinearOrder α] {a b : α} {l₁ l₂ : List α}
    (h : List.Lex (· < ·) (a :: l₁) (b :: l₂)) : a ≤ b := by
  cases h with
  | rel hlt => exact le_of_lt hlt
  | cons _ => exact le_rfl

theorem lex_of_properPrefix {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h : ProperPrefix l₁ l₂) : List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact absurd h.2 (lt_irrefl _)
    | cons b l₂ => exact List.Lex.nil
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      have hle := h.1.length_le
      simp at hle
    | cons b l₂ =>
      obtain ⟨t, ht⟩ := h.1
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨hab, ht2⟩ := ht
      subst hab
      apply List.Lex.cons
      apply ih
      constructor
      · exact ⟨t, ht2⟩
      · have hlen := h.2
        simp at hlen ⊢
        exact hlen

theorem lex_append_append {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h : List.Lex (· < ·) l₁ l₂) (h₁ : ¬ ProperPrefix l₁ l₂)
    (h₂ : ¬ ProperPrefix l₂ l₁) (x₁ x₂ : List α) :
    List.Lex (· < ·) (l₁ ++ x₁) (l₂ ++ x₂) := by
  revert h₁ h₂ x₁ x₂
  induction h with
  | nil =>
    intro h₁ _ x₁ x₂
    exfalso
    apply h₁
    constructor
    · exact ⟨_, rfl⟩
    · simp
  | rel hlt =>
    intro _ _ x₁ x₂
    exact List.Lex.rel hlt
  | cons h ih =>
    intro h₁ h₂ x₁ x₂
    apply List.Lex.cons
    apply ih
    · intro hp
      apply h₁
      obtain ⟨t, ht⟩ := hp.1
      constructor
      · exact ⟨t, by simp [ht]⟩
      · have hlen := hp.2
        simp at hlen ⊢
        exact hlen
    · intro hp
      apply h₂
      obtain ⟨t, ht⟩ := hp.1
      constructor
      · exact ⟨t, by simp [ht]⟩
      · have hlen := hp.2
        simp at hlen ⊢
        exact hlen

theorem eq_drop_of_isSuffix {α : Type*} {w : ℕ} {l x : List α}
    (hx : List.IsSuffix x l) (hxlen : x.length = w) :
    x = l.drop (l.length - w) := by
  obtain ⟨pre, hpre⟩ := hx
  have hprelen : pre.length = l.length - w := by
    have h := congrArg List.length hpre
    simp [hxlen] at h
    omega
  rw [← hprelen, ← hpre]
  exact List.drop_left.symm

theorem sset_not_properPrefix {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T) {s s' : List α}
    (hs : s ∈ SuffixSet D w) (hs' : s' ∈ SuffixSet D w) : ¬ ProperPrefix s s' := by
  obtain ⟨hw, -, -, -, -, -, -, -, hD⟩ := hsetup
  obtain ⟨d₁, hd₁D, hsuf₁, hlen₁⟩ := hs
  obtain ⟨d₂, hd₂D, hsuf₂, hlen₂⟩ := hs'
  rintro ⟨hpref, hplt⟩
  obtain ⟨t₁, ht₁⟩ := hpref
  have he_suf_s : List.IsSuffix (s.drop (s.length - w)) s :=
    ⟨s.take _, List.take_append_drop _ _⟩
  have he_len : (s.drop (s.length - w)).length = w := by
    rw [List.length_drop]
    omega
  have he_suf_d₁ : List.IsSuffix (s.drop (s.length - w)) d₁ :=
    he_suf_s.trans hsuf₁
  obtain ⟨-, e₁, e₂, -, he₂E, -, -, he₂suf, he₂len, -, -⟩ := (hD d₁).mp hd₁D
  have heE : s.drop (s.length - w) ∈ EpSet E sharp dollar w := by
    have h1 := eq_drop_of_isSuffix he_suf_d₁ he_len
    have h2 := eq_drop_of_isSuffix he₂suf he₂len
    rw [h1, ← h2]
    exact he₂E
  obtain ⟨pre₂, hpre₂⟩ := hsuf₂
  obtain ⟨-, e₁', e₂', -, -, -, -, -, -, -, hocc₂⟩ := (hD d₂).mp hd₂D
  have hd₂len : s'.length ≤ d₂.length := by
    have hlen := congrArg List.length hpre₂
    simp at hlen
    omega
  have hs_eq : s.take (s.length - w) ++ s.drop (s.length - w) = s :=
    List.take_append_drop _ _
  have hd₂eq : d₂ = (pre₂ ++ s.take (s.length - w)) ++
      (s.drop (s.length - w) ++ t₁) := by
    have step : pre₂ ++ (s ++ t₁) =
        (pre₂ ++ s.take (s.length - w)) ++ (s.drop (s.length - w) ++ t₁) := by
      have h1 : pre₂ ++ (s ++ t₁) =
          pre₂ ++ ((s.take (s.length - w) ++ s.drop (s.length - w)) ++ t₁) := by
        rw [hs_eq]
      rw [h1]
      simp only [List.append_assoc]
    calc d₂ = pre₂ ++ s' := hpre₂.symm
      _ = pre₂ ++ (s ++ t₁) := by rw [ht₁]
      _ = (pre₂ ++ s.take (s.length - w)) ++ (s.drop (s.length - w) ++ t₁) := step
  have hdrop_eq : d₂.drop ((d₂.length - s'.length) + (s.length - w)) =
      s.drop (s.length - w) ++ t₁ := by
    have hpre₂len : pre₂.length + s'.length = d₂.length := by
      have h := congrArg List.length hpre₂
      simpa using h
    have htake_len : (s.take (s.length - w)).length = s.length - w := by
      rw [List.length_take]
      omega
    have hlenpre : (pre₂ ++ s.take (s.length - w)).length =
        (d₂.length - s'.length) + (s.length - w) := by
      simp [List.length_append, htake_len]
      omega
    rw [← hlenpre, hd₂eq]
    exact List.drop_left
  have hocc : List.IsPrefix (s.drop (s.length - w))
      (d₂.drop ((d₂.length - s'.length) + (s.length - w))) := by
    rw [hdrop_eq]
    exact ⟨t₁, rfl⟩
  rcases hocc₂ _ _ heE hocc with hk | hk
  · omega
  · omega

theorem comparable_aux {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T) {s s' : List α}
    (hs : s ∈ SuffixSet D w) (hs' : s' ∈ SuffixSet D w)
    (h : List.Lex (· < ·) s s') (x x' : List α) :
    List.Lex (· < ·) (s ++ x) (s' ++ x') :=
  lex_append_append h
    (fun hp => sset_not_properPrefix hsetup hs hs' hp)
    (fun hp => asymm h (lex_of_properPrefix hp)) x x'

theorem lex_append_replicate_iff {α : Type*} [LinearOrder α] {d : α}
    {Sigma : Set α} (hd : ∀ c ∈ Sigma, d < c) {T : List α}
    (hT : ∀ c ∈ T, c ∈ Sigma) {X Y : List α}
    (hX : List.IsSuffix X T) (hY : List.IsSuffix Y T) {w : ℕ} (hw : 0 < w) :
    (List.Lex (· < ·) (X ++ List.replicate w d) (Y ++ List.replicate w d) ↔
     List.Lex (· < ·) (X ++ [d]) (Y ++ [d])) := by
  have mem_of_suffix : ∀ {l : List α} {c : α}, List.IsSuffix l T → c ∈ l → c ∈ T := by
    intro l c hl hc
    obtain ⟨pre, hpre⟩ := hl
    rw [← hpre]
    exact List.mem_append_right _ hc
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil =>
      simp only [List.nil_append]
      exact iff_of_false (lex_irrefl _) (lex_irrefl _)
    | cons b Y' =>
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have hbT : b ∈ T :=
        mem_of_suffix hY (List.mem_cons_self)
      have hdlt : d < b := hd b (hT b hbT)
      simp only [List.nil_append, List.replicate_succ, List.cons_append]
      exact iff_of_true (List.Lex.rel hdlt) (List.Lex.rel hdlt)
  | cons a X' ih =>
    cases Y with
    | nil =>
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have haT : a ∈ T :=
        mem_of_suffix hX (List.mem_cons_self)
      have hdlt : d < a := hd a (hT a haT)
      simp only [List.nil_append, List.replicate_succ, List.cons_append]
      exact iff_of_false
        (fun h => absurd (lex_head_le h) (not_le.mpr hdlt))
        (fun h => absurd (lex_head_le h) (not_le.mpr hdlt))
    | cons b Y' =>
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact iff_of_true (List.Lex.rel hlt) (List.Lex.rel hlt)
      · subst heq
        have hX' : List.IsSuffix X' T := by
          obtain ⟨pre, hpre⟩ := hX
          exact ⟨pre ++ [a], by simp [List.append_assoc, hpre]⟩
        have hY' : List.IsSuffix Y' T := by
          obtain ⟨pre, hpre⟩ := hY
          exact ⟨pre ++ [a], by simp [List.append_assoc, hpre]⟩
        have hih := ih hX' hY'
        simp only [List.cons_append, List.lex_cons_iff]
        exact hih
      · exact iff_of_false
          (fun h => absurd (lex_head_le h) (not_le.mpr hgt))
          (fun h => absurd (lex_head_le h) (not_le.mpr hgt))

def claim_1 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ s ∈ SuffixSet D w, ∀ s' ∈ SuffixSet D w, ¬ ProperPrefix s s'

theorem prove_claim_1 : claim_1 := by
  intros α _ sharp dollar Sigma w E D T hsetup s hs s' hs'
  exact sset_not_properPrefix hsetup hs hs'

def claim_2 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ s ∈ SuffixSet D w, ∀ s' ∈ SuffixSet D w, List.Lex (· < ·) s s' →
    ∀ x x', List.Lex (· < ·) (s ++ x) (s' ++ x')

theorem prove_claim_2 : claim_2 := by
  intros α _ sharp dollar Sigma w E D T hsetup s hs s' hs' hlex x x'
  exact comparable_aux hsetup hs hs' hlex x x'

def claim_3 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ x, List.IsSuffix x (sharp :: (T ++ List.replicate w dollar)) → w < x.length →
    ∃! s, s ∈ SuffixSet D w ∧ List.IsPrefix s x

def claim_4 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ (f : List α → List α),
      (∀ x, List.IsSuffix x (sharp :: (T ++ List.replicate w dollar)) →
        w < x.length → f x ∈ SuffixSet D w ∧ List.IsPrefix (f x) x) →
      ∀ x x', List.IsSuffix x (sharp :: (T ++ List.replicate w dollar)) →
        w < x.length →
        List.IsSuffix x' (sharp :: (T ++ List.replicate w dollar)) →
        w < x'.length → List.Lex (· < ·) (f x) (f x') →
        List.Lex (· < ·) x x'

theorem prove_claim_4 : claim_4 := by
  intros α _ sharp dollar Sigma w E D T hsetup f hf x x' hx hxlen hx' hx'len hlex
  obtain ⟨hfxS, hfxpre⟩ := hf x hx hxlen
  obtain ⟨hfx'S, hfx'pre⟩ := hf x' hx' hx'len
  obtain ⟨tx, htx⟩ := hfxpre
  obtain ⟨tx', htx'⟩ := hfx'pre
  rw [← htx, ← htx']
  exact comparable_aux hsetup hfxS hfx'S hlex tx tx'

def claim_5 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ i j, i ≤ T.length → j ≤ T.length →
    (List.Lex (· < ·) (EntA sharp dollar w T i) (EntA sharp dollar w T j) ↔
     List.Lex (· < ·) (EntB dollar T i) (EntB dollar T j))

theorem prove_claim_5 : claim_5 := by
  intros α _ sharp dollar Sigma w E D T hsetup i j hi hj
  obtain ⟨hw, -, -, -, hlt, -, hTmem, -, -⟩ := hsetup
  by_cases hii : i = T.length
  · by_cases hjj : j = T.length
    · have hA : EntA sharp dollar w T i = EntA sharp dollar w T j := by
        simp [EntA, hii, hjj]
      have hB : EntB dollar T i = EntB dollar T j := by
        simp [EntB, hii, hjj]
      rw [hA, hB]
      exact iff_of_false (lex_irrefl _) (lex_irrefl _)
    · have hjn : j < T.length := lt_of_le_of_ne hj hjj
      obtain ⟨b, brest, hbdrop⟩ : ∃ b r, T.drop j = b :: r := by
        have hlen : 0 < (T.drop j).length := by
          rw [List.length_drop]
          omega
        cases hd : T.drop j with
        | nil => rw [hd] at hlen; simp at hlen
        | cons b r => exact ⟨b, r, rfl⟩
      have hbT : b ∈ T := by
        have hb1 : b ∈ T.drop j := by
          rw [hbdrop]
          exact List.mem_cons_self
        exact List.mem_of_mem_drop hb1
      have hbSigma : b ∈ Sigma := hTmem b hbT
      have hAi : EntA sharp dollar w T i =
          sharp :: (T ++ List.replicate w dollar) := by
        simp [EntA, hii]
      have hAj : EntA sharp dollar w T j =
          b :: (brest ++ List.replicate w dollar) := by
        simp [EntA, hjj, hbdrop]
      have hBi : EntB dollar T i = [dollar] := by
        rw [EntB, hii, List.drop_append_of_le_length le_rfl]
        simp
      have hBj : EntB dollar T j = b :: (brest ++ [dollar]) := by
        simp [EntB, List.drop_append_of_le_length hj, hbdrop]
      rw [hAi, hAj, hBi, hBj]
      exact iff_of_true (List.Lex.rel (hlt b hbSigma).1)
        (List.Lex.rel (hlt b hbSigma).2)
  · have hin : i < T.length := lt_of_le_of_ne hi hii
    by_cases hjj : j = T.length
    · obtain ⟨b, brest, hbdrop⟩ : ∃ b r, T.drop i = b :: r := by
        have hlen : 0 < (T.drop i).length := by
          rw [List.length_drop]
          omega
        cases hd : T.drop i with
        | nil => rw [hd] at hlen; simp at hlen
        | cons b r => exact ⟨b, r, rfl⟩
      have hbT : b ∈ T := by
        have hb1 : b ∈ T.drop i := by
          rw [hbdrop]
          exact List.mem_cons_self
        exact List.mem_of_mem_drop hb1
      have hbSigma : b ∈ Sigma := hTmem b hbT
      have hAi : EntA sharp dollar w T i =
          b :: (brest ++ List.replicate w dollar) := by
        simp [EntA, hii, hbdrop]
      have hAj : EntA sharp dollar w T j =
          sharp :: (T ++ List.replicate w dollar) := by
        simp [EntA, hjj]
      have hBi : EntB dollar T i = b :: (brest ++ [dollar]) := by
        simp [EntB, List.drop_append_of_le_length hi, hbdrop]
      have hBj : EntB dollar T j = [dollar] := by
        rw [EntB, hjj, List.drop_append_of_le_length le_rfl]
        simp
      rw [hAi, hAj, hBi, hBj]
      exact iff_of_false
        (fun h => absurd (lex_head_le h) (not_le.mpr (hlt b hbSigma).1))
        (fun h => absurd (lex_head_le h) (not_le.mpr (hlt b hbSigma).2))
    · have hjn : j < T.length := lt_of_le_of_ne hj hjj
      have hAi : EntA sharp dollar w T i =
          T.drop i ++ List.replicate w dollar := by
        simp [EntA, hii]
      have hAj : EntA sharp dollar w T j =
          T.drop j ++ List.replicate w dollar := by
        simp [EntA, hjj]
      have hBi : EntB dollar T i = T.drop i ++ [dollar] := by
        simp [EntB, List.drop_append_of_le_length hi]
      have hBj : EntB dollar T j = T.drop j ++ [dollar] := by
        simp [EntB, List.drop_append_of_le_length hj]
      have hX : List.IsSuffix (T.drop i) T :=
        ⟨T.take i, List.take_append_drop i T⟩
      have hY : List.IsSuffix (T.drop j) T :=
        ⟨T.take j, List.take_append_drop j T⟩
      have hiff := lex_append_replicate_iff (T := T) (d := dollar)
        (Sigma := Sigma) (fun c hc => (hlt c hc).2) hTmem hX hY hw
      rw [hAi, hAj, hBi, hBj]
      exact hiff

def claim_6 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ (f g : List α → List α) (β : ℕ → ℕ) (bwt : List α),
      (∀ x, List.IsSuffix x (sharp :: (T ++ List.replicate w dollar)) →
        w < x.length → f x ∈ SuffixSet D w ∧ List.IsPrefix (f x) x) →
      (∀ y, List.IsSuffix y (T ++ [dollar]) → y ≠ [dollar] →
        List.IsSuffix (g y) (sharp :: (T ++ List.replicate w dollar)) ∧
        List.IsPrefix y (g y) ∧ w < (g y).length ∧
        ∀ x, List.IsSuffix x (sharp :: (T ++ List.replicate w dollar)) →
          List.IsPrefix y x → x = g y) →
      g [dollar] = sharp :: (T ++ List.replicate w dollar) →
      ∀ (s : List α) (r : ℕ) (a : α) (k t : ℕ),
        (∀ i, i < T.length →
          (β i = r ↔ f (g ((T ++ [dollar]).drop (i + 1))) = s) ∧
          (β i < r ↔ List.Lex (· < ·) (f (g ((T ++ [dollar]).drop (i + 1)))) s)) →
        ((β T.length = r ↔ f (g (T ++ [dollar])) = s) ∧
          (β T.length < r ↔ List.Lex (· < ·) (f (g (T ++ [dollar]))) s)) →
        (∀ i, i ≤ T.length → β i = r → (T ++ [dollar]).getD i dollar = a) →
        k = ((List.range (T.length + 1)).countP
          (fun i => (T ++ [dollar]).getD i dollar = a ∧ β i = r)) →
        t = ((List.range (T.length + 1)).countP (fun i => β i < r)) →
        IsBWT (T ++ [dollar]) dollar bwt →
        ∀ p, t ≤ p → p < t + k → bwt[p]? = some a

def claim_7 : Prop :=
  ∀ {α : Type*} [LinearOrder α] (sharp dollar : α) (Sigma : Set α) (w : ℕ)
    (E D : Set (List α)) (T : List α), PfpSetup sharp dollar Sigma w E D T →
    ∀ (phr : List (List α)) (rk : List α → ℕ),
      (∀ d ∈ phr, d ∈ D) →
      (∀ (a : List (List α)) (b c : List α) (e : List (List α)),
        phr = a ++ b :: c :: e →
        List.IsPrefix (b.drop (b.length - w)) c) →
      joinPhrases w phr = sharp :: (T ++ List.replicate w dollar) →
      (∀ d d', d ∈ D → d' ∈ D →
        (rk d < rk d' ↔ List.Lex (· < ·) d d')) →
      ∀ (s : List α) (pre pre' : List (List α)) (d d' : List α)
        (post post' : List (List α)),
        phr = pre ++ d :: post → phr = pre' ++ d' :: post' →
        s ∈ SuffixSet D w → List.IsSuffix s d → List.IsSuffix s d' →
        List.IsSuffix (s ++ post.flatMap (fun x => x.drop w))
          (sharp :: (T ++ List.replicate w dollar)) →
        List.IsSuffix (s ++ post'.flatMap (fun x => x.drop w))
          (sharp :: (T ++ List.replicate w dollar)) →
        List.Lex (· < ·) (s ++ post.flatMap (fun x => x.drop w))
          (s ++ post'.flatMap (fun x => x.drop w)) →
        List.Lex (· < ·) (post.map rk) (post'.map rk)

def claim_8 : Prop :=
  ∀ (T Pat : List ℕ) (i a nxt : ℕ),
    (∀ c ∈ T, c ≠ 0) → (∀ c ∈ Pat, c ≠ 0) → 1 ≤ i →
    (Pat.drop (i - 1)).head? = some a →
    (Pat.drop (i + 1)).head? = some nxt →
    (∃ k, k < (T ++ [0]).length ∧
      ((T ++ [0]).drop k).take (Pat.drop i).length = Pat.drop i) →
    (∃ k, k < (T ++ [0]).length ∧
      ((T ++ [0]).drop k).take (a :: Pat.drop i).length = a :: Pat.drop i) →
    loCountN (T ++ [0]) (a :: Pat.drop i) =
      rankBeforeN (T ++ [0]) (Pat.drop i) a 0 + cCountN (T ++ [0]) nxt ∧
    hiCountN (T ++ [0]) (a :: Pat.drop i) =
      rankThroughN (T ++ [0]) (Pat.drop i) a 0 + cCountN (T ++ [0]) nxt

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hspec := h [1, 1, 2] [1, 1, 2] 1 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨1, by decide, by decide⟩ ⟨0, by decide, by decide⟩
  obtain ⟨hlo, -⟩ := hspec
  revert hlo
  decide

def claim_9 : Prop :=
  ∀ x ∈ [31, 46, 24, 27, 18, 19, 27, 21, 25, 20, 9, 5, 30, 29, 37, 26, 13, 10,
    21, 21, 26, 34, 31, 33], 5 ≤ x ∧ x ≤ 31

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have h46 := h 46 (by decide)
  obtain ⟨-, h2⟩ := h46
  omega

end Audit.A3355
