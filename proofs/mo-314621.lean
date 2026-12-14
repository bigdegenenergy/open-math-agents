import OMAStatements.S_mo_314621

open OMA.S_mo_314621

namespace OMA.P_mo_314621

-- ============================================================
-- Section 1: Basic Nat, Cantor pairing, and List encoding
-- ============================================================

theorem nat_exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := hlt
      exact ih m hmn hm
    · exact ⟨n, hn, fun m hmn hm => hlt ⟨m, hmn, hm⟩⟩

def tri (s : Nat) : Nat := (s * (s + 1)) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem two_mul_tri (s : Nat) : 2 * tri s = s * (s + 1) := by
  unfold tri
  induction s with
  | zero => rfl
  | succ s ih =>
    have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
      have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
      rw [Nat.mul_comm (s + 1) s] at h1
      omega
    have hdiv : ((s + 1) * (s + 1 + 1)) / 2 = (s * (s + 1)) / 2 + (s + 1) := by
      rw [show s + 1 + 1 = s + 2 from rfl, hmul, Nat.add_mul_div_left _ _ (by omega)]
    rw [hdiv, show s + 1 + 1 = s + 2 from rfl, hmul]
    omega

theorem tri_succ (s : Nat) : tri (s + 1) = tri s + s + 1 := by
  have h1 := two_mul_tri s
  have h2 := two_mul_tri (s + 1)
  have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    have h := Nat.mul_add (s + 1) s 2
    rw [Nat.mul_comm (s + 1) s] at h
    omega
  have h2' : 2 * tri (s + 1) = (s + 1) * (s + 2) := h2
  omega

theorem tri_le_mono {s₁ s₂ : Nat} (h : s₁ ≤ s₂) : tri s₁ ≤ tri s₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [tri_succ]
    omega

theorem tri_add_lt_of_lt {s₁ s₂ : Nat} (h : s₁ < s₂) : tri s₁ + s₁ < tri s₂ := by
  have hle : s₁ + 1 ≤ s₂ := h
  have hm := tri_le_mono hle
  rw [tri_succ] at hm
  omega

theorem le_tri (s : Nat) : s ≤ tri s := by
  induction s with
  | zero => simp [tri]
  | succ s ih =>
    rw [tri_succ]
    omega

theorem cantorPair_eq_tri (a b : Nat) : cantorPair a b = tri (a + b) + b := rfl

theorem cantorPair_char (a b p : Nat) :
    p = cantorPair a b ↔ 2 * p = (a + b) * (a + b + 1) + 2 * b := by
  rw [cantorPair_eq_tri]
  have ht := two_mul_tri (a + b)
  omega

theorem cantorPair_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [cantorPair_eq_tri, cantorPair_eq_tri] at h
  by_cases hlt1 : a₁ + b₁ < a₂ + b₂
  · have hlt := tri_add_lt_of_lt hlt1
    omega
  · by_cases hlt2 : a₂ + b₂ < a₁ + b₁
    · have hlt := tri_add_lt_of_lt hlt2
      omega
    · have hs : a₁ + b₁ = a₂ + b₂ := by omega
      rw [hs] at h
      omega

theorem cantorPair_surj (n : Nat) : ∃ a b : Nat, cantorPair a b = n := by
  induction n with
  | zero => exact ⟨0, 0, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, hab⟩ := ih
    rw [cantorPair_eq_tri] at hab
    cases a with
    | zero =>
      refine ⟨b + 1, 0, ?_⟩
      rw [cantorPair_eq_tri, Nat.add_zero, tri_succ]
      rw [Nat.zero_add] at hab
      omega
    | succ a' =>
      refine ⟨a', b + 1, ?_⟩
      rw [cantorPair_eq_tri]
      have hs : a' + (b + 1) = a' + 1 + b := by omega
      rw [hs]
      omega

theorem left_le_cantorPair (a b : Nat) : a ≤ cantorPair a b := by
  rw [cantorPair_eq_tri]
  have h1 := le_tri (a + b)
  omega

theorem list_reverse_rec {α : Type _} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (l : List α) (x : α), P l → P (l ++ [x])) (l : List α) : P l := by
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x xs ih =>
      rw [List.reverse_cons]
      exact hsnoc xs.reverse x ih
  rw [← List.reverse_reverse l]
  exact hrev l.reverse

theorem encodeList_nil : encodeList [] = 0 := rfl

theorem encodeList_snoc (s : List Nat) (x : Nat) :
    encodeList (s ++ [x]) = cantorPair (encodeList s) x + 1 := by
  unfold encodeList
  rw [List.foldl_append]
  rfl

theorem encodeList_ne_zero_snoc (s : List Nat) (x : Nat) :
    encodeList (s ++ [x]) ≠ 0 := by
  rw [encodeList_snoc]
  omega

theorem encodeList_inj {s₁ s₂ : List Nat} (h : encodeList s₁ = encodeList s₂) : s₁ = s₂ := by
  induction s₁ using list_reverse_rec generalizing s₂ with
  | hnil =>
    cases s₂ using list_reverse_rec with
    | hnil => rfl
    | hsnoc s₂ x₂ _ =>
      rw [encodeList_nil, encodeList_snoc] at h
      omega
  | hsnoc s₁ x₁ ih =>
    cases s₂ using list_reverse_rec with
    | hnil =>
      rw [encodeList_snoc, encodeList_nil] at h
      omega
    | hsnoc s₂ x₂ _ =>
      rw [encodeList_snoc, encodeList_snoc] at h
      have hcp : cantorPair (encodeList s₁) x₁ = cantorPair (encodeList s₂) x₂ := by omega
      obtain ⟨hs, hx⟩ := cantorPair_inj hcp
      rw [ih hs, hx]

theorem encodeList_surj (n : Nat) : ∃ s : List Nat, encodeList s = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[], encodeList_nil⟩
    | succ m =>
      obtain ⟨a, b, hab⟩ := cantorPair_surj m
      have ha : a < m + 1 := by
        have hle := left_le_cantorPair a b
        omega
      obtain ⟨s, hs⟩ := ih a ha
      refine ⟨s ++ [b], ?_⟩
      rw [encodeList_snoc, hs, hab]

-- ============================================================
-- Section 2: InfSet helpers, enumInf, appendInf, and Part 2
-- ============================================================

theorem inf_strictMono_le (A : InfSet) {i j : Nat} (h : i ≤ j) : A.val i ≤ A.val j := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => rw [heq]; exact Nat.le_refl _
  | inr hlt => exact Nat.le_of_lt (A.strictMono i j hlt)

theorem inf_strictMono_iff (A : InfSet) {i j : Nat} : A.val i < A.val j ↔ i < j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hge
    have hle : j ≤ i := Nat.le_of_not_lt hge
    have hval := inf_strictMono_le A hle
    omega
  · exact A.strictMono i j

theorem inf_strictMono_inj (A : InfSet) {i j : Nat} (h : A.val i = A.val j) : i = j := by
  apply Classical.byContradiction
  intro hne
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have := A.strictMono i j hlt
    omega
  | inr hgt =>
    have := A.strictMono j i hgt
    omega

theorem inf_le_val (A : InfSet) (i : Nat) : i ≤ A.val i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt := A.strictMono i (i + 1) (Nat.lt_succ_self i)
    omega

theorem prefixInf_length (C : InfSet) (k : Nat) : (prefixInf C k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [prefixInf, ih]

theorem prefixInf_getElem (C : InfSet) (k i : Nat) (hi : i < k) :
    (prefixInf C k)[i]'(by rw [prefixInf_length]; exact hi) = C.val i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [prefixInf]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by rw [prefixInf_length]; exact hik)]
      exact ih hik
    · have hieq : i = k := by omega
      subst hieq
      rw [List.getElem_append_right (by rw [prefixInf_length]; exact Nat.le_refl _)]
      simp [prefixInf_length]

theorem prefixInf_mem_iff (C : InfSet) (k x : Nat) :
    x ∈ prefixInf C k ↔ ∃ i, i < k ∧ C.val i = x := by
  induction k with
  | zero =>
    simp [prefixInf]
  | succ k ih =>
    simp only [prefixInf, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hik, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hik, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hik, rfl⟩
      by_cases hik' : i < k
      · exact Or.inl ⟨i, hik', rfl⟩
      · have hieq : i = k := by omega
        subst hieq
        exact Or.inr rfl

theorem prefixInf_strictInc (C : InfSet) (k : Nat) : StrictIncList (prefixInf C k) := by
  intro i j hi hj hij
  have hi' : i < k := by rw [prefixInf_length] at hi; exact hi
  have hj' : j < k := by rw [prefixInf_length] at hj; exact hj
  rw [prefixInf_getElem C k i hi', prefixInf_getElem C k j hj']
  exact C.strictMono i j hij

theorem prefixInf_above (C : InfSet) (k : Nat) : AboveList (prefixInf C k) (C.val k) := by
  intro x hx
  rw [prefixInf_mem_iff] at hx
  obtain ⟨i, hik, rfl⟩ := hx
  exact C.strictMono i k hik

theorem prefixInf_take (C : InfSet) {j k : Nat} (h : j ≤ k) :
    (prefixInf C k).take j = prefixInf C j := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · simp only [prefixInf]
      rw [List.take_append_of_le_length (by rw [prefixInf_length]; exact hjk)]
      exact ih hjk
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      rw [List.take_of_length_le (by rw [prefixInf_length]; exact Nat.le_refl _)]

theorem prefixInf_isPrefix {C : InfSet} {j k : Nat} (h : j ≤ k) :
    IsPrefixList (prefixInf C j) (prefixInf C k) := by
  refine ⟨(prefixInf C k).drop j, ?_⟩
  rw [← prefixInf_take C h, List.take_append_drop]

theorem isPrefixList_prefixInf {C : InfSet} {p : List Nat} {k : Nat}
    (hp : IsPrefixList p (prefixInf C k)) :
    p = prefixInf C p.length ∧ p.length ≤ k := by
  obtain ⟨r, hr⟩ := hp
  have hlen : p.length ≤ k := by
    have := congrArg List.length hr
    rw [List.length_append, prefixInf_length] at this
    omega
  refine ⟨?_, hlen⟩
  have htake := congrArg (List.take p.length) hr
  rw [List.take_left, prefixInf_take C hlen] at htake
  exact htake

theorem prefixInf_take_of_eq {C : InfSet} {s : List Nat} {k : Nat}
    (hs : prefixInf C k = s) {j : Nat} (hj : j ≤ k) :
    prefixInf C j = s.take j := by
  rw [← hs, prefixInf_take C hj]

def tailInf (C : InfSet) : InfSet where
  val i := C.val (i + 1)
  strictMono _ _ h := C.strictMono _ _ (by omega)

theorem inRange_tailInf (C : InfSet) (n : Nat) :
    InRange (tailInf C) n ↔ InRange C n ∧ C.val 0 < n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i + 1, rfl⟩, C.strictMono 0 (i + 1) (by omega)⟩
  · rintro ⟨⟨i, rfl⟩, hgt⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨i, rfl⟩

def dropInf (C : InfSet) (k : Nat) : InfSet where
  val i := C.val (i + k)
  strictMono _ _ h := C.strictMono _ _ (by omega)

theorem subInf_dropInf (C : InfSet) (k : Nat) : SubInf (dropInf C k) C := by
  rintro n ⟨i, rfl⟩
  exact ⟨i + k, rfl⟩

def appendInf (s : List Nat) (C : InfSet) (hs : StrictIncList s)
    (hAb : ∀ i, AboveList s (C.val i)) : InfSet where
  val i := if h : i < s.length then s[i] else C.val (i - s.length)
  strictMono i j hij := by
    by_cases hi : i < s.length
    · by_cases hj : j < s.length
      · simp only [dif_pos hi, dif_pos hj]
        exact hs i j hi hj hij
      · simp only [dif_pos hi, dif_neg hj]
        exact hAb (j - s.length) s[i] (List.getElem_mem hi)
    · have hj : ¬ (j < s.length) := by omega
      simp only [dif_neg hi, dif_neg hj]
      exact C.strictMono (i - s.length) (j - s.length) (by omega)

theorem prefixInf_appendInf_of_le (s : List Nat) (C : InfSet) (hs : StrictIncList s)
    (hAb : ∀ i, AboveList s (C.val i)) {k : Nat} (hk : k ≤ s.length) :
    prefixInf (appendInf s C hs hAb) k = s.take k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < s.length := by omega
    simp only [prefixInf]
    have hval : (appendInf s C hs hAb).val k = s[k] := by simp [appendInf, hk']
    rw [ih (Nat.le_of_lt hk'), hval, List.take_succ_eq_append_getElem hk']

theorem prefixInf_appendInf_self (s : List Nat) (C : InfSet) (hs : StrictIncList s)
    (hAb : ∀ i, AboveList s (C.val i)) :
    prefixInf (appendInf s C hs hAb) s.length = s := by
  rw [prefixInf_appendInf_of_le s C hs hAb (Nat.le_refl _), List.take_length]

theorem subInf_appendInf {s : List Nat} {C B : InfSet} (hs : StrictIncList s)
    (hAb : ∀ i, AboveList s (C.val i)) (hsB : ListInRange s B) (hCB : SubInf C B) :
    SubInf (appendInf s C hs hAb) B := by
  rintro n ⟨i, rfl⟩
  simp only [appendInf]
  by_cases hi : i < s.length
  · rw [dif_pos hi]
    exact hsB s[i] (List.getElem_mem hi)
  · rw [dif_neg hi]
    exact hCB (C.val (i - s.length)) ⟨i - s.length, rfl⟩

theorem evalClopen_congr {code : List Nat → Option Bool} {C₁ C₂ : InfSet} {c : Bool}
    (h : ∀ i, C₁.val i = C₂.val i) : EvalClopen code C₁ c ↔ EvalClopen code C₂ c := by
  have hpref : ∀ k, prefixInf C₁ k = prefixInf C₂ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [prefixInf, ih, h k]
  simp only [EvalClopen, hpref]

theorem evalClopen_uniq {code : List Nat → Option Bool} {C : InfSet} {c₁ c₂ : Bool}
    (h₁ : EvalClopen code C c₁) (h₂ : EvalClopen code C c₂) : c₁ = c₂ := by
  obtain ⟨k₁, hk₁, hp₁⟩ := h₁
  obtain ⟨k₂, hk₂, hp₂⟩ := h₂
  by_cases h12 : k₁ < k₂
  · have := hp₂ k₁ h12
    rw [hk₁] at this
    contradiction
  · by_cases h21 : k₂ < k₁
    · have := hp₁ k₂ h21
      rw [hk₂] at this
      contradiction
    · have heq : k₁ = k₂ := by omega
      subst heq
      rw [hk₁] at hk₂
      cases hk₂
      rfl

noncomputable def nextSat (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) (m : Nat) : Nat :=
  Classical.choose (nat_exists_min (hUnb m))

theorem nextSat_spec (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) (m : Nat) :
    m ≤ nextSat P hUnb m ∧ P (nextSat P hUnb m) :=
  (Classical.choose_spec (nat_exists_min (hUnb m))).1

theorem nextSat_min (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) (m k : Nat)
    (hmk : m ≤ k) (hk : P k) : nextSat P hUnb m ≤ k := by
  apply Classical.byContradiction
  intro hlt
  exact (Classical.choose_spec (nat_exists_min (hUnb m))).2 k (Nat.lt_of_not_le hlt) ⟨hmk, hk⟩

noncomputable def enumVal (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) : Nat → Nat
  | 0 => nextSat P hUnb 0
  | k + 1 => nextSat P hUnb (enumVal P hUnb k + 1)

theorem enumVal_strictMono (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) :
    ∀ i j, i < j → enumVal P hUnb i < enumVal P hUnb j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : enumVal P hUnb j < enumVal P hUnb (j + 1) := by
      have hs := (nextSat_spec P hUnb (enumVal P hUnb j + 1)).1
      exact Nat.lt_of_succ_le hs
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with
    | inl heq => rw [heq]; exact hstep
    | inr hlt => exact Nat.lt_trans (ih hlt) hstep

noncomputable def enumInf (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) : InfSet where
  val := enumVal P hUnb
  strictMono := enumVal_strictMono P hUnb

theorem enumInf_sat (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) (k : Nat) :
    P ((enumInf P hUnb).val k) := by
  cases k with
  | zero => exact (nextSat_spec P hUnb 0).2
  | succ k => exact (nextSat_spec P hUnb (enumVal P hUnb k + 1)).2

theorem enumInf_inRange (P : Nat → Prop) (hUnb : ∀ M, ∃ n, M ≤ n ∧ P n) (n : Nat) :
    InRange (enumInf P hUnb) n ↔ P n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact enumInf_sat P hUnb k
  · intro hn
    have hex : ∃ k, n ≤ (enumInf P hUnb).val k := ⟨n, inf_le_val (enumInf P hUnb) n⟩
    obtain ⟨k, hk, hmin⟩ := nat_exists_min hex
    cases k with
    | zero =>
      have hle : (enumInf P hUnb).val 0 ≤ n := nextSat_min P hUnb 0 n (Nat.zero_le n) hn
      exact ⟨0, by omega⟩
    | succ k =>
      have hprev : (enumInf P hUnb).val k < n := by
        apply Classical.byContradiction
        intro hge
        exact hmin k (Nat.lt_succ_self k) (Nat.le_of_not_lt hge)
      have hle : (enumInf P hUnb).val (k + 1) ≤ n :=
        nextSat_min P hUnb ((enumInf P hUnb).val k + 1) n hprev hn
      exact ⟨k + 1, by omega⟩

theorem evalClopen_of_clopenAt_aux (code : List Nat → Option Bool) {s : List Nat}
    (h : ClopenAt code s) :
    ∀ (k : Nat) (C : InfSet), prefixInf C k = s →
      (∀ j, j < k → code (prefixInf C j) = none) →
      ∃ c : Bool, EvalClopen code C c := by
  induction h with
  | leaf s c hs =>
    intro k C hpk hprev
    exact ⟨c, k, hpk ▸ hs, hprev⟩
  | branch s hs hchild ih =>
    intro k C hpk hprev
    have hAb : AboveList s (C.val k) := by
      rw [← hpk]
      exact prefixInf_above C k
    refine ih (C.val k) hAb (k + 1) C ?_ ?_
    · simp [prefixInf, hpk]
    · intro j hj
      by_cases hjk : j < k
      · exact hprev j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        rw [hpk, hs]

theorem evalClopen_of_clopenAt (code : List Nat → Option Bool) (h : ClopenAt code [])
    (C : InfSet) : ∃ c : Bool, EvalClopen code C c :=
  evalClopen_of_clopenAt_aux code h 0 C rfl (fun _ hj => by omega)

theorem part2_theorem (code : List Nat → Option Bool) (hCl : ClopenAt code [])
    (B : InfSet) (c : Bool) :
    IsHomogeneous code B c ↔
      ∀ s : List Nat, StrictIncList s → ListInRange s B →
        (∀ p : List Nat, p.length < s.length → IsPrefixList p s → code p = none) →
        ∀ c' : Bool, code s = some c' → c' = c := by
  constructor
  · intro hHom s hs hsB hpref c' hcs
    let bound := s.foldl max 0 + 1
    have hAb : ∀ i, AboveList s ((dropInf B bound).val i) := by
      intro i x hx
      have hxm : x ≤ s.foldl max 0 := by
        have hgen : ∀ (l : List Nat) (acc : Nat), x ∈ l → x ≤ l.foldl max acc := by
          intro l acc hxl
          induction l generalizing acc with
          | nil => cases hxl
          | cons y ys ihy =>
            simp only [List.foldl_cons]
            cases List.mem_cons.mp hxl with
            | inl hxy =>
              subst hxy
              have hle : ∀ (m : List Nat) (a : Nat), a ≤ m.foldl max a := by
                intro m
                induction m with
                | nil => intro a; exact Nat.le_refl a
                | cons z zs ihz =>
                  intro a
                  simp only [List.foldl_cons]
                  exact Nat.le_trans (Nat.le_max_left a z) (ihz (max a z))
              exact Nat.le_trans (Nat.le_max_right acc x) (hle ys (max acc x))
            | inr hxs => exact ihy (max acc y) hxs
        exact hgen s 0 hx
      have hB := inf_le_val B (i + bound)
      simp only [dropInf]
      omega
    let C := appendInf s (dropInf B bound) hs hAb
    have hCB : SubInf C B := subInf_appendInf hs hAb hsB (subInf_dropInf B bound)
    obtain ⟨k, hk, hprev⟩ := hHom C hCB
    have hself : prefixInf C s.length = s := prefixInf_appendInf_self s (dropInf B bound) hs hAb
    by_cases hlt : k < s.length
    · have hp : IsPrefixList (prefixInf C k) s := by
        rw [← hself]
        exact prefixInf_isPrefix (Nat.le_of_lt hlt)
      have hlen : (prefixInf C k).length < s.length := by rw [prefixInf_length]; exact hlt
      have hnone := hpref (prefixInf C k) hlen hp
      rw [hk] at hnone
      contradiction
    · by_cases hgt : s.length < k
      · have hnone := hprev s.length hgt
        rw [hself, hcs] at hnone
        contradiction
      · have heq : k = s.length := by omega
        subst heq
        rw [hself, hcs] at hk
        cases hk
        rfl
  · intro hRHS C hCB
    obtain ⟨c', k, hk, hprev⟩ := evalClopen_of_clopenAt code hCl C
    have hs : StrictIncList (prefixInf C k) := prefixInf_strictInc C k
    have hsB : ListInRange (prefixInf C k) B := by
      intro x hx
      rw [prefixInf_mem_iff] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact hCB (C.val i) ⟨i, rfl⟩
    have hpref : ∀ p : List Nat, p.length < (prefixInf C k).length →
        IsPrefixList p (prefixInf C k) → code p = none := by
      intro p hlen hp
      obtain ⟨hp_eq, _⟩ := isPrefixList_prefixInf hp
      rw [prefixInf_length] at hlen
      rw [hp_eq]
      exact hprev p.length hlen
    have hc : c' = c := hRHS (prefixInf C k) hs hsB hpref c' hk
    subst hc
    exact ⟨k, hk, hprev⟩

-- ============================================================
-- Section 3: Galvin-Prikry / Nash-Williams Solver Tree
-- ============================================================

def ChildRel (code : List Nat → Option Bool) (s' s : List Nat) : Prop :=
  code s = none ∧ ∃ n : Nat, AboveList s n ∧ s' = s ++ [n]

theorem clopenAt_acc (code : List Nat → Option Bool) {s : List Nat} (h : ClopenAt code s) :
    Acc (ChildRel code) s := by
  induction h with
  | leaf s c hs =>
    refine Acc.intro s (fun s' hrel => ?_)
    obtain ⟨hnone, _⟩ := hrel
    rw [hs] at hnone
    contradiction
  | branch s _ hchild ih =>
    refine Acc.intro s (fun s' hrel => ?_)
    obtain ⟨_, n, han, rfl⟩ := hrel
    exact ih n han

structure NodeInfo where
  act : Bool
  sList : List Nat
  aVal : Nat
  iSet : Nat → Prop
  oSet : Nat → Prop
  cBool : Bool

def inactiveNode : NodeInfo :=
  ⟨false, [], 0, fun _ => False, fun _ => False, false⟩

theorem strictIncList_snoc {s : List Nat} (hs : StrictIncList s) {a : Nat} (ha : AboveList s a) :
    StrictIncList (s ++ [a]) := by
  intro i j hi hj hij
  rw [List.length_append, List.length_singleton] at hi hj
  by_cases hjlt : j < s.length
  · have hilt : i < s.length := by omega
    rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
    exact hs i j hilt hjlt hij
  · have hjeq : j = s.length := by omega
    have hilt : i < s.length := by omega
    subst hjeq
    rw [List.getElem_append_left hilt, List.getElem_append_right (Nat.le_refl _)]
    simp only [List.getElem_cons_zero, Nat.sub_self]
    exact ha s[i] (List.getElem_mem hilt)

theorem aboveList_snoc_iff {s : List Nat} {a n : Nat} :
    AboveList (s ++ [a]) n ↔ AboveList s n ∧ a < n := by
  simp only [AboveList, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), h a (Or.inr rfl)⟩
  · rintro ⟨hs, ha⟩ x (hx | rfl)
    · exact hs x hx
    · exact ha

theorem take_snoc_of_lt {s : List Nat} {a j : Nat} (hj : j ≤ s.length) :
    (s ++ [a]).take j = s.take j :=
  List.take_append_of_le_length hj

structure SolveRes (code : List Nat → Option Bool) (s : List Nat) (R : InfSet) (aPar : Nat) where
  outSet : InfSet
  outColor : Bool
  sub : SubInf outSet R
  hom : ∀ (C : InfSet) (hStrict : StrictIncList s) (hAb : ∀ i, AboveList s (C.val i)),
    SubInf C outSet → (∀ j, j < s.length → code (s.take j) = none) →
    EvalClopen code (appendInf s C hStrict hAb) outColor
  query : List Nat → NodeInfo
  q_nil : query [] = ⟨true, s, aPar, InRange R, InRange outSet, outColor⟩
  q_inact : ∀ u, (query u).act = false →
    query u = inactiveNode ∧ ∀ k, (query (u ++ [k])).act = false
  q_act_clopen : ∀ u, (query u).act = true →
    ClopenAt code (query u).sList ∧
    StrictIncList (query u).sList ∧
    (∀ j, j < (query u).sList.length → code ((query u).sList.take j) = none) ∧
    (∃ Ru : InfSet, (∀ n, InRange Ru n ↔ (query u).iSet n) ∧
      (∀ i, AboveList (query u).sList (Ru.val i)))
  q_leaf : ∀ u, (query u).act = true → (∃ c, code (query u).sList = some c) →
    (∀ k, (query (u ++ [k])).act = false) ∧
    (∀ n, (query u).oSet n ↔ (query u).iSet n) ∧
    ((query u).cBool = true ↔ code (query u).sList = some true)
  q_branch : ∀ u, (query u).act = true → code (query u).sList = none →
    (∀ k, (query (u ++ [k])).act = true) ∧
    (∃ a₀, (query (u ++ [0])).aVal = a₀ ∧ (query u).iSet a₀ ∧
      (∀ m, m < a₀ → ¬ (query u).iSet m) ∧
      (∀ n, (query (u ++ [0])).iSet n ↔ (query u).iSet n ∧ a₀ < n)) ∧
    (∀ k, ∃ a₁, (query (u ++ [k + 1])).aVal = a₁ ∧ (query (u ++ [k])).oSet a₁ ∧
      (∀ m, m < a₁ → ¬ (query (u ++ [k])).oSet m) ∧
      (∀ n, (query (u ++ [k + 1])).iSet n ↔ (query (u ++ [k])).oSet n ∧ a₁ < n)) ∧
    (∀ k, (query (u ++ [k])).sList = (query u).sList ++ [(query (u ++ [k])).aVal]) ∧
    ((query u).cBool = true ↔ ∀ M, ∃ k, M ≤ k ∧ (query (u ++ [k])).cBool = true) ∧
    (∀ n, (query u).oSet n ↔ ∃ k, (query (u ++ [k])).cBool = (query u).cBool ∧ n = (query (u ++ [k])).aVal)

def solveLeaf (code : List Nat → Option Bool) (s : List Nat) (R : InfSet) (aPar : Nat)
    (hCl : ClopenAt code s) (hStrict : StrictIncList s) (hAbR : ∀ i, AboveList s (R.val i))
    (hPref : ∀ j, j < s.length → code (s.take j) = none)
    (c : Bool) (hc : code s = some c) : SolveRes code s R aPar where
  outSet := R
  outColor := c
  sub := fun _ h => h
  hom := by
    intro C hSt hAbC _ _
    refine ⟨s.length, ?_, ?_⟩
    · rw [prefixInf_appendInf_self s C hSt hAbC, hc]
    · intro j hj
      rw [prefixInf_appendInf_of_le s C hSt hAbC (Nat.le_of_lt hj)]
      exact hPref j hj
  query u := match u with
    | [] => ⟨true, s, aPar, InRange R, InRange R, c⟩
    | _ :: _ => inactiveNode
  q_nil := rfl
  q_inact := by
    intro u hu
    cases u with
    | nil => simp at hu
    | cons k w =>
      refine ⟨rfl, ?_⟩
      intro m
      rfl
  q_act_clopen := by
    intro u hu
    cases u with
    | nil => exact ⟨hCl, hStrict, hPref, R, fun _ => Iff.rfl, hAbR⟩
    | cons _ _ => simp [inactiveNode] at hu
  q_leaf := by
    intro u hu _
    cases u with
    | nil =>
      refine ⟨fun _ => rfl, fun _ => Iff.rfl, ?_⟩
      simp [hc]
    | cons _ _ => simp [inactiveNode] at hu
  q_branch := by
    intro u hu hnone
    cases u with
    | nil =>
      simp only at hnone
      rw [hc] at hnone
      contradiction
    | cons _ _ => simp [inactiveNode] at hu

structure BranchStep (code : List Nat → Option Bool) (s : List Nat) (R : InfSet) where
  inSet : InfSet
  subIn : SubInf inSet R
  hAbIn : ∀ i, AboveList s (inSet.val i)
  a : Nat
  hAb_a : AboveList s a
  tailIn : InfSet
  hSubTail : ∀ x, InRange tailIn x → InRange inSet x ∧ a < x
  res : SolveRes code (s ++ [a]) tailIn a

noncomputable def buildStep (code : List Nat → Option Bool) (s : List Nat) (R : InfSet)
    (hNone : code s = none) (hStrict : StrictIncList s)
    (hAbR : ∀ i, AboveList s (R.val i))
    (hPref : ∀ j, j < s.length → code (s.take j) = none)
    (recFn : ∀ s', ChildRel code s' s → ∀ (R' : InfSet) (a' : Nat),
      StrictIncList s' → (∀ i, AboveList s' (R'.val i)) →
      (∀ j, j < s'.length → code (s'.take j) = none) →
      SolveRes code s' R' a') : Nat → BranchStep code s R
  | 0 =>
    let a := R.val 0
    let tail := tailInf R
    let ha : AboveList s a := hAbR 0
    let hStrict' : StrictIncList (s ++ [a]) := strictIncList_snoc hStrict ha
    let hAb' : ∀ i, AboveList (s ++ [a]) (tail.val i) := by
      intro i
      rw [aboveList_snoc_iff]
      exact ⟨hAbR (i + 1), R.strictMono 0 (i + 1) (by omega)⟩
    let hPref' : ∀ j, j < (s ++ [a]).length → code ((s ++ [a]).take j) = none := by
      intro j hj
      rw [List.length_append, List.length_singleton] at hj
      rw [take_snoc_of_lt (Nat.le_of_lt_succ hj)]
      by_cases hjs : j < s.length
      · exact hPref j hjs
      · have hjeq : j = s.length := by omega
        subst hjeq
        rw [List.take_length]
        exact hNone
    ⟨R, fun _ h => h, hAbR, a, ha, tail, fun x hx => (inRange_tailInf R x).mp hx,
      recFn (s ++ [a]) ⟨hNone, a, ha, rfl⟩ tail a hStrict' hAb' hPref'⟩
  | k + 1 =>
    let prev := buildStep code s R hNone hStrict hAbR hPref recFn k
    let inSet := prev.res.outSet
    let subIn : SubInf inSet R := fun n hn =>
      prev.subIn n (prev.hSubTail n (prev.res.sub n hn)).1
    let hAbIn : ∀ i, AboveList s (inSet.val i) := by
      intro i x hx
      obtain ⟨j, hj⟩ := subIn (inSet.val i) ⟨i, rfl⟩
      rw [← hj]
      exact hAbR j x hx
    let a := inSet.val 0
    let tail := tailInf inSet
    let ha : AboveList s a := hAbIn 0
    let hStrict' : StrictIncList (s ++ [a]) := strictIncList_snoc hStrict ha
    let hAb' : ∀ i, AboveList (s ++ [a]) (tail.val i) := by
      intro i
      rw [aboveList_snoc_iff]
      exact ⟨hAbIn (i + 1), inSet.strictMono 0 (i + 1) (by omega)⟩
    let hPref' : ∀ j, j < (s ++ [a]).length → code ((s ++ [a]).take j) = none := by
      intro j hj
      rw [List.length_append, List.length_singleton] at hj
      rw [take_snoc_of_lt (Nat.le_of_lt_succ hj)]
      by_cases hjs : j < s.length
      · exact hPref j hjs
      · have hjeq : j = s.length := by omega
        subst hjeq
        rw [List.take_length]
        exact hNone
    ⟨inSet, subIn, hAbIn, a, ha, tail, fun x hx => (inRange_tailInf inSet x).mp hx,
      recFn (s ++ [a]) ⟨hNone, a, ha, rfl⟩ tail a hStrict' hAb' hPref'⟩

theorem branchStep_succ_inSet {code : List Nat → Option Bool} {s : List Nat} {R : InfSet}
    {hNone hStrict hAbR hPref recFn} (k : Nat) :
    (buildStep code s R hNone hStrict hAbR hPref recFn (k + 1)).inSet =
      (buildStep code s R hNone hStrict hAbR hPref recFn k).res.outSet := rfl

theorem branchStep_a_lt_succ {code : List Nat → Option Bool} {s : List Nat} {R : InfSet}
    {hNone hStrict hAbR hPref recFn} (k : Nat) :
    (buildStep code s R hNone hStrict hAbR hPref recFn k).a <
      (buildStep code s R hNone hStrict hAbR hPref recFn (k + 1)).a := by
  let st := buildStep code s R hNone hStrict hAbR hPref recFn k
  have hmem : InRange st.res.outSet (st.res.outSet.val 0) := ⟨0, rfl⟩
  exact (st.hSubTail _ (st.res.sub _ hmem)).2

theorem branchStep_a_strictMono {code : List Nat → Option Bool} {s : List Nat} {R : InfSet}
    {hNone hStrict hAbR hPref recFn} {k m : Nat} (hkm : k < m) :
    (buildStep code s R hNone hStrict hAbR hPref recFn k).a <
      (buildStep code s R hNone hStrict hAbR hPref recFn m).a := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with
    | inl heq => rw [heq]; exact branchStep_a_lt_succ m
    | inr hlt => exact Nat.lt_trans (ih hlt) (branchStep_a_lt_succ m)

theorem branchStep_a_inj {code : List Nat → Option Bool} {s : List Nat} {R : InfSet}
    {hNone hStrict hAbR hPref recFn} {k m : Nat}
    (h : (buildStep code s R hNone hStrict hAbR hPref recFn k).a =
      (buildStep code s R hNone hStrict hAbR hPref recFn m).a) : k = m := by
  apply Classical.byContradiction
  intro hne
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have h1 := branchStep_a_strictMono (code := code) (s := s) (R := R)
      (hNone := hNone) (hStrict := hStrict) (hAbR := hAbR) (hPref := hPref) (recFn := recFn) hlt
    omega
  | inr hgt =>
    have h1 := branchStep_a_strictMono (code := code) (s := s) (R := R)
      (hNone := hNone) (hStrict := hStrict) (hAbR := hAbR) (hPref := hPref) (recFn := recFn) hgt
    omega

theorem branchStep_le_a {code : List Nat → Option Bool} {s : List Nat} {R : InfSet}
    {hNone hStrict hAbR hPref recFn} (k : Nat) :
    k ≤ (buildStep code s R hNone hStrict hAbR hPref recFn k).a := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := branchStep_a_lt_succ (code := code) (s := s) (R := R)
      (hNone := hNone) (hStrict := hStrict) (hAbR := hAbR) (hPref := hPref) (recFn := recFn) k
    omega

theorem branchStep_sub_le {code : List Nat → Option Bool} {s : List Nat} {R : InfSet}
    {hNone hStrict hAbR hPref recFn} {k m : Nat} (hkm : k ≤ m) :
    SubInf (buildStep code s R hNone hStrict hAbR hPref recFn m).inSet
      (buildStep code s R hNone hStrict hAbR hPref recFn k).inSet := by
  induction hkm with
  | refl => exact fun _ h => h
  | @step m _ ih =>
    intro n hn
    let st := buildStep code s R hNone hStrict hAbR hPref recFn m
    exact ih n (st.hSubTail n (st.res.sub n hn)).1

noncomputable def solveBranch (code : List Nat → Option Bool) (s : List Nat) (R : InfSet)
    (aPar : Nat) (hCl : ClopenAt code s) (hNone : code s = none)
    (hStrict : StrictIncList s) (hAbR : ∀ i, AboveList s (R.val i))
    (hPref : ∀ j, j < s.length → code (s.take j) = none)
    (recFn : ∀ s', ChildRel code s' s → ∀ (R' : InfSet) (a' : Nat),
      StrictIncList s' → (∀ i, AboveList s' (R'.val i)) →
      (∀ j, j < s'.length → code (s'.take j) = none) →
      SolveRes code s' R' a') : SolveRes code s R aPar :=
  let step := buildStep code s R hNone hStrict hAbR hPref recFn
  let c : Bool := open Classical in
    if (∀ M, ∃ k, M ≤ k ∧ (step k).res.outColor = true) then true else false
  let hcUnb : ∀ M, ∃ k, M ≤ k ∧ (step k).res.outColor = c := by
    intro M
    by_cases htrue : ∀ M', ∃ k, M' ≤ k ∧ (step k).res.outColor = true
    · have hc : c = true := open Classical in if_pos htrue
      rw [hc]
      exact htrue M
    · have hc : c = false := open Classical in if_neg htrue
      rw [hc]
      have hnot : ∃ M₀, ∀ k, M₀ ≤ k → (step k).res.outColor ≠ true := by
        apply Classical.byContradiction
        intro hcon
        apply htrue
        intro M'
        apply Classical.byContradiction
        intro hcon'
        exact hcon ⟨M', fun k hmk hcol => hcon' ⟨k, hmk, hcol⟩⟩
      obtain ⟨M₀, hM₀⟩ := hnot
      refine ⟨max M M₀, Nat.le_max_left M M₀, ?_⟩
      have hne := hM₀ (max M M₀) (Nat.le_max_right M M₀)
      cases hcol : (step (max M M₀)).res.outColor <;> simp_all
  let P : Nat → Prop := fun n => ∃ k, (step k).res.outColor = c ∧ n = (step k).a
  let hPUnb : ∀ M, ∃ n, M ≤ n ∧ P n := by
    intro M
    obtain ⟨k, hMk, hck⟩ := hcUnb M
    exact ⟨(step k).a, Nat.le_trans hMk (branchStep_le_a k), k, hck, rfl⟩
  let outSet := enumInf P hPUnb
  { outSet := outSet
    outColor := c
    sub := by
      intro n hn
      rw [enumInf_inRange] at hn
      obtain ⟨k, _, rfl⟩ := hn
      exact (step k).subIn (step k).a ⟨0, by cases k <;> rfl⟩
    hom := by
      intro C hStC hAbC hCsub _
      have hC0 : InRange outSet (C.val 0) := hCsub (C.val 0) ⟨0, rfl⟩
      rw [enumInf_inRange] at hC0
      obtain ⟨k, hck, ha0⟩ := hC0
      have hTailSub : SubInf (tailInf C) (step k).res.outSet := by
        intro x hx
        rw [inRange_tailInf] at hx
        obtain ⟨hxC, hxgt⟩ := hx
        have hxOut : InRange outSet x := hCsub x hxC
        rw [enumInf_inRange] at hxOut
        obtain ⟨m, _, rfl⟩ := hxOut
        have hlt_a : (step k).a < (step m).a := by omega
        have hkm : k < m := by
          apply Classical.byContradiction
          intro hge
          cases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with
          | inl heq => subst heq; omega
          | inr hgt =>
            have h1 := branchStep_a_strictMono (code := code) (s := s) (R := R)
              (hNone := hNone) (hStrict := hStrict) (hAbR := hAbR) (hPref := hPref) (recFn := recFn) hgt
            dsimp only [step] at hlt_a
            omega
        have hsub := branchStep_sub_le (code := code) (s := s) (R := R)
          (hNone := hNone) (hStrict := hStrict) (hAbR := hAbR) (hPref := hPref)
          (recFn := recFn) hkm
        exact hsub (step m).a ⟨0, by cases m <;> rfl⟩
      have hSt' : StrictIncList (s ++ [(step k).a]) :=
        strictIncList_snoc hStrict (step k).hAb_a
      have hAbTail : ∀ i, AboveList (s ++ [(step k).a]) ((tailInf C).val i) := by
        intro i
        rw [aboveList_snoc_iff]
        refine ⟨hAbC (i + 1), ?_⟩
        rw [← ha0]
        exact C.strictMono 0 (i + 1) (by omega)
      have hPref' : ∀ j, j < (s ++ [(step k).a]).length → code ((s ++ [(step k).a]).take j) = none := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj
        rw [take_snoc_of_lt (Nat.le_of_lt_succ hj)]
        by_cases hjs : j < s.length
        · exact hPref j hjs
        · have hjeq : j = s.length := by omega
          subst hjeq
          rw [List.take_length]
          exact hNone
      have heval := (step k).res.hom (tailInf C) hSt' hAbTail hTailSub hPref'
      rw [hck] at heval
      refine (evalClopen_congr ?_).mp heval
      intro i
      simp only [appendInf]
      by_cases hi : i < s.length
      · have hi' : i < (s ++ [(step k).a]).length := by
          rw [List.length_append, List.length_singleton]; omega
        rw [dif_pos hi', dif_pos hi, List.getElem_append_left hi]
      · by_cases hieq : i = s.length
        · subst hieq
          have hi' : s.length < (s ++ [(step k).a]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [dif_pos hi', dif_neg (Nat.lt_irrefl _)]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [List.getElem_cons_zero, Nat.sub_self, ha0]
        · have hi' : ¬ i < (s ++ [(step k).a]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [dif_neg hi', dif_neg hi]
          simp only [tailInf]
          have hsub_eq : i - (s ++ [(step k).a]).length + 1 = i - s.length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [hsub_eq]
    query := fun u => match u with
      | [] => ⟨true, s, aPar, InRange R, InRange outSet, c⟩
      | k :: w => (step k).res.query w
    q_nil := rfl
    q_inact := by
      intro u hu
      cases u with
      | nil => simp at hu
      | cons k w =>
        obtain ⟨h1, h2⟩ := (step k).res.q_inact w hu
        exact ⟨h1, fun m => h2 m⟩
    q_act_clopen := by
      intro u hu
      cases u with
      | nil => exact ⟨hCl, hStrict, hPref, R, fun _ => Iff.rfl, hAbR⟩
      | cons k w => exact (step k).res.q_act_clopen w hu
    q_leaf := by
      intro u hu hleaf
      cases u with
      | nil =>
        obtain ⟨c', hc'⟩ := hleaf
        simp only at hc'
        rw [hNone] at hc'
        contradiction
      | cons k w =>
        obtain ⟨h1, h2, h3⟩ := (step k).res.q_leaf w hu hleaf
        exact ⟨h1, h2, h3⟩
    q_branch := by
      intro u hu hnu
      cases u with
      | nil =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k
          change ((step k).res.query []).act = true
          rw [(step k).res.q_nil]
        · refine ⟨(step 0).a, ?_, ⟨0, rfl⟩, ?_, ?_⟩
          · change ((step 0).res.query []).aVal = (step 0).a
            rw [(step 0).res.q_nil]
          · intro m hm
            have hm' : m < R.val 0 := hm
            rintro ⟨i, rfl⟩
            have h0 := inf_strictMono_le R (Nat.zero_le i)
            omega
          · intro n
            change ((step 0).res.query []).iSet n ↔ InRange R n ∧ (step 0).a < n
            rw [(step 0).res.q_nil]
            exact inRange_tailInf R n
        · intro k
          refine ⟨(step (k + 1)).a, ?_, ?_, ?_, ?_⟩
          · change ((step (k + 1)).res.query []).aVal = (step (k + 1)).a
            rw [(step (k + 1)).res.q_nil]
          · change ((step k).res.query []).oSet ((step (k + 1)).a)
            rw [(step k).res.q_nil]
            exact ⟨0, rfl⟩
          · intro m hm
            change ¬ ((step k).res.query []).oSet m
            rw [(step k).res.q_nil]
            have hm' : m < (step (k + 1)).a := hm
            rintro ⟨i, rfl⟩
            have h0 := inf_strictMono_le (step k).res.outSet (Nat.zero_le i)
            change (step (k + 1)).a ≤ (step k).res.outSet.val i at h0
            omega
          · intro n
            change ((step (k + 1)).res.query []).iSet n ↔ ((step k).res.query []).oSet n ∧ (step (k + 1)).a < n
            rw [(step (k + 1)).res.q_nil, (step k).res.q_nil]
            exact inRange_tailInf (step k).res.outSet n
        · intro k
          change ((step k).res.query []).sList = s ++ [((step k).res.query []).aVal]
          rw [(step k).res.q_nil]
        · constructor
          · intro hc M
            have hc' : c = true := hc
            rw [hc'] at hcUnb
            obtain ⟨k, hMk, hck⟩ := hcUnb M
            refine ⟨k, hMk, ?_⟩
            change ((step k).res.query []).cBool = true
            rw [(step k).res.q_nil]
            exact hck
          · intro hall
            by_cases hc : c = true
            · exact hc
            · have hcf : c = false := by cases hc' : c <;> simp_all
              have hnot : ¬ ∀ M, ∃ k, M ≤ k ∧ ((step k).res.query []).cBool = true := by
                intro h
                -- If infinitely many k have true, then c would be true by definition of c
                have htrue : ∀ M, ∃ k, M ≤ k ∧ (step k).res.outColor = true := by
                  intro M
                  obtain ⟨k, hMk, hck⟩ := h M
                  rw [(step k).res.q_nil] at hck
                  exact ⟨k, hMk, hck⟩
                have hct : c = true := open Classical in if_pos htrue
                rw [hcf] at hct
                contradiction
              exact absurd (hnot hall) False.elim
        · intro n
          change InRange outSet n ↔ ∃ k, ((step k).res.query []).cBool = c ∧ n = ((step k).res.query []).aVal
          rw [enumInf_inRange]
          constructor
          · rintro ⟨k, hck, rfl⟩
            refine ⟨k, ?_, ?_⟩
            · rw [(step k).res.q_nil]; exact hck
            · rw [(step k).res.q_nil]
          · rintro ⟨k, hck, rfl⟩
            rw [(step k).res.q_nil] at hck
            refine ⟨k, hck, ?_⟩
            rw [(step k).res.q_nil]
      | cons k w =>
        exact (step k).res.q_branch w hu hnu }

noncomputable def solveAt (code : List Nat → Option Bool) (s : List Nat) (hAcc : Acc (ChildRel code) s)
    (hCl : ClopenAt code s) (R : InfSet) (aPar : Nat)
    (hStrict : StrictIncList s) (hAbR : ∀ i, AboveList s (R.val i))
    (hPref : ∀ j, j < s.length → code (s.take j) = none) : SolveRes code s R aPar :=
  @Acc.rec (List Nat) (ChildRel code)
    (fun s _ => ClopenAt code s → ∀ (R : InfSet) (aPar : Nat),
      StrictIncList s → (∀ i, AboveList s (R.val i)) →
      (∀ j, j < s.length → code (s.take j) = none) → SolveRes code s R aPar)
    (fun s _ ih hCls R' aPar' hSt hAb hPr =>
      match hcs : code s with
      | some c => solveLeaf code s R' aPar' hCls hSt hAb hPr c hcs
      | none =>
        solveBranch code s R' aPar' hCls hcs hSt hAb hPr
          (fun s' hrel R'' a'' hSt'' hAb'' hPr'' =>
            have hCls' : ClopenAt code s' := by
              cases hCls with
              | leaf _ _ hs => rw [hs] at hcs; contradiction
              | branch _ _ hchild =>
                obtain ⟨_, n, han, rfl⟩ := hrel
                exact hchild n han
            ih s' hrel hCls' R'' a'' hSt'' hAb'' hPr''))
    s hAcc hCl R aPar hStrict hAbR hPref

theorem part1_theorem (code : List Nat → Option Bool) (hCl : ClopenAt code []) (A : InfSet) :
    ∃ (B : InfSet) (c : Bool), SubInf B A ∧ IsHomogeneous code B c := by
  let res := solveAt code [] (clopenAt_acc code hCl) hCl A 0
    (fun _ _ hi _ _ => by simp at hi) (fun _ _ hx => by simp at hx) (fun _ hj => by simp at hj)
  refine ⟨res.outSet, res.outColor, res.sub, ?_⟩
  intro C hCB
  have hAb : ∀ i, AboveList [] (C.val i) := fun _ _ hx => by simp at hx
  have hev := res.hom C (fun _ _ hi _ _ => by simp at hi) hAb hCB (fun _ hj => by simp at hj)
  refine (evalClopen_congr ?_).mp hev
  intro i
  simp [appendInf]

-- ============================================================
-- Section 4: Arithmetical formulas, Φ(X), and Part 3
-- ============================================================

def numLit : Nat → NumTerm
  | 0 => .zero
  | n + 1 => .succ (numLit n)

@[simp] theorem evalNumTerm_numLit (env : Nat → Nat) (n : Nat) :
    evalNumTerm env (numLit n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numLit, evalNumTerm, ih]

def shiftNumTerm (k : Nat) : NumTerm → NumTerm
  | .var v => .var (v + k)
  | .zero => .zero
  | .succ t => .succ (shiftNumTerm k t)
  | .add t₁ t₂ => .add (shiftNumTerm k t₁) (shiftNumTerm k t₂)
  | .mul t₁ t₂ => .mul (shiftNumTerm k t₁) (shiftNumTerm k t₂)

theorem evalNumTerm_shift (env : Nat → Nat) (k : Nat) (t : NumTerm) :
    evalNumTerm env (shiftNumTerm k t) = evalNumTerm (fun w => env (w + k)) t := by
  induction t with
  | var v => rfl
  | zero => rfl
  | succ t ih => simp [shiftNumTerm, evalNumTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [shiftNumTerm, evalNumTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [shiftNumTerm, evalNumTerm, ih₁, ih₂]

def shiftArith0 (k : Nat) : Arith0Form → Arith0Form
  | .eq t₁ t₂ => .eq (shiftNumTerm k t₁) (shiftNumTerm k t₂)
  | .lt t₁ t₂ => .lt (shiftNumTerm k t₁) (shiftNumTerm k t₂)
  | .not φ => .not (shiftArith0 k φ)
  | .and φ ψ => .and (shiftArith0 k φ) (shiftArith0 k ψ)
  | .ex v φ => .ex (v + k) (shiftArith0 k φ)

theorem evalArith0_shift (env : Nat → Nat) (k : Nat) (φ : Arith0Form) :
    evalArith0 env (shiftArith0 k φ) ↔ evalArith0 (fun w => env (w + k)) φ := by
  induction φ generalizing env with
  | eq t₁ t₂ => simp [shiftArith0, evalArith0, evalNumTerm_shift]
  | lt t₁ t₂ => simp [shiftArith0, evalArith0, evalNumTerm_shift]
  | not φ ih => simp [shiftArith0, evalArith0, ih]
  | and φ ψ ihφ ihψ => simp [shiftArith0, evalArith0, ihφ, ihψ]
  | ex v φ ih =>
    simp only [shiftArith0, evalArith0]
    constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
    · rw [ih] at hn
      have hfun : (fun w => updateEnv env (v + k) n (w + k)) = updateEnv (fun w => env (w + k)) v n := by
        funext w
        simp only [updateEnv]
        by_cases h : w = v
        · subst h; simp
        · have h' : w + k ≠ v + k := by omega
          simp [h, h']
      rwa [hfun] at hn
    · rw [ih]
      have hfun : (fun w => updateEnv env (v + k) n (w + k)) = updateEnv (fun w => env (w + k)) v n := by
        funext w
        simp only [updateEnv]
        by_cases h : w = v
        · subst h; simp
        · have h' : w + k ≠ v + k := by omega
          simp [h, h']
      rwa [hfun]

def toArith2 : Arith0Form → Arith2Form
  | .eq t₁ t₂ => .eq t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .not φ => .not (toArith2 φ)
  | .and φ ψ => .and (toArith2 φ) (toArith2 ψ)
  | .ex v φ => .ex v (toArith2 φ)

@[simp] theorem evalArith2_toArith2 (X : Nat → Prop) (env : Nat → Nat) (φ : Arith0Form) :
    evalArith2 X env (toArith2 φ) ↔ evalArith0 env φ := by
  induction φ generalizing env with
  | eq t₁ t₂ => rfl
  | lt t₁ t₂ => rfl
  | not φ ih => simp [toArith2, evalArith2, evalArith0, ih]
  | and φ ψ ihφ ihψ => simp [toArith2, evalArith2, evalArith0, ihφ, ihψ]
  | ex v φ ih => simp [toArith2, evalArith2, evalArith0, ih]

def fTrue : Arith2Form := .eq .zero .zero
def fFalse : Arith2Form := .not fTrue
def fImp (φ ψ : Arith2Form) : Arith2Form := .not (.and φ (.not ψ))
def fOr (φ ψ : Arith2Form) : Arith2Form := .not (.and (.not φ) (.not ψ))
def fIff (φ ψ : Arith2Form) : Arith2Form := .and (fImp φ ψ) (fImp ψ φ)
def fAll (v : Nat) (φ : Arith2Form) : Arith2Form := .not (.ex v (.not φ))
def fLe (t₁ t₂ : NumTerm) : Arith2Form := .lt t₁ (.succ t₂)

@[simp] theorem evalArith2_fTrue (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env fTrue ↔ True := by simp [fTrue, evalArith2]

@[simp] theorem evalArith2_fFalse (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env fFalse ↔ False := by simp [fFalse, evalArith2]

@[simp] theorem evalArith2_fImp (X : Nat → Prop) (env : Nat → Nat) (φ ψ : Arith2Form) :
    evalArith2 X env (fImp φ ψ) ↔ (evalArith2 X env φ → evalArith2 X env ψ) := by
  simp only [fImp, evalArith2]
  constructor
  · intro h hφ
    exact Classical.byContradiction fun hψ => h ⟨hφ, hψ⟩
  · rintro h ⟨hφ, hψ⟩
    exact hψ (h hφ)

@[simp] theorem evalArith2_fIff (X : Nat → Prop) (env : Nat → Nat) (φ ψ : Arith2Form) :
    evalArith2 X env (fIff φ ψ) ↔ (evalArith2 X env φ ↔ evalArith2 X env ψ) := by
  simp only [fIff, evalArith2, evalArith2_fImp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

@[simp] theorem evalArith2_fAll (X : Nat → Prop) (env : Nat → Nat) (v : Nat) (φ : Arith2Form) :
    evalArith2 X env (fAll v φ) ↔ ∀ n : Nat, evalArith2 X (updateEnv env v n) φ := by
  simp only [fAll, evalArith2]
  constructor
  · intro h n
    exact Classical.byContradiction fun hn => h ⟨n, hn⟩
  · rintro h ⟨n, hn⟩
    exact hn (h n)

@[simp] theorem evalArith2_fLe (X : Nat → Prop) (env : Nat → Nat) (t₁ t₂ : NumTerm) :
    evalArith2 X env (fLe t₁ t₂) ↔ evalNumTerm env t₁ ≤ evalNumTerm env t₂ := by
  simp [fLe, evalArith2, evalNumTerm, Nat.lt_succ_iff]

@[simp] theorem evalNumTerm_update_ne (env : Nat → Nat) (v w n : Nat) (h : w ≠ v) :
    evalNumTerm (updateEnv env v n) (.var w) = env w := by
  simp [evalNumTerm, updateEnv, h]

def UsesVarsBelow (k : Nat) : NumTerm → Prop
  | .var v => v < k
  | .zero => True
  | .succ t => UsesVarsBelow k t
  | .add t₁ t₂ => UsesVarsBelow k t₁ ∧ UsesVarsBelow k t₂
  | .mul t₁ t₂ => UsesVarsBelow k t₁ ∧ UsesVarsBelow k t₂

theorem evalNumTerm_update_of_below (env : Nat → Nat) (k n : Nat) (t : NumTerm)
    (ht : UsesVarsBelow k t) :
    evalNumTerm (updateEnv env k n) t = evalNumTerm env t := by
  induction t with
  | var v =>
    have hne : v ≠ k := Nat.ne_of_lt ht
    simp [evalNumTerm, updateEnv, hne]
  | zero => rfl
  | succ t ih => simp [evalNumTerm, ih ht]
  | add t₁ t₂ ih₁ ih₂ => simp [evalNumTerm, ih₁ ht.1, ih₂ ht.2]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalNumTerm, ih₁ ht.1, ih₂ ht.2]

def fPair (a b p : NumTerm) : Arith2Form :=
  .eq (.mul (numLit 2) p) (.add (.mul (.add a b) (.succ (.add a b))) (.mul (numLit 2) b))

theorem evalArith2_fPair (X : Nat → Prop) (env : Nat → Nat) (a b p : NumTerm) :
    evalArith2 X env (fPair a b p) ↔
      evalNumTerm env p = cantorPair (evalNumTerm env a) (evalNumTerm env b) := by
  simp only [fPair, evalArith2, evalNumTerm, evalNumTerm_numLit]
  exact (cantorPair_char _ _ _).symm

def fTag (tag : Nat) (u arg : NumTerm) : Arith2Form :=
  .ex 10 (.and (fPair u arg (.var 10)) (.mem (.add (.mul (numLit 6) (.var 10)) (numLit tag))))

theorem evalArith2_fTag (X : Nat → Prop) (env : Nat → Nat) (tag : Nat) (u arg : NumTerm)
    (hu : UsesVarsBelow 10 u) (ha : UsesVarsBelow 10 arg) :
    evalArith2 X env (fTag tag u arg) ↔
      X (6 * cantorPair (evalNumTerm env u) (evalNumTerm env arg) + tag) := by
  simp only [fTag, evalArith2, evalArith2_fPair, evalNumTerm, evalNumTerm_numLit]
  constructor
  · rintro ⟨p, ⟨hp, hmem⟩⟩
    rw [evalNumTerm_update_of_below env 10 p u hu, evalNumTerm_update_of_below env 10 p arg ha] at hp
    simp only [updateEnv, ite_true] at hp hmem
    rw [hp] at hmem
    exact hmem
  · intro hmem
    refine ⟨cantorPair (evalNumTerm env u) (evalNumTerm env arg), ⟨?_, ?_⟩⟩
    · rw [evalNumTerm_update_of_below env 10 _ u hu, evalNumTerm_update_of_below env 10 _ arg ha]
      simp [updateEnv]
    · simp only [updateEnv, ite_true]
      exact hmem

def fAct (u : NumTerm) : Arith2Form := fTag 0 u .zero
def fS (u e : NumTerm) : Arith2Form := fTag 1 u e
def fA (u a : NumTerm) : Arith2Form := fTag 2 u a
def fI (u n : NumTerm) : Arith2Form := fTag 3 u n
def fO (u n : NumTerm) : Arith2Form := fTag 4 u n
def fC (u : NumTerm) : Arith2Form := fTag 5 u .zero

def fEval0 (φ : Arith0Form) (eVar : Nat) : Arith2Form :=
  .ex 20 (.and (.eq (.var 20) (.var eVar)) (toArith2 (shiftArith0 20 φ)))

theorem evalArith2_fEval0 (X : Nat → Prop) (env : Nat → Nat) (φ : Arith0Form)
    (hOnly : OnlyVar0 φ) (eVar : Nat) (he : eVar < 20) :
    evalArith2 X env (fEval0 φ eVar) ↔ evalArith0 (fun _ => env eVar) φ := by
  simp only [fEval0, evalArith2, evalArith2_toArith2, evalArith0_shift, evalNumTerm]
  have hne : eVar ≠ 20 := Nat.ne_of_lt he
  constructor
  · rintro ⟨m, hm, hev⟩
    simp only [updateEnv, ite_true, hne, ite_false] at hm
    subst hm
    exact (hOnly (fun w => updateEnv env 20 (env eVar) (w + 20)) (fun _ => env eVar) (by simp [updateEnv])).mp hev
  · intro hev
    refine ⟨env eVar, ?_, ?_⟩
    · simp [updateEnv, hne]
    · exact (hOnly (fun w => updateEnv env 20 (env eVar) (w + 20)) (fun _ => env eVar) (by simp [updateEnv])).mpr hev

def clause0a : Arith2Form :=
  .and
    (fAll 0 (fAll 1 (fImp (fTag 0 (.var 0) (.var 1)) (.eq (.var 1) .zero))))
    (fAll 0 (fAll 1 (fImp (fTag 5 (.var 0) (.var 1)) (.eq (.var 1) .zero))))

theorem eval_clause0a (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env clause0a ↔
      (∀ u arg, X (6 * cantorPair u arg + 0) → arg = 0) ∧
      (∀ u arg, X (6 * cantorPair u arg + 5) → arg = 0) := by
  simp only [clause0a, evalArith2, evalArith2_fAll, evalArith2_fImp]
  constructor
  · rintro ⟨h0, h5⟩
    constructor
    · intro u arg hx
      have hu := h0 u arg
      rw [evalArith2_fTag _ _ 0 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hu
      simp only [evalNumTerm, updateEnv] at hu
      simp at hu
      exact hu hx
    · intro u arg hx
      have hu := h5 u arg
      rw [evalArith2_fTag _ _ 5 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hu
      simp only [evalNumTerm, updateEnv] at hu
      simp at hu
      exact hu hx
  · rintro ⟨h0, h5⟩
    constructor
    · intro u arg
      rw [evalArith2_fTag _ _ 0 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simp [evalNumTerm, updateEnv]
      exact h0 u arg
    · intro u arg
      rw [evalArith2_fTag _ _ 5 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simp [evalNumTerm, updateEnv]
      exact h5 u arg

def clause0b : Arith2Form :=
  fAll 0 (fImp (.not (fAct (.var 0)))
    (.and (fAll 1 (.not (fS (.var 0) (.var 1))))
      (.and (fAll 1 (.not (fA (.var 0) (.var 1))))
        (.and (fAll 1 (.not (fI (.var 0) (.var 1))))
          (.and (fAll 1 (.not (fO (.var 0) (.var 1))))
            (.not (fC (.var 0))))))))

theorem eval_clause0b (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env clause0b ↔
      ∀ u, ¬ X (6 * cantorPair u 0 + 0) →
        (∀ e, ¬ X (6 * cantorPair u e + 1)) ∧
        (∀ a, ¬ X (6 * cantorPair u a + 2)) ∧
        (∀ n, ¬ X (6 * cantorPair u n + 3)) ∧
        (∀ n, ¬ X (6 * cantorPair u n + 4)) ∧
        ¬ X (6 * cantorPair u 0 + 5) := by
  simp only [clause0b, evalArith2, evalArith2_fAll, evalArith2_fImp, fAct, fS, fA, fI, fO, fC]
  constructor
  · intro h u hnot
    have hu := h u
    rw [evalArith2_fTag _ _ 0 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hu
    simp only [evalNumTerm, updateEnv, ite_true] at hu
    have hr := hu hnot
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e
      have h1 := hr.1 e
      rw [evalArith2_fTag _ _ 1 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at h1
      simpa [evalNumTerm, updateEnv] using h1
    · intro a
      have h2 := hr.2.1 a
      rw [evalArith2_fTag _ _ 2 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at h2
      simpa [evalNumTerm, updateEnv] using h2
    · intro n
      have h3 := hr.2.2.1 n
      rw [evalArith2_fTag _ _ 3 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at h3
      simpa [evalNumTerm, updateEnv] using h3
    · intro n
      have h4 := hr.2.2.2.1 n
      rw [evalArith2_fTag _ _ 4 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at h4
      simpa [evalNumTerm, updateEnv] using h4
    · have h5 := hr.2.2.2.2
      rw [evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at h5
      simpa [evalNumTerm, updateEnv] using h5
  · intro h u
    rw [evalArith2_fTag _ _ 0 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
    simp only [evalNumTerm, updateEnv, ite_true]
    intro hnot
    obtain ⟨h1, h2, h3, h4, h5⟩ := h u hnot
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e
      rw [evalArith2_fTag _ _ 1 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h1 e
    · intro a
      rw [evalArith2_fTag _ _ 2 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h2 a
    · intro n
      rw [evalArith2_fTag _ _ 3 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h3 n
    · intro n
      rw [evalArith2_fTag _ _ 4 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h4 n
    · rw [evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h5

def clause1 : Arith2Form :=
  .and (fAct .zero)
    (.and (fAll 1 (fIff (fS .zero (.var 1)) (.eq (.var 1) .zero)))
      (.and (fAll 1 (.not (fA .zero (.var 1))))
        (fAll 1 (fI .zero (.var 1)))))

theorem eval_clause1 (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env clause1 ↔
      X (6 * cantorPair 0 0 + 0) ∧
      (∀ e, X (6 * cantorPair 0 e + 1) ↔ e = 0) ∧
      (∀ a, ¬ X (6 * cantorPair 0 a + 2)) ∧
      (∀ n, X (6 * cantorPair 0 n + 3)) := by
  simp only [clause1, evalArith2, evalArith2_fAll, evalArith2_fIff, fAct, fS, fA, fI]
  rw [evalArith2_fTag _ _ 0 .zero .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
  simp only [evalNumTerm]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro e
      have he := h1 e
      rw [evalArith2_fTag _ _ 1 .zero (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at he
      simpa [evalNumTerm, updateEnv] using he
    · intro a
      have ha := h2 a
      rw [evalArith2_fTag _ _ 2 .zero (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ha
      simpa [evalNumTerm, updateEnv] using ha
    · intro n
      have hn := h3 n
      rw [evalArith2_fTag _ _ 3 .zero (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hn
      simpa [evalNumTerm, updateEnv] using hn
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro e
      rw [evalArith2_fTag _ _ 1 .zero (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h1 e
    · intro a
      rw [evalArith2_fTag _ _ 2 .zero (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h2 a
    · intro n
      rw [evalArith2_fTag _ _ 3 .zero (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using h3 n

def clause2A (uVar u'Var targetTag : Nat) : Arith2Form :=
  .ex 4 (.and (fA (.var u'Var) (.var 4))
    (.and (fTag targetTag (.var uVar) (.var 4))
      (.and (fAll 5 (fImp (.lt (.var 5) (.var 4)) (.not (fTag targetTag (.var uVar) (.var 5)))))
        (fAll 5 (fImp (fA (.var u'Var) (.var 5)) (.eq (.var 5) (.var 4)))))))

theorem eval_clause2A (X : Nat → Prop) (env : Nat → Nat) (uVar u'Var targetTag : Nat)
    (hu : uVar < 4) (hu' : u'Var < 4) :
    evalArith2 X env (clause2A uVar u'Var targetTag) ↔
      ∃ a, X (6 * cantorPair (env u'Var) a + 2) ∧
        X (6 * cantorPair (env uVar) a + targetTag) ∧
        (∀ m, m < a → ¬ X (6 * cantorPair (env uVar) m + targetTag)) ∧
        (∀ a', X (6 * cantorPair (env u'Var) a' + 2) → a' = a) := by
  have hu4 : uVar ≠ 4 := by omega
  have hu'4 : u'Var ≠ 4 := by omega
  have hu5 : uVar ≠ 5 := by omega
  have hu'5 : u'Var ≠ 5 := by omega
  simp only [clause2A, evalArith2, evalArith2_fAll, evalArith2_fImp, fA]
  constructor <;> rintro ⟨a, ha1, ha2, ha3, ha4⟩ <;> refine ⟨a, ?_, ?_, ?_, ?_⟩
  · rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at ha1
    simpa [evalNumTerm, updateEnv, hu'4] using ha1
  · rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at ha2
    simpa [evalNumTerm, updateEnv, hu4] using ha2
  · intro m hm
    have h := ha3 m
    rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at h
    simp [evalNumTerm, updateEnv, hu4, hu5] at h
    exact h hm
  · intro a' ha'
    have h := ha4 a'
    rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at h
    simp [evalNumTerm, updateEnv, hu'4, hu'5] at h
    exact h ha'
  · rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
    simpa [evalNumTerm, updateEnv, hu'4] using ha1
  · rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
    simpa [evalNumTerm, updateEnv, hu4] using ha2
  · intro m hm
    rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
    simpa [evalNumTerm, updateEnv, hu4, hu5] using ha3 m hm
  · intro a'
    rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
    simpa [evalNumTerm, updateEnv, hu'4, hu'5] using ha4 a'

def clause2I (uVar u'Var targetTag : Nat) : Arith2Form :=
  fAll 4 (fIff (fI (.var u'Var) (.var 4))
    (.ex 5 (.and (fA (.var u'Var) (.var 5))
      (.and (fTag targetTag (.var uVar) (.var 4)) (.lt (.var 5) (.var 4))))))

theorem eval_clause2I (X : Nat → Prop) (env : Nat → Nat) (uVar u'Var targetTag : Nat)
    (hu : uVar < 4) (hu' : u'Var < 4) :
    evalArith2 X env (clause2I uVar u'Var targetTag) ↔
      ∀ n, X (6 * cantorPair (env u'Var) n + 3) ↔
        ∃ a, X (6 * cantorPair (env u'Var) a + 2) ∧
          X (6 * cantorPair (env uVar) n + targetTag) ∧ a < n := by
  have hu4 : uVar ≠ 4 := by omega
  have hu'4 : u'Var ≠ 4 := by omega
  have hu5 : uVar ≠ 5 := by omega
  have hu'5 : u'Var ≠ 5 := by omega
  simp only [clause2I, evalArith2, evalArith2_fAll, evalArith2_fIff, fI, fA]
  constructor
  · intro h n
    have hn := h n
    rw [evalArith2_fTag _ _ 3 (.var u'Var) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at hn
    simp only [evalNumTerm, updateEnv, hu'4, ite_true, ite_false] at hn
    rw [hn]
    constructor <;> rintro ⟨a, ha1, ha2, ha3⟩ <;> refine ⟨a, ?_, ?_, ?_⟩
    · rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at ha1
      simpa [evalNumTerm, updateEnv, hu'4, hu'5] using ha1
    · rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at ha2
      simpa [evalNumTerm, updateEnv, hu4, hu5] using ha2
    · simpa [updateEnv] using ha3
    · rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv, hu'4, hu'5] using ha1
    · rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv, hu4, hu5] using ha2
    · simpa [updateEnv] using ha3
  · intro h n
    rw [evalArith2_fTag _ _ 3 (.var u'Var) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
    simp only [evalNumTerm, updateEnv, hu'4, ite_true, ite_false]
    rw [h n]
    constructor <;> rintro ⟨a, ha1, ha2, ha3⟩ <;> refine ⟨a, ?_, ?_, ?_⟩
    · rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv, hu'4, hu'5] using ha1
    · rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv, hu4, hu5] using ha2
    · simpa [updateEnv] using ha3
    · rw [evalArith2_fTag _ _ 2 (.var u'Var) (.var 5) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at ha1
      simpa [evalNumTerm, updateEnv, hu'4, hu'5] using ha1
    · rw [evalArith2_fTag _ _ targetTag (.var uVar) (.var 4) (by simp [UsesVarsBelow]; omega) (by simp [UsesVarsBelow])] at ha2
      simpa [evalNumTerm, updateEnv, hu4, hu5] using ha2
    · simpa [updateEnv] using ha3

def clause2S : Arith2Form :=
  fAll 4 (fIff (fS (.var 2) (.var 4))
    (.ex 5 (.and (fS (.var 0) (.var 5))
      (.ex 6 (.and (fA (.var 2) (.var 6))
        (.ex 7 (.and (fPair (.var 5) (.var 6) (.var 7)) (.eq (.var 4) (.succ (.var 7))))))))))

theorem eval_clause2S (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env clause2S ↔
      ∀ e', X (6 * cantorPair (env 2) e' + 1) ↔
        ∃ e a, X (6 * cantorPair (env 0) e + 1) ∧
          X (6 * cantorPair (env 2) a + 2) ∧
          e' = cantorPair e a + 1 := by
  simp only [clause2S, evalArith2, evalArith2_fAll, evalArith2_fIff, fS, fA]
  constructor
  · intro h e'
    have he' := h e'
    rw [evalArith2_fTag _ _ 1 (.var 2) (.var 4) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at he'
    simp [evalNumTerm, updateEnv] at he'
    rw [he']
    constructor
    · rintro ⟨e, hs, a, ha, p, hp, heq⟩
      rw [evalArith2_fTag _ _ 1 (.var 0) (.var 5) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hs
      rw [evalArith2_fTag _ _ 2 (.var 2) (.var 6) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ha
      rw [evalArith2_fPair] at hp
      simp [evalNumTerm, updateEnv] at hs ha hp heq
      exact ⟨e, a, hs, ha, by rw [heq, hp]⟩
    · rintro ⟨e, a, hs, ha, rfl⟩
      refine ⟨e, ?_, a, ?_, cantorPair e a, ?_, ?_⟩
      · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 5) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simpa [evalNumTerm, updateEnv] using hs
      · rw [evalArith2_fTag _ _ 2 (.var 2) (.var 6) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simpa [evalNumTerm, updateEnv] using ha
      · rw [evalArith2_fPair]
        simp [evalNumTerm, updateEnv]
      · simp [evalNumTerm, updateEnv]
  · intro h e'
    rw [evalArith2_fTag _ _ 1 (.var 2) (.var 4) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
    simp [evalNumTerm, updateEnv]
    rw [h e']
    constructor
    · rintro ⟨e, a, hs, ha, rfl⟩
      refine ⟨e, ?_, a, ?_, cantorPair e a, ?_, ?_⟩
      · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 5) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simpa [evalNumTerm, updateEnv] using hs
      · rw [evalArith2_fTag _ _ 2 (.var 2) (.var 6) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simpa [evalNumTerm, updateEnv] using ha
      · rw [evalArith2_fPair]
        simp [evalNumTerm, updateEnv]
      · simp [evalNumTerm, updateEnv]
    · rintro ⟨e, hs, a, ha, p, hp, heq⟩
      rw [evalArith2_fTag _ _ 1 (.var 0) (.var 5) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hs
      rw [evalArith2_fTag _ _ 2 (.var 2) (.var 6) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ha
      rw [evalArith2_fPair] at hp
      simp [evalNumTerm, updateEnv] at hs ha hp heq
      exact ⟨e, a, hs, ha, by rw [heq, hp]⟩

-- clause2Clean uses variables 0=u, 1=k, 2=u', 3=uPrev, 4/5 inside clause2A/I, 6=k₀, 7=pPrev
def clause2Clean (φLeaf : Arith0Form) : Arith2Form :=
  fAll 0 (fAll 1 (fAll 2
    (fImp (.ex 3 (.and (fPair (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.succ (.var 3)))))
      (.and
        (fIff (fAct (.var 2))
          (.and (fAct (.var 0)) (.ex 4 (.and (fS (.var 0) (.var 4)) (.not (fEval0 φLeaf 4))))))
        (fImp (fAct (.var 2))
          (.and
            (fImp (.eq (.var 1) .zero) (.and (clause2A 0 2 3) (clause2I 0 2 3)))
            (.and
              (fAll 6 (fImp (.eq (.var 1) (.succ (.var 6)))
                (fAll 3 (fImp (.ex 7 (.and (fPair (.var 0) (.var 6) (.var 7)) (.eq (.var 3) (.succ (.var 7)))))
                  (.and (clause2A 3 2 4) (clause2I 3 2 4))))))
              clause2S)))))))

theorem eval_clause2Clean (X : Nat → Prop) (env : Nat → Nat) (φLeaf : Arith0Form)
    (hOnlyL : OnlyVar0 φLeaf) :
    evalArith2 X env (clause2Clean φLeaf) ↔
      ∀ u k,
        let u' := cantorPair u k + 1
        (X (6 * cantorPair u' 0 + 0) ↔
          X (6 * cantorPair u 0 + 0) ∧ ∃ e, X (6 * cantorPair u e + 1) ∧ ¬ evalArith0 (fun _ => e) φLeaf) ∧
        (X (6 * cantorPair u' 0 + 0) →
          (k = 0 →
            (∃ a, X (6 * cantorPair u' a + 2) ∧ X (6 * cantorPair u a + 3) ∧
              (∀ m, m < a → ¬ X (6 * cantorPair u m + 3)) ∧
              (∀ a', X (6 * cantorPair u' a' + 2) → a' = a)) ∧
            (∀ n, X (6 * cantorPair u' n + 3) ↔
              ∃ a, X (6 * cantorPair u' a + 2) ∧ X (6 * cantorPair u n + 3) ∧ a < n)) ∧
          (∀ k₀, k = k₀ + 1 →
            let uPrev := cantorPair u k₀ + 1
            (∃ a, X (6 * cantorPair u' a + 2) ∧ X (6 * cantorPair uPrev a + 4) ∧
              (∀ m, m < a → ¬ X (6 * cantorPair uPrev m + 4)) ∧
              (∀ a', X (6 * cantorPair u' a' + 2) → a' = a)) ∧
            (∀ n, X (6 * cantorPair u' n + 3) ↔
              ∃ a, X (6 * cantorPair u' a + 2) ∧ X (6 * cantorPair uPrev n + 4) ∧ a < n)) ∧
          (∀ e', X (6 * cantorPair u' e' + 1) ↔
            ∃ e a, X (6 * cantorPair u e + 1) ∧ X (6 * cantorPair u' a + 2) ∧ e' = cantorPair e a + 1)) := by
  simp only [clause2Clean, evalArith2, evalArith2_fAll, evalArith2_fImp, evalArith2_fIff, fAct, fS]
  constructor
  · intro h u k
    have h0 := h u k (cantorPair u k + 1)
    have hr := h0 ⟨cantorPair u k, by rw [evalArith2_fPair]; simp [evalNumTerm, updateEnv]⟩
    refine ⟨?_, ?_⟩
    · have ha := hr.1
      rw [evalArith2_fTag _ _ 0 (.var 2) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
          evalArith2_fTag _ _ 0 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ha
      simp [evalNumTerm, updateEnv, -Nat.add_zero] at ha
      rw [ha]
      constructor
      · rintro ⟨hu0, e, he1, he2⟩
        refine ⟨hu0, e, ?_, ?_⟩
        · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 4) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at he1
          simpa [evalNumTerm, updateEnv] using he1
        · rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 4 (by omega)] at he2
          simpa [updateEnv] using he2
      · rintro ⟨hu0, e, he1, he2⟩
        refine ⟨hu0, e, ?_, ?_⟩
        · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 4) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
          simpa [evalNumTerm, updateEnv] using he1
        · rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 4 (by omega)]
          simpa [updateEnv] using he2
    · intro hact
      have hact' : evalArith2 X (updateEnv (updateEnv (updateEnv env 0 u) 1 k) 2 (cantorPair u k + 1))
          (fTag 0 (.var 2) .zero) := by
        rw [evalArith2_fTag _ _ 0 (.var 2) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simpa [evalNumTerm, updateEnv] using hact
      have hr2 := hr.2 hact'
      refine ⟨?_, ?_, ?_⟩
      · intro hk0
        have hz := hr2.1 (by simp [evalNumTerm, updateEnv, hk0])
        have hA := (eval_clause2A X _ 0 2 3 (by omega) (by omega)).mp hz.1
        have hI := (eval_clause2I X _ 0 2 3 (by omega) (by omega)).mp hz.2
        simpa [updateEnv] using And.intro hA hI
      · intro k₀ hksucc
        have hs := hr2.2.1 k₀ (by simp [evalNumTerm, updateEnv, hksucc]) (cantorPair u k₀ + 1)
          ⟨cantorPair u k₀, by rw [evalArith2_fPair]; simp [evalNumTerm, updateEnv]⟩
        have hA := hs.1
        have hI := hs.2
        rw [eval_clause2A _ _ 3 2 4 (by omega) (by omega)] at hA
        rw [eval_clause2I _ _ 3 2 4 (by omega) (by omega)] at hI
        simpa [updateEnv] using And.intro hA hI
      · have hS := (eval_clause2S X _).mp hr2.2.2
        simpa [updateEnv] using hS
  · intro h u k u' ⟨p, hp⟩
    rw [evalArith2_fPair] at hp
    simp [evalNumTerm, updateEnv] at hp
    obtain ⟨hp, rfl⟩ := hp
    rw [hp]
    obtain ⟨hact_iff, hrest⟩ := h u k
    refine ⟨?_, ?_⟩
    · rw [evalArith2_fTag _ _ 0 (.var 2) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
          evalArith2_fTag _ _ 0 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simp [evalNumTerm, updateEnv, -Nat.add_zero]
      rw [hact_iff]
      constructor
      · rintro ⟨hu0, e, he1, he2⟩
        refine ⟨hu0, e, ?_, ?_⟩
        · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 4) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
          simpa [evalNumTerm, updateEnv] using he1
        · rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 4 (by omega)]
          simpa [updateEnv] using he2
      · rintro ⟨hu0, e, he1, he2⟩
        refine ⟨hu0, e, ?_, ?_⟩
        · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 4) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at he1
          simpa [evalNumTerm, updateEnv] using he1
        · rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 4 (by omega)] at he2
          simpa [updateEnv] using he2
    · intro hact'
      rw [evalArith2_fTag _ _ 0 (.var 2) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hact'
      simp only [evalNumTerm, updateEnv, ite_true] at hact'
      obtain ⟨hk0, hksucc, hS⟩ := hrest hact'
      refine ⟨?_, ?_, ?_⟩
      · intro hkeq
        simp [evalNumTerm, updateEnv] at hkeq
        obtain ⟨hA, hI⟩ := hk0 hkeq
        refine ⟨(eval_clause2A X _ 0 2 3 (by omega) (by omega)).mpr (by simpa [updateEnv] using hA),
                (eval_clause2I X _ 0 2 3 (by omega) (by omega)).mpr (by simpa [updateEnv] using hI)⟩
      · intro k₀ hkeq uPrev ⟨pPrev, hpPrev⟩
        rw [evalArith2_fPair] at hpPrev
        simp [evalNumTerm, updateEnv] at hkeq hpPrev
        obtain ⟨hpPrev, rfl⟩ := hpPrev
        rw [hpPrev]
        obtain ⟨hA, hI⟩ := hksucc k₀ hkeq
        refine ⟨(eval_clause2A X _ 3 2 4 (by omega) (by omega)).mpr (by simpa [updateEnv] using hA),
                (eval_clause2I X _ 3 2 4 (by omega) (by omega)).mpr (by simpa [updateEnv] using hI)⟩
      · exact (eval_clause2S X _).mpr (by simpa [updateEnv] using hS)

def clause3 (φLeaf φColor : Arith0Form) : Arith2Form :=
  fAll 0 (fImp (fAct (.var 0))
    (.ex 1 (.and (fS (.var 0) (.var 1))
      (.and
        (fImp (fEval0 φLeaf 1)
          (.and
            (fIff (fC (.var 0)) (fEval0 φColor 1))
            (fAll 2 (fIff (fO (.var 0) (.var 2)) (fI (.var 0) (.var 2))))))
        (fImp (.not (fEval0 φLeaf 1))
          (.and
            (fIff (fC (.var 0))
              (fAll 2 (.ex 3 (.and (fLe (.var 2) (.var 3))
                (.ex 4 (.and (.ex 5 (.and (fPair (.var 0) (.var 3) (.var 5)) (.eq (.var 4) (.succ (.var 5)))))
                  (fC (.var 4))))))))
            (fAll 2 (fIff (fO (.var 0) (.var 2))
              (.ex 3 (.ex 4 (.and (.ex 5 (.and (fPair (.var 0) (.var 3) (.var 5)) (.eq (.var 4) (.succ (.var 5)))))
                (.and (fA (.var 4) (.var 2)) (fIff (fC (.var 4)) (fC (.var 0)))))))))))))))

theorem eval_clause3 (X : Nat → Prop) (env : Nat → Nat) (φLeaf φColor : Arith0Form)
    (hOnlyL : OnlyVar0 φLeaf) (hOnlyC : OnlyVar0 φColor) :
    evalArith2 X env (clause3 φLeaf φColor) ↔
      ∀ u, X (6 * cantorPair u 0 + 0) →
        ∃ e, X (6 * cantorPair u e + 1) ∧
          (evalArith0 (fun _ => e) φLeaf →
            (X (6 * cantorPair u 0 + 5) ↔ evalArith0 (fun _ => e) φColor) ∧
            (∀ n, X (6 * cantorPair u n + 4) ↔ X (6 * cantorPair u n + 3))) ∧
          (¬ evalArith0 (fun _ => e) φLeaf →
            (X (6 * cantorPair u 0 + 5) ↔ ∀ M, ∃ k, M ≤ k ∧ X (6 * cantorPair (cantorPair u k + 1) 0 + 5)) ∧
            (∀ n, X (6 * cantorPair u n + 4) ↔
              ∃ k, X (6 * cantorPair (cantorPair u k + 1) n + 2) ∧
                (X (6 * cantorPair (cantorPair u k + 1) 0 + 5) ↔ X (6 * cantorPair u 0 + 5)))) := by
  simp only [clause3, evalArith2, evalArith2_fAll, evalArith2_fImp, evalArith2_fIff,
    evalArith2_fLe, fAct, fS, fC, fO, fI, fA]
  constructor
  · intro h u hact
    have hu := h u
    rw [evalArith2_fTag _ _ 0 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hu
    simp only [evalNumTerm, updateEnv, ite_true] at hu
    obtain ⟨e, he1, hleaf, hnon⟩ := hu hact
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at he1
      simpa [evalNumTerm, updateEnv] using he1
    · intro hL
      rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 1 (by omega)] at hleaf
      have hl' := hleaf (by simpa [updateEnv] using hL)
      constructor
      · have hc := hl'.1
        rw [evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
            evalArith2_fEval0 _ _ φColor hOnlyC 1 (by omega)] at hc
        simpa [evalNumTerm, updateEnv] using hc
      · intro n
        have ho := hl'.2 n
        rw [evalArith2_fTag _ _ 4 (.var 0) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
            evalArith2_fTag _ _ 3 (.var 0) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ho
        simpa [evalNumTerm, updateEnv] using ho
    · intro hnL
      rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 1 (by omega)] at hnon
      have hn' := hnon (by simpa [updateEnv] using hnL)
      constructor
      · have hc := hn'.1
        rw [evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hc
        simp [evalNumTerm, updateEnv] at hc
        rw [hc]
        constructor
        · intro hM M
          obtain ⟨k, hMk, u', ⟨p, hp⟩, hc'⟩ := hM M
          rw [evalArith2_fPair] at hp
          rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hc'
          simp [evalNumTerm, updateEnv] at hMk hp hc'
          refine ⟨k, hMk, ?_⟩
          rw [hp.2, hp.1] at hc'
          exact hc'
        · intro hM M
          obtain ⟨k, hMk, hck⟩ := hM M
          refine ⟨k, ?_, cantorPair u k + 1, ⟨cantorPair u k, ?_⟩, ?_⟩
          · simpa [evalNumTerm, updateEnv] using hMk
          · rw [evalArith2_fPair]; simp [evalNumTerm, updateEnv]
          · rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
            simpa [evalNumTerm, updateEnv] using hck
      · intro n
        have ho := hn'.2 n
        rw [evalArith2_fTag _ _ 4 (.var 0) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ho
        simp [evalNumTerm, updateEnv] at ho
        rw [ho]
        constructor
        · rintro ⟨k, u', ⟨p, hp⟩, ha, hiff⟩
          rw [evalArith2_fPair] at hp
          rw [evalArith2_fTag _ _ 2 (.var 4) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ha
          rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
              evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hiff
          simp [evalNumTerm, updateEnv] at hp ha hiff
          rw [hp.2, hp.1] at ha hiff
          exact ⟨k, ha, hiff⟩
        · rintro ⟨k, ha, hiff⟩
          refine ⟨k, cantorPair u k + 1, ⟨cantorPair u k, ?_⟩, ?_, ?_⟩
          · rw [evalArith2_fPair]; simp [evalNumTerm, updateEnv]
          · rw [evalArith2_fTag _ _ 2 (.var 4) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
            simpa [evalNumTerm, updateEnv] using ha
          · rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
                evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
            simpa [evalNumTerm, updateEnv] using hiff
  · intro h u hact'
    rw [evalArith2_fTag _ _ 0 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hact'
    simp only [evalNumTerm, updateEnv, ite_true] at hact'
    obtain ⟨e, he1, hleaf, hnon⟩ := h u hact'
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [evalArith2_fTag _ _ 1 (.var 0) (.var 1) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm, updateEnv] using he1
    · intro hL
      rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 1 (by omega)] at hL
      simp [updateEnv] at hL
      obtain ⟨hc, ho⟩ := hleaf hL
      constructor
      · rw [evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
            evalArith2_fEval0 _ _ φColor hOnlyC 1 (by omega)]
        simpa [evalNumTerm, updateEnv] using hc
      · intro n
        rw [evalArith2_fTag _ _ 4 (.var 0) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
            evalArith2_fTag _ _ 3 (.var 0) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simpa [evalNumTerm, updateEnv] using ho n
    · intro hnL
      rw [evalArith2_fEval0 _ _ φLeaf hOnlyL 1 (by omega)] at hnL
      simp [updateEnv] at hnL
      obtain ⟨hc, ho⟩ := hnon hnL
      constructor
      · rw [evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simp [evalNumTerm, updateEnv]
        rw [hc]
        constructor
        · intro hM M
          obtain ⟨k, hMk, hck⟩ := hM M
          refine ⟨k, ?_, cantorPair u k + 1, ⟨cantorPair u k, ?_⟩, ?_⟩
          · simpa [evalNumTerm, updateEnv] using hMk
          · rw [evalArith2_fPair]; simp [evalNumTerm, updateEnv]
          · rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
            simpa [evalNumTerm, updateEnv] using hck
        · intro hM M
          obtain ⟨k, hMk, u', ⟨p, hp⟩, hc'⟩ := hM M
          rw [evalArith2_fPair] at hp
          rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hc'
          simp [evalNumTerm, updateEnv] at hMk hp hc'
          refine ⟨k, hMk, ?_⟩
          rw [hp.2, hp.1] at hc'
          exact hc'
      · intro n
        rw [evalArith2_fTag _ _ 4 (.var 0) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
        simp [evalNumTerm, updateEnv]
        rw [ho n]
        constructor
        · rintro ⟨k, ha, hiff⟩
          refine ⟨k, cantorPair u k + 1, ⟨cantorPair u k, ?_⟩, ?_, ?_⟩
          · rw [evalArith2_fPair]; simp [evalNumTerm, updateEnv]
          · rw [evalArith2_fTag _ _ 2 (.var 4) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
            simpa [evalNumTerm, updateEnv] using ha
          · rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
                evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
            simpa [evalNumTerm, updateEnv] using hiff
        · rintro ⟨k, u', ⟨p, hp⟩, ha, hiff⟩
          rw [evalArith2_fPair] at hp
          rw [evalArith2_fTag _ _ 2 (.var 4) (.var 2) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at ha
          rw [evalArith2_fTag _ _ 5 (.var 4) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow]),
              evalArith2_fTag _ _ 5 (.var 0) .zero (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hiff
          simp [evalNumTerm, updateEnv] at hp ha hiff
          rw [hp.2, hp.1] at ha hiff
          exact ⟨k, ha, hiff⟩

def phiForm (φLeaf φColor : Arith0Form) : Arith2Form :=
  .and clause0a (.and clause0b (.and clause1 (.and (clause2Clean φLeaf) (clause3 φLeaf φColor))))

def idInf : InfSet where
  val i := i
  strictMono _ _ h := h

noncomputable def decodeNode (q : List Nat → NodeInfo) (uNat : Nat) : NodeInfo :=
  q (Classical.choose (encodeList_surj uNat))

theorem decodeNode_encodeList (q : List Nat → NodeInfo) (us : List Nat) :
    decodeNode q (encodeList us) = q us := by
  have h := Classical.choose_spec (encodeList_surj (encodeList us))
  rw [decodeNode]
  congr 1
  exact encodeList_inj h

theorem decodeNode_zero (q : List Nat → NodeInfo) : decodeNode q 0 = q [] := by
  rw [← encodeList_nil, decodeNode_encodeList]

noncomputable def decodeU (p : Nat) : Nat :=
  Classical.choose (cantorPair_surj p)

noncomputable def decodeArg (p : Nat) : Nat :=
  Classical.choose (Classical.choose_spec (cantorPair_surj p))

theorem decodeU_decodeArg (p : Nat) : cantorPair (decodeU p) (decodeArg p) = p :=
  Classical.choose_spec (Classical.choose_spec (cantorPair_surj p))

noncomputable def encodeX (q : List Nat → NodeInfo) (z : Nat) : Prop :=
  let tag := z % 6
  let p := z / 6
  let u := decodeU p
  let arg := decodeArg p
  let nd := decodeNode q u
  if tag = 0 then nd.act = true ∧ arg = 0
  else if tag = 1 then nd.act = true ∧ arg = encodeList nd.sList
  else if tag = 2 then nd.act = true ∧ u ≠ 0 ∧ arg = nd.aVal
  else if tag = 3 then nd.act = true ∧ nd.iSet arg
  else if tag = 4 then nd.act = true ∧ nd.oSet arg
  else nd.act = true ∧ nd.cBool = true ∧ arg = 0

theorem encodeX_tag (q : List Nat → NodeInfo) (u arg tag : Nat) (htag : tag < 6) :
    encodeX q (6 * cantorPair u arg + tag) ↔
      let nd := decodeNode q u
      if tag = 0 then nd.act = true ∧ arg = 0
      else if tag = 1 then nd.act = true ∧ arg = encodeList nd.sList
      else if tag = 2 then nd.act = true ∧ u ≠ 0 ∧ arg = nd.aVal
      else if tag = 3 then nd.act = true ∧ nd.iSet arg
      else if tag = 4 then nd.act = true ∧ nd.oSet arg
      else nd.act = true ∧ nd.cBool = true ∧ arg = 0 := by
  have hmod : (6 * cantorPair u arg + tag) % 6 = tag := by omega
  have hdiv : (6 * cantorPair u arg + tag) / 6 = cantorPair u arg := by omega
  have hpair := cantorPair_inj (decodeU_decodeArg (cantorPair u arg))
  simp only [encodeX, hmod, hdiv]
  rw [hpair.1, hpair.2]

theorem encodeX_tag0 (q : List Nat → NodeInfo) (u arg : Nat) :
    encodeX q (6 * cantorPair u arg + 0) ↔ (decodeNode q u).act = true ∧ arg = 0 := by
  rw [encodeX_tag q u arg 0 (by omega)]
  simp

theorem encodeX_tag1 (q : List Nat → NodeInfo) (u arg : Nat) :
    encodeX q (6 * cantorPair u arg + 1) ↔
      (decodeNode q u).act = true ∧ arg = encodeList (decodeNode q u).sList := by
  rw [encodeX_tag q u arg 1 (by omega)]
  simp

theorem encodeX_tag2 (q : List Nat → NodeInfo) (u arg : Nat) :
    encodeX q (6 * cantorPair u arg + 2) ↔
      (decodeNode q u).act = true ∧ u ≠ 0 ∧ arg = (decodeNode q u).aVal := by
  rw [encodeX_tag q u arg 2 (by omega)]
  simp

theorem encodeX_tag3 (q : List Nat → NodeInfo) (u arg : Nat) :
    encodeX q (6 * cantorPair u arg + 3) ↔ (decodeNode q u).act = true ∧ (decodeNode q u).iSet arg := by
  rw [encodeX_tag q u arg 3 (by omega)]
  simp

theorem encodeX_tag4 (q : List Nat → NodeInfo) (u arg : Nat) :
    encodeX q (6 * cantorPair u arg + 4) ↔ (decodeNode q u).act = true ∧ (decodeNode q u).oSet arg := by
  rw [encodeX_tag q u arg 4 (by omega)]
  simp

theorem encodeX_tag5 (q : List Nat → NodeInfo) (u arg : Nat) :
    encodeX q (6 * cantorPair u arg + 5) ↔
      (decodeNode q u).act = true ∧ (decodeNode q u).cBool = true ∧ arg = 0 := by
  rw [encodeX_tag q u arg 5 (by omega)]
  simp

theorem encodeX_eq_of_tags (X₀ X : Nat → Prop)
    (h0 : ∀ u arg, X (6 * cantorPair u arg + 0) ↔ X₀ (6 * cantorPair u arg + 0))
    (h1 : ∀ u arg, X (6 * cantorPair u arg + 1) ↔ X₀ (6 * cantorPair u arg + 1))
    (h2 : ∀ u arg, X (6 * cantorPair u arg + 2) ↔ X₀ (6 * cantorPair u arg + 2))
    (h3 : ∀ u arg, X (6 * cantorPair u arg + 3) ↔ X₀ (6 * cantorPair u arg + 3))
    (h4 : ∀ u arg, X (6 * cantorPair u arg + 4) ↔ X₀ (6 * cantorPair u arg + 4))
    (h5 : ∀ u arg, X (6 * cantorPair u arg + 5) ↔ X₀ (6 * cantorPair u arg + 5)) :
    ∀ z, X z ↔ X₀ z := by
  intro z
  obtain ⟨u, arg, hab⟩ := cantorPair_surj (z / 6)
  have hz : z = 6 * cantorPair u arg + z % 6 := by omega
  rw [hz]
  have hm : z % 6 < 6 := Nat.mod_lt z (by omega)
  match hmod : z % 6 with
  | 0 => exact h0 u arg
  | 1 => exact h1 u arg
  | 2 => exact h2 u arg
  | 3 => exact h3 u arg
  | 4 => exact h4 u arg
  | 5 => exact h5 u arg
  | _ + 6 => omega

theorem part3_arith_sound (φLeaf φColor : Arith0Form) (hOnlyL : OnlyVar0 φLeaf) (hOnlyC : OnlyVar0 φColor)
    (hCl : ClopenAt (arithCode φLeaf φColor) []) (env : Nat → Nat) :
    let code := arithCode φLeaf φColor
    let res := solveAt code [] (clopenAt_acc code hCl) hCl idInf 0
      (fun _ _ hi _ _ => by simp at hi) (fun _ _ hx => by simp at hx) (fun _ hj => by simp at hj)
    let X₀ := encodeX res.query
    evalArith2 X₀ env (phiForm φLeaf φColor) ∧
    (∀ X, evalArith2 X env (phiForm φLeaf φColor) → ∀ z, X z ↔ X₀ z) := by
  intro code res X₀
  have hLeaf_iff : ∀ s : List Nat, (∃ c, code s = some c) ↔ evalArith0 (fun _ => encodeList s) φLeaf := by
    intro s
    simp only [code, arithCode]
    by_cases hL : evalArith0 (fun _ => encodeList s) φLeaf
    · simp only [if_pos hL]
      exact ⟨fun _ => hL, fun _ => ⟨_, rfl⟩⟩
    · simp [hL]
  have hLeaf_true : ∀ s : List Nat, evalArith0 (fun _ => encodeList s) φLeaf →
      (code s = some true ↔ evalArith0 (fun _ => encodeList s) φColor) := by
    intro s hL
    simp only [code, arithCode, if_pos hL]
    by_cases hC : evalArith0 (fun _ => encodeList s) φColor
    · simp [hC]
    · simp [hC]
  have hNone_iff : ∀ s : List Nat, code s = none ↔ ¬ evalArith0 (fun _ => encodeList s) φLeaf := by
    intro s
    simp only [code, arithCode]
    by_cases hL : evalArith0 (fun _ => encodeList s) φLeaf
    · simp [hL]
    · simp [hL]
  have hX₀_phi : evalArith2 (encodeX res.query) env (phiForm φLeaf φColor) := by
    simp only [phiForm, evalArith2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_clause0a]
      constructor <;> intro u arg hx
      · rw [encodeX_tag0] at hx
        exact hx.2
      · rw [encodeX_tag5] at hx
        exact hx.2.2
    · rw [eval_clause0b]
      intro u hnot
      rw [encodeX_tag0] at hnot
      have hact : (decodeNode res.query u).act = false := by
        cases h : (decodeNode res.query u).act
        · rfl
        · exfalso; exact hnot ⟨h, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rw [encodeX_tag1] at he
        rw [hact] at he; cases he.1
      · intro a ha
        rw [encodeX_tag2] at ha
        rw [hact] at ha; cases ha.1
      · intro n hn
        rw [encodeX_tag3] at hn
        rw [hact] at hn; cases hn.1
      · intro n hn
        rw [encodeX_tag4] at hn
        rw [hact] at hn; cases hn.1
      · intro hc
        rw [encodeX_tag5] at hc
        rw [hact] at hc; cases hc.1
    · rw [eval_clause1]
      have h0 : decodeNode res.query 0 = res.query [] := decodeNode_zero res.query
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [encodeX_tag0, h0, res.q_nil]
        exact ⟨rfl, rfl⟩
      · intro e
        rw [encodeX_tag1, h0, res.q_nil]
        simp [encodeList_nil]
      · intro a
        rw [encodeX_tag2]
        simp
      · intro n
        rw [encodeX_tag3, h0, res.q_nil]
        exact ⟨rfl, ⟨n, rfl⟩⟩
    · rw [eval_clause2Clean _ _ φLeaf hOnlyL]
      intro uNat k
      obtain ⟨us, rfl⟩ := encodeList_surj uNat
      have hu' : decodeNode res.query (cantorPair (encodeList us) k + 1) = res.query (us ++ [k]) := by
        rw [← encodeList_snoc us k, decodeNode_encodeList]
      have hu : decodeNode res.query (encodeList us) = res.query us := decodeNode_encodeList res.query us
      by_cases hact : (res.query us).act = true
      · have hact_eq : encodeX res.query (6 * cantorPair (encodeList us) 0 + 0) := by
          rw [encodeX_tag _ _ 0 0 (by omega), hu]; simp [hact]
        have hS_uniq : ∀ e, encodeX res.query (6 * cantorPair (encodeList us) e + 1) ↔
            e = encodeList (res.query us).sList := by
          intro e
          rw [encodeX_tag _ _ e 1 (by omega), hu]
          simp [hact]
        by_cases hL : evalArith0 (fun _ => encodeList (res.query us).sList) φLeaf
        · obtain ⟨c, hc⟩ := (hLeaf_iff _).mpr hL
          obtain ⟨h_inact, _, _⟩ := res.q_leaf us hact ⟨c, hc⟩
          have hu'act : (res.query (us ++ [k])).act = false := h_inact k
          refine ⟨?_, ?_⟩
          · rw [encodeX_tag _ _ 0 0 (by omega), hu']
            simp only [hu'act, Bool.false_eq_true, false_and]
            constructor
            · rintro ⟨⟩
            · rintro ⟨_, e, he1, he2⟩
              rw [hS_uniq] at he1
              rw [he1] at he2
              exact he2 hL
          · intro hbad
            rw [encodeX_tag _ _ 0 0 (by omega), hu'] at hbad
            simp [hu'act] at hbad
        · have hnone : code (res.query us).sList = none := (hNone_iff _).mpr hL
          obtain ⟨hk_act, hk0, hksucc, hks, _, _⟩ := res.q_branch us hact hnone
          have hu'act : (res.query (us ++ [k])).act = true := hk_act k
          have hu'ne : cantorPair (encodeList us) k + 1 ≠ 0 := by omega
          refine ⟨?_, ?_⟩
          · rw [encodeX_tag _ _ 0 0 (by omega), hu']
            refine ⟨fun _ => ⟨hact_eq, encodeList (res.query us).sList, (hS_uniq _).mpr rfl, hL⟩,
              fun _ => ⟨hu'act, rfl⟩⟩
          · intro _
            refine ⟨?_, ?_, ?_⟩
            · rintro rfl
              obtain ⟨a₀, ha₀, hi0, hmin0, hi_iff⟩ := hk0
              refine ⟨⟨a₀, ?_, ?_, ?_, ?_⟩, ?_⟩
              · rw [encodeX_tag _ _ a₀ 2 (by omega), hu']; exact ⟨hu'act, hu'ne, ha₀.symm⟩
              · rw [encodeX_tag _ _ a₀ 3 (by omega), hu]; exact ⟨hact, hi0⟩
              · intro m hm hmI
                rw [encodeX_tag _ _ m 3 (by omega), hu] at hmI
                exact hmin0 m hm hmI.2
              · intro a' ha'
                rw [encodeX_tag _ _ a' 2 (by omega), hu'] at ha'
                exact ha'.2.2.trans ha₀
              · intro n
                rw [encodeX_tag _ _ n 3 (by omega), hu']
                simp only [hu'act, true_and]
                rw [hi_iff n]
                constructor
                · intro ⟨hnI, hlt⟩
                  refine ⟨a₀, ?_, ?_, hlt⟩
                  · rw [encodeX_tag _ _ a₀ 2 (by omega), hu']; exact ⟨hu'act, hu'ne, ha₀.symm⟩
                  · rw [encodeX_tag _ _ n 3 (by omega), hu]; exact ⟨hact, hnI⟩
                · rintro ⟨a, ha, hnI, hlt⟩
                  rw [encodeX_tag _ _ a 2 (by omega), hu'] at ha
                  rw [encodeX_tag _ _ n 3 (by omega), hu] at hnI
                  rw [ha.2.2, ha₀] at hlt
                  exact ⟨hnI.2, hlt⟩
            · intro k₀ hksucc_eq
              subst hksucc_eq
              obtain ⟨a₁, ha₁, ho1, hmin1, hi_iff⟩ := hksucc k₀
              have huprev : decodeNode res.query (cantorPair (encodeList us) k₀ + 1) = res.query (us ++ [k₀]) := by
                rw [← encodeList_snoc us k₀, decodeNode_encodeList]
              have hprev_act : (res.query (us ++ [k₀])).act = true := hk_act k₀
              refine ⟨⟨a₁, ?_, ?_, ?_, ?_⟩, ?_⟩
              · rw [encodeX_tag _ _ a₁ 2 (by omega), hu']; exact ⟨hu'act, hu'ne, ha₁.symm⟩
              · rw [encodeX_tag _ _ a₁ 4 (by omega), huprev]; exact ⟨hprev_act, ho1⟩
              · intro m hm hmO
                rw [encodeX_tag _ _ m 4 (by omega), huprev] at hmO
                exact hmin1 m hm hmO.2
              · intro a' ha'
                rw [encodeX_tag _ _ a' 2 (by omega), hu'] at ha'
                exact ha'.2.2.trans ha₁
              · intro n
                rw [encodeX_tag _ _ n 3 (by omega), hu']
                simp only [hu'act, true_and]
                rw [hi_iff n]
                constructor
                · intro ⟨hnO, hlt⟩
                  refine ⟨a₁, ?_, ?_, hlt⟩
                  · rw [encodeX_tag _ _ a₁ 2 (by omega), hu']; exact ⟨hu'act, hu'ne, ha₁.symm⟩
                  · rw [encodeX_tag _ _ n 4 (by omega), huprev]; exact ⟨hprev_act, hnO⟩
                · rintro ⟨a, ha, hnO, hlt⟩
                  rw [encodeX_tag _ _ a 2 (by omega), hu'] at ha
                  rw [encodeX_tag _ _ n 4 (by omega), huprev] at hnO
                  rw [ha.2.2, ha₁] at hlt
                  exact ⟨hnO.2, hlt⟩
            · intro e'
              rw [encodeX_tag1, hu']
              simp only [hu'act, true_and]
              constructor
              · intro he'
                refine ⟨encodeList (res.query us).sList, (res.query (us ++ [k])).aVal, ?_, ?_, ?_⟩
                · rw [hS_uniq]
                · rw [encodeX_tag _ _ _ 2 (by omega), hu']; simp [hu'act]
                · rw [he', hks k, encodeList_snoc]
              · rintro ⟨e, a, he, ha, rfl⟩
                rw [hS_uniq] at he
                rw [encodeX_tag _ _ a 2 (by omega), hu'] at ha
                simp [hu'act] at ha
                rw [he, ha, ← encodeList_snoc, ← hks k]
      · have hact_false : (res.query us).act = false := by
          cases h : (res.query us).act <;> simp_all
        obtain ⟨_, hinact_k⟩ := res.q_inact us hact_false
        have hu'act : (res.query (us ++ [k])).act = false := hinact_k k
        refine ⟨?_, ?_⟩
        · rw [encodeX_tag _ _ 0 0 (by omega), hu', encodeX_tag _ _ 0 0 (by omega), hu]
          simp [hu'act, hact_false]
        · intro hbad
          rw [encodeX_tag _ _ 0 0 (by omega), hu'] at hbad
          simp [hu'act] at hbad
    · rw [eval_clause3 _ _ φLeaf φColor hOnlyL hOnlyC]
      intro uNat hactX
      obtain ⟨us, rfl⟩ := encodeList_surj uNat
      have hu : decodeNode res.query (encodeList us) = res.query us := decodeNode_encodeList res.query us
      rw [encodeX_tag _ _ 0 0 (by omega), hu] at hactX
      have hact := hactX.1
      refine ⟨encodeList (res.query us).sList, ?_, ?_, ?_⟩
      · rw [encodeX_tag _ _ _ 1 (by omega), hu]; exact ⟨hact, rfl⟩
      · intro hL
        obtain ⟨c, hc⟩ := (hLeaf_iff _).mpr hL
        obtain ⟨_, ho_iff, hc_iff⟩ := res.q_leaf us hact ⟨c, hc⟩
        constructor
        · rw [encodeX_tag _ _ 0 5 (by omega), hu]
          simp [hact, hc_iff, hLeaf_true _ hL]
        · intro n
          rw [encodeX_tag _ _ n 4 (by omega), encodeX_tag _ _ n 3 (by omega), hu]
          simp [hact, ho_iff n]
      · intro hnL
        have hnone : code (res.query us).sList = none := (hNone_iff _).mpr hnL
        obtain ⟨hk_act, _, _, _, hc_iff, ho_iff⟩ := res.q_branch us hact hnone
        constructor
        · rw [encodeX_tag _ _ 0 5 (by omega), hu]
          simp [hact, hc_iff]
          constructor <;> intro hM M
          · obtain ⟨k, hMk, hck⟩ := hM M
            have huk : decodeNode res.query (cantorPair (encodeList us) k + 1) = res.query (us ++ [k]) := by
              rw [← encodeList_snoc us k, decodeNode_encodeList]
            refine ⟨k, hMk, ?_⟩
            rw [encodeX_tag _ _ 0 5 (by omega), huk]
            exact ⟨hk_act k, hck, rfl⟩
          · obtain ⟨k, hMk, hck⟩ := hM M
            have huk : decodeNode res.query (cantorPair (encodeList us) k + 1) = res.query (us ++ [k]) := by
              rw [← encodeList_snoc us k, decodeNode_encodeList]
            rw [encodeX_tag _ _ 0 5 (by omega), huk] at hck
            exact ⟨k, hMk, hck.2.1⟩
        · intro n
          rw [encodeX_tag _ _ n 4 (by omega), hu]
          simp [hact, ho_iff n]
          constructor
          · rintro ⟨k, hce, rfl⟩
            have huk : decodeNode res.query (cantorPair (encodeList us) k + 1) = res.query (us ++ [k]) := by
              rw [← encodeList_snoc us k, decodeNode_encodeList]
            refine ⟨k, ?_, ?_⟩
            · rw [encodeX_tag _ _ _ 2 (by omega), huk]
              refine ⟨hk_act k, by omega, rfl⟩
            · rw [encodeX_tag _ _ 0 5 (by omega), encodeX_tag _ _ 0 5 (by omega), huk, hu]
              simp [hk_act k, hact, hce]
          · rintro ⟨k, ha, hiff⟩
            have huk : decodeNode res.query (cantorPair (encodeList us) k + 1) = res.query (us ++ [k]) := by
              rw [← encodeList_snoc us k, decodeNode_encodeList]
            rw [encodeX_tag _ _ n 2 (by omega), huk] at ha
            rw [encodeX_tag _ _ 0 5 (by omega), encodeX_tag _ _ 0 5 (by omega), huk, hu] at hiff
            simp [hk_act k, hact] at hiff
            have hce : (res.query (us ++ [k])).cBool = (res.query us).cBool := by
              cases h1 : (res.query (us ++ [k])).cBool <;> cases h2 : (res.query us).cBool <;> simp_all
            exact ⟨k, hce, ha.2.2⟩
  -- Uniqueness of X satisfying phiForm
  refine ⟨hX₀_phi, ?_⟩
  intro X hX
  dsimp only [X₀]
  simp only [phiForm, evalArith2] at hX
  obtain ⟨h0aX, h0bX, h1X, h2X, h3X⟩ := hX
  rw [eval_clause0a] at h0aX
  rw [eval_clause0b] at h0bX
  rw [eval_clause1] at h1X
  rw [eval_clause2Clean _ _ φLeaf hOnlyL] at h2X
  rw [eval_clause3 _ _ φLeaf φColor hOnlyL hOnlyC] at h3X
  simp only [phiForm, evalArith2] at hX₀_phi
  obtain ⟨h0a0, h0b0, h10, h20, h30⟩ := hX₀_phi
  rw [eval_clause0a] at h0a0
  rw [eval_clause0b] at h0b0
  rw [eval_clause1] at h10
  rw [eval_clause2Clean _ _ φLeaf hOnlyL] at h20
  rw [eval_clause3 _ _ φLeaf φColor hOnlyL hOnlyC] at h30
  -- Helper: if act is false on v, then act is false on v ++ w and X/encodeX res.query agree on all 6 tags at v ++ w
  have hInact_both : ∀ (v : List Nat),
      ¬ X (6 * cantorPair (encodeList v) 0 + 0) →
      ¬ encodeX res.query (6 * cantorPair (encodeList v) 0 + 0) →
      ∀ (w : List Nat),
        ¬ X (6 * cantorPair (encodeList (v ++ w)) 0 + 0) ∧
        ¬ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) 0 + 0) := by
    intro v hvX hv0 w
    induction w using list_reverse_rec with
    | hnil => rw [List.append_nil]; exact ⟨hvX, hv0⟩
    | hsnoc w k ih =>
      rw [← List.append_assoc, encodeList_snoc]
      constructor
      · intro h
        have hact := (h2X (encodeList (v ++ w)) k).1.mp h
        exact ih.1 hact.1
      · intro h
        have hact := (h20 (encodeList (v ++ w)) k).1.mp h
        exact ih.2 hact.1
  have hInact_desc : ∀ (v : List Nat),
      ¬ X (6 * cantorPair (encodeList v) 0 + 0) →
      ¬ encodeX res.query (6 * cantorPair (encodeList v) 0 + 0) →
      ∀ (w : List Nat),
        (∀ arg, X (6 * cantorPair (encodeList (v ++ w)) arg + 0) ↔ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) arg + 0)) ∧
        (∀ arg, X (6 * cantorPair (encodeList (v ++ w)) arg + 1) ↔ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) arg + 1)) ∧
        (∀ arg, X (6 * cantorPair (encodeList (v ++ w)) arg + 2) ↔ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) arg + 2)) ∧
        (∀ arg, X (6 * cantorPair (encodeList (v ++ w)) arg + 3) ↔ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) arg + 3)) ∧
        (∀ arg, X (6 * cantorPair (encodeList (v ++ w)) arg + 4) ↔ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) arg + 4)) ∧
        (∀ arg, X (6 * cantorPair (encodeList (v ++ w)) arg + 5) ↔ encodeX res.query (6 * cantorPair (encodeList (v ++ w)) arg + 5)) := by
    intro v hvX hv0 w
    obtain ⟨hnX, hn0⟩ := hInact_both v hvX hv0 w
    have bX := h0bX (encodeList (v ++ w)) hnX
    have b0 := h0b0 (encodeList (v ++ w)) hn0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro arg
      constructor <;> intro h
      · have := h0aX.1 (encodeList (v ++ w)) arg h; subst this; exact absurd h hnX
      · have := h0a0.1 (encodeList (v ++ w)) arg h; subst this; exact absurd h hn0
    · intro arg; exact ⟨fun h => absurd h (bX.1 arg), fun h => absurd h (b0.1 arg)⟩
    · intro arg; exact ⟨fun h => absurd h (bX.2.1 arg), fun h => absurd h (b0.2.1 arg)⟩
    · intro arg; exact ⟨fun h => absurd h (bX.2.2.1 arg), fun h => absurd h (b0.2.2.1 arg)⟩
    · intro arg; exact ⟨fun h => absurd h (bX.2.2.2.1 arg), fun h => absurd h (b0.2.2.2.1 arg)⟩
    · intro arg
      constructor <;> intro h
      · have := h0aX.2 (encodeList (v ++ w)) arg h; subst this; exact absurd h bX.2.2.2.2
      · have := h0a0.2 (encodeList (v ++ w)) arg h; subst this; exact absurd h b0.2.2.2.2
  have hMain : ∀ {s : List Nat}, ClopenAt code s →
      ∀ (u : List Nat),
        (res.query u).act = true →
        (res.query u).sList = s →
        encodeX res.query (6 * cantorPair (encodeList u) 0 + 0) →
        (∀ arg, X (6 * cantorPair (encodeList u) arg + 0) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 0)) →
        (∀ arg, X (6 * cantorPair (encodeList u) arg + 1) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 1)) →
        (∀ arg, X (6 * cantorPair (encodeList u) arg + 2) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 2)) →
        (∀ arg, X (6 * cantorPair (encodeList u) arg + 3) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 3)) →
        ∀ (w : List Nat),
          (∀ arg, X (6 * cantorPair (encodeList (u ++ w)) arg + 0) ↔ encodeX res.query (6 * cantorPair (encodeList (u ++ w)) arg + 0)) ∧
          (∀ arg, X (6 * cantorPair (encodeList (u ++ w)) arg + 1) ↔ encodeX res.query (6 * cantorPair (encodeList (u ++ w)) arg + 1)) ∧
          (∀ arg, X (6 * cantorPair (encodeList (u ++ w)) arg + 2) ↔ encodeX res.query (6 * cantorPair (encodeList (u ++ w)) arg + 2)) ∧
          (∀ arg, X (6 * cantorPair (encodeList (u ++ w)) arg + 3) ↔ encodeX res.query (6 * cantorPair (encodeList (u ++ w)) arg + 3)) ∧
          (∀ arg, X (6 * cantorPair (encodeList (u ++ w)) arg + 4) ↔ encodeX res.query (6 * cantorPair (encodeList (u ++ w)) arg + 4)) ∧
          (∀ arg, X (6 * cantorPair (encodeList (u ++ w)) arg + 5) ↔ encodeX res.query (6 * cantorPair (encodeList (u ++ w)) arg + 5)) := by
    intro s hCls
    induction hCls with
    | leaf s c hcs =>
      intro u huact hus hact0 h0 h1 h2 h3 w
      have hactX : X (6 * cantorPair (encodeList u) 0 + 0) := (h0 0).mpr hact0
      have hL : evalArith0 (fun _ => encodeList s) φLeaf := (hLeaf_iff s).mp ⟨c, hcs⟩
      have hS0 : encodeX res.query (6 * cantorPair (encodeList u) (encodeList s) + 1) := by
        rw [encodeX_tag1, decodeNode_encodeList]
        exact ⟨huact, by rw [hus]⟩
      have hSX : X (6 * cantorPair (encodeList u) (encodeList s) + 1) := (h1 _).mpr hS0
      have hc3X := h3X (encodeList u) hactX
      have hc30 := h30 (encodeList u) hact0
      obtain ⟨eX, heX1, hleafX, _⟩ := hc3X
      obtain ⟨e0, he01, hleaf0, _⟩ := hc30
      have heX_eq : eX = encodeList s := by
        have h0' := (h1 eX).mp heX1
        rw [encodeX_tag1, decodeNode_encodeList] at h0'
        rw [← hus, h0'.2]
      have he0_eq : e0 = encodeList s := by
        rw [encodeX_tag1, decodeNode_encodeList] at he01
        rw [← hus, he01.2]
      subst heX_eq
      subst he0_eq
      have h4_u : ∀ arg, X (6 * cantorPair (encodeList u) arg + 4) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 4) := by
        intro arg
        rw [(hleafX hL).2 arg, (hleaf0 hL).2 arg]
        exact h3 arg
      have h5_u : ∀ arg, X (6 * cantorPair (encodeList u) arg + 5) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 5) := by
        intro arg
        constructor <;> intro h
        · have harg := h0aX.2 (encodeList u) arg h
          subst harg
          have hC := (hleafX hL).1.mp h
          exact (hleaf0 hL).1.mpr hC
        · have harg := h0a0.2 (encodeList u) arg h
          subst harg
          have hC := (hleaf0 hL).1.mp h
          exact (hleafX hL).1.mpr hC
      cases w with
      | nil =>
        rw [List.append_nil]
        exact ⟨h0, h1, h2, h3, h4_u, h5_u⟩
      | cons k w' =>
        have hnX : ¬ X (6 * cantorPair (encodeList (u ++ [k])) 0 + 0) := by
          intro h
          rw [encodeList_snoc] at h
          obtain ⟨_, e, he1, hnL⟩ := (h2X (encodeList u) k).1.mp h
          have h0' := (h1 e).mp he1
          rw [encodeX_tag1, decodeNode_encodeList] at h0'
          rw [h0'.2, hus] at hnL
          exact hnL hL
        have hn0 : ¬ encodeX res.query (6 * cantorPair (encodeList (u ++ [k])) 0 + 0) := by
          intro h
          rw [encodeList_snoc] at h
          obtain ⟨_, e, he1, hnL⟩ := (h20 (encodeList u) k).1.mp h
          rw [encodeX_tag1, decodeNode_encodeList] at he1
          rw [he1.2, hus] at hnL
          exact hnL hL
        have hd := hInact_desc (u ++ [k]) hnX hn0 w'
        have happ : u ++ k :: w' = (u ++ [k]) ++ w' := by simp
        rw [happ]
        exact hd
    | branch s hnone hchild ih =>
      intro u huact hus hact0 h0 h1 h2 h3 w
      have hactX : X (6 * cantorPair (encodeList u) 0 + 0) := (h0 0).mpr hact0
      have hnL : ¬ evalArith0 (fun _ => encodeList s) φLeaf := (hNone_iff s).mp hnone
      have hk_all : ∀ (k : Nat) (w' : List Nat),
          (∀ arg, X (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 0) ↔ encodeX res.query (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 0)) ∧
          (∀ arg, X (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 1) ↔ encodeX res.query (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 1)) ∧
          (∀ arg, X (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 2) ↔ encodeX res.query (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 2)) ∧
          (∀ arg, X (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 3) ↔ encodeX res.query (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 3)) ∧
          (∀ arg, X (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 4) ↔ encodeX res.query (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 4)) ∧
          (∀ arg, X (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 5) ↔ encodeX res.query (6 * cantorPair (encodeList ((u ++ [k]) ++ w')) arg + 5)) := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ihk =>
          have hbr := res.q_branch u huact (by rw [hus]; exact hnone)
          have huk_act : (res.query (u ++ [k])).act = true := hbr.1 k
          have huk_s : (res.query (u ++ [k])).sList = s ++ [(res.query (u ++ [k])).aVal] := by
            rw [hbr.2.2.2.1 k, hus]
          have huk_st : StrictIncList (s ++ [(res.query (u ++ [k])).aVal]) := by
            rw [← huk_s]
            exact (res.q_act_clopen (u ++ [k]) huk_act).2.1
          have huk_ab : AboveList s (res.query (u ++ [k])).aVal := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
            have hi' : i < (s ++ [(res.query (u ++ [k])).aVal]).length := by
              rw [List.length_append, List.length_singleton]; omega
            have hs_len : s.length < (s ++ [(res.query (u ++ [k])).aVal]).length := by
              rw [List.length_append, List.length_singleton]; omega
            have hlt := huk_st i s.length hi' hs_len hi
            rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_refl _)] at hlt
            simpa using hlt
          have hS0_u : encodeX res.query (6 * cantorPair (encodeList u) (encodeList s) + 1) := by
            rw [encodeX_tag1, decodeNode_encodeList]
            exact ⟨huact, by rw [hus]⟩
          have hSX_u : X (6 * cantorPair (encodeList u) (encodeList s) + 1) := (h1 _).mpr hS0_u
          have h2Xk := h2X (encodeList u) k
          have h20k := h20 (encodeList u) k
          have hact0_k : encodeX res.query (6 * cantorPair (encodeList (u ++ [k])) 0 + 0) := by
            rw [encodeList_snoc]
            exact h20k.1.mpr ⟨hact0, encodeList s, hS0_u, hnL⟩
          have hactX_k : X (6 * cantorPair (encodeList (u ++ [k])) 0 + 0) := by
            rw [encodeList_snoc]
            exact h2Xk.1.mpr ⟨hactX, encodeList s, hSX_u, hnL⟩
          have h0_k : ∀ arg, X (6 * cantorPair (encodeList (u ++ [k])) arg + 0) ↔
              encodeX res.query (6 * cantorPair (encodeList (u ++ [k])) arg + 0) := by
            intro arg
            constructor <;> intro h
            · have ha := h0aX.1 _ arg h; subst ha; exact hact0_k
            · have ha := h0a0.1 _ arg h; subst ha; exact hactX_k
          have h2_3_k : (∀ arg, X (6 * cantorPair (encodeList (u ++ [k])) arg + 2) ↔
                encodeX res.query (6 * cantorPair (encodeList (u ++ [k])) arg + 2)) ∧
              (∀ arg, X (6 * cantorPair (encodeList (u ++ [k])) arg + 3) ↔
                encodeX res.query (6 * cantorPair (encodeList (u ++ [k])) arg + 3)) := by
            cases k with
            | zero =>
              have hX0 := (h2Xk.2 (by rw [← encodeList_snoc]; exact hactX_k)).1 rfl
              have h00 := (h20k.2 (by rw [← encodeList_snoc]; exact hact0_k)).1 rfl
              obtain ⟨aX, haX2, haX3, hminX, huniqX⟩ := hX0.1
              obtain ⟨a0, ha02, ha03, hmin0, huniq0⟩ := h00.1
              have ha_eq : aX = a0 := by
                have haX3' : encodeX res.query (6 * cantorPair (encodeList u) aX + 3) := (h3 aX).mp haX3
                have ha03' : X (6 * cantorPair (encodeList u) a0 + 3) := (h3 a0).mpr ha03
                by_cases hlt1 : aX < a0
                · exact absurd haX3' (hmin0 aX hlt1)
                · by_cases hlt2 : a0 < aX
                  · exact absurd ha03' (hminX a0 hlt2)
                  · omega
              constructor
              · intro arg
                rw [encodeList_snoc]
                constructor <;> intro h
                · rw [huniqX arg h, ha_eq]; exact ha02
                · rw [huniq0 arg h, ← ha_eq]; exact haX2
              · intro arg
                rw [encodeList_snoc, hX0.2 arg, h00.2 arg]
                constructor <;> rintro ⟨a, ha, hI, hlt⟩
                · have heq : a = a0 := (huniqX a ha).trans ha_eq
                  exact ⟨a0, ha02, (h3 arg).mp hI, heq ▸ hlt⟩
                · have heq : a = a0 := huniq0 a ha
                  exact ⟨aX, haX2, (h3 arg).mpr hI, ha_eq.symm ▸ heq ▸ hlt⟩
            | succ k₀ =>
              have hprev := ihk k₀ (Nat.lt_succ_self k₀) []
              rw [List.append_nil] at hprev
              have hX0 := (h2Xk.2 (by rw [← encodeList_snoc]; exact hactX_k)).2.1 k₀ rfl
              have h00 := (h20k.2 (by rw [← encodeList_snoc]; exact hact0_k)).2.1 k₀ rfl
              obtain ⟨aX, haX2, haX4, hminX, huniqX⟩ := hX0.1
              obtain ⟨a0, ha02, ha04, hmin0, huniq0⟩ := h00.1
              rw [← encodeList_snoc] at haX4 hminX ha04 hmin0
              have ha_eq : aX = a0 := by
                have haX4' : encodeX res.query (6 * cantorPair (encodeList (u ++ [k₀])) aX + 4) := (hprev.2.2.2.2.1 aX).mp haX4
                have ha04' : X (6 * cantorPair (encodeList (u ++ [k₀])) a0 + 4) := (hprev.2.2.2.2.1 a0).mpr ha04
                by_cases hlt1 : aX < a0
                · exact absurd haX4' (hmin0 aX hlt1)
                · by_cases hlt2 : a0 < aX
                  · exact absurd ha04' (hminX a0 hlt2)
                  · omega
              constructor
              · intro arg
                rw [encodeList_snoc]
                constructor <;> intro h
                · rw [huniqX arg h, ha_eq]; exact ha02
                · rw [huniq0 arg h, ← ha_eq]; exact haX2
              · intro arg
                rw [encodeList_snoc, hX0.2 arg, h00.2 arg]
                constructor <;> rintro ⟨a, ha, hO, hlt⟩
                · have heq : a = a0 := (huniqX a ha).trans ha_eq
                  rw [encodeList_snoc] at hprev
                  exact ⟨a0, ha02, (hprev.2.2.2.2.1 arg).mp hO, heq ▸ hlt⟩
                · have heq : a = a0 := huniq0 a ha
                  rw [encodeList_snoc] at hprev
                  exact ⟨aX, haX2, (hprev.2.2.2.2.1 arg).mpr hO, ha_eq.symm ▸ heq ▸ hlt⟩
          have h1_k : ∀ arg, X (6 * cantorPair (encodeList (u ++ [k])) arg + 1) ↔
              encodeX res.query (6 * cantorPair (encodeList (u ++ [k])) arg + 1) := by
            intro arg
            have hSX := (h2Xk.2 (by rw [← encodeList_snoc]; exact hactX_k)).2.2 arg
            have hS0 := (h20k.2 (by rw [← encodeList_snoc]; exact hact0_k)).2.2 arg
            rw [encodeList_snoc, hSX, hS0]
            constructor <;> rintro ⟨e, a, he, ha, heq⟩ <;> refine ⟨e, a, ?_, ?_, heq⟩
            · exact (h1 e).mp he
            · rw [← encodeList_snoc] at ha ⊢; exact (h2_3_k.1 a).mp ha
            · exact (h1 e).mpr he
            · rw [← encodeList_snoc] at ha ⊢; exact (h2_3_k.1 a).mpr ha
          exact ih (res.query (u ++ [k])).aVal huk_ab (u ++ [k]) huk_act huk_s hact0_k h0_k h1_k h2_3_k.1 h2_3_k.2
      cases w with
      | cons k w' =>
        have happ : u ++ k :: w' = (u ++ [k]) ++ w' := by simp
        rw [happ]
        exact hk_all k w'
      | nil =>
        rw [List.append_nil]
        have hS0 : encodeX res.query (6 * cantorPair (encodeList u) (encodeList s) + 1) := by
          rw [encodeX_tag1, decodeNode_encodeList]
          exact ⟨huact, by rw [hus]⟩
        obtain ⟨eX, heX1, _, hnonX⟩ := h3X (encodeList u) hactX
        obtain ⟨e0, he01, _, hnon0⟩ := h30 (encodeList u) hact0
        have heX_eq : eX = encodeList s := by
          have h0' := (h1 eX).mp heX1
          rw [encodeX_tag1, decodeNode_encodeList] at h0'
          rw [← hus, h0'.2]
        have he0_eq : e0 = encodeList s := by
          rw [encodeX_tag1, decodeNode_encodeList] at he01
          rw [← hus, he01.2]
        subst heX_eq
        subst he0_eq
        have hC_u : X (6 * cantorPair (encodeList u) 0 + 5) ↔ encodeX res.query (6 * cantorPair (encodeList u) 0 + 5) := by
          rw [(hnonX hnL).1, (hnon0 hnL).1]
          constructor <;> intro hM M
          · obtain ⟨k, hMk, hck⟩ := hM M
            have hck' := ((hk_all k []).2.2.2.2.2 0).mp (by simpa [encodeList_snoc] using hck)
            exact ⟨k, hMk, by simpa [encodeList_snoc] using hck'⟩
          · obtain ⟨k, hMk, hck⟩ := hM M
            have hck' := ((hk_all k []).2.2.2.2.2 0).mpr (by simpa [encodeList_snoc] using hck)
            exact ⟨k, hMk, by simpa [encodeList_snoc] using hck'⟩
        have h5_u : ∀ arg, X (6 * cantorPair (encodeList u) arg + 5) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 5) := by
          intro arg
          constructor <;> intro h
          · have harg := h0aX.2 (encodeList u) arg h; subst harg; exact hC_u.mp h
          · have harg := h0a0.2 (encodeList u) arg h; subst harg; exact hC_u.mpr h
        have h4_u : ∀ arg, X (6 * cantorPair (encodeList u) arg + 4) ↔ encodeX res.query (6 * cantorPair (encodeList u) arg + 4) := by
          intro arg
          rw [(hnonX hnL).2 arg, (hnon0 hnL).2 arg]
          constructor <;> rintro ⟨k, ha, hiff⟩ <;> refine ⟨k, ?_, ?_⟩
          · have hk := hk_all k []
            rw [List.append_nil, encodeList_snoc] at hk
            exact (hk.2.2.1 arg).mp ha
          · have hk := hk_all k []
            rw [List.append_nil, encodeList_snoc] at hk
            rw [← hk.2.2.2.2.2 0, ← hC_u]
            exact hiff
          · have hk := hk_all k []
            rw [List.append_nil, encodeList_snoc] at hk
            exact (hk.2.2.1 arg).mpr ha
          · have hk := hk_all k []
            rw [List.append_nil, encodeList_snoc] at hk
            rw [hk.2.2.2.2.2 0, hC_u]
            exact hiff
        exact ⟨h0, h1, h2, h3, h4_u, h5_u⟩
  have hnil0 : encodeX res.query (6 * cantorPair (encodeList []) 0 + 0) := by
    rw [encodeList_nil]
    exact h10.1
  have h0_nil : ∀ arg, X (6 * cantorPair (encodeList []) arg + 0) ↔ encodeX res.query (6 * cantorPair (encodeList []) arg + 0) := by
    intro arg
    rw [encodeList_nil]
    constructor <;> intro h
    · have ha := h0aX.1 0 arg h; subst ha; exact h10.1
    · have ha := h0a0.1 0 arg h; subst ha; exact h1X.1
  have h1_nil : ∀ arg, X (6 * cantorPair (encodeList []) arg + 1) ↔ encodeX res.query (6 * cantorPair (encodeList []) arg + 1) := by
    intro arg
    rw [encodeList_nil, h1X.2.1 arg, h10.2.1 arg]
  have h2_nil : ∀ arg, X (6 * cantorPair (encodeList []) arg + 2) ↔ encodeX res.query (6 * cantorPair (encodeList []) arg + 2) := by
    intro arg
    rw [encodeList_nil]
    exact ⟨fun h => absurd h (h1X.2.2.1 arg), fun h => absurd h (h10.2.2.1 arg)⟩
  have h3_nil : ∀ arg, X (6 * cantorPair (encodeList []) arg + 3) ↔ encodeX res.query (6 * cantorPair (encodeList []) arg + 3) := by
    intro arg
    rw [encodeList_nil]
    exact ⟨fun _ => h10.2.2.2 arg, fun _ => h1X.2.2.2 arg⟩
  have hAgreeAll := hMain hCl [] (by rw [res.q_nil]) (by rw [res.q_nil]) hnil0 h0_nil h1_nil h2_nil h3_nil
  refine encodeX_eq_of_tags (encodeX res.query) X ?_ ?_ ?_ ?_ ?_ ?_
  · intro u arg; obtain ⟨w, rfl⟩ := encodeList_surj u; exact (hAgreeAll w).1 arg
  · intro u arg; obtain ⟨w, rfl⟩ := encodeList_surj u; exact (hAgreeAll w).2.1 arg
  · intro u arg; obtain ⟨w, rfl⟩ := encodeList_surj u; exact (hAgreeAll w).2.2.1 arg
  · intro u arg; obtain ⟨w, rfl⟩ := encodeList_surj u; exact (hAgreeAll w).2.2.2.1 arg
  · intro u arg; obtain ⟨w, rfl⟩ := encodeList_surj u; exact (hAgreeAll w).2.2.2.2.1 arg
  · intro u arg; obtain ⟨w, rfl⟩ := encodeList_surj u; exact (hAgreeAll w).2.2.2.2.2 arg

theorem part3_theorem (φLeaf φColor : Arith0Form) (hOnlyL : OnlyVar0 φLeaf) (hOnlyC : OnlyVar0 φColor)
    (hCl : ClopenAt (arithCode φLeaf φColor) []) :
    ∃ (B : InfSet) (c : Bool),
      IsHomogeneous (arithCode φLeaf φColor) B c ∧ IsHyp (InRange B) := by
  let code := arithCode φLeaf φColor
  let res := solveAt code [] (clopenAt_acc code hCl) hCl idInf 0
    (fun _ _ hi _ _ => by simp at hi) (fun _ _ hx => by simp at hx) (fun _ hj => by simp at hj)
  refine ⟨res.outSet, res.outColor, ?_, ?_, ?_⟩
  · intro C hCB
    have hAb : ∀ i, AboveList [] (C.val i) := fun _ _ hx => by simp at hx
    have hev := res.hom C (fun _ _ hi _ _ => by simp at hi) hAb hCB (fun _ hj => by simp at hj)
    refine (evalClopen_congr ?_).mp hev
    intro i
    simp [appendInf]
  · refine ⟨.and (phiForm φLeaf φColor) (fO .zero (.var 0)), ?_⟩
    intro n
    have hsound := part3_arith_sound φLeaf φColor hOnlyL hOnlyC hCl (fun _ => n)
    have hdn : decodeNode res.query 0 = res.query [] := decodeNode_zero res.query
    have hmem : InRange res.outSet n ↔ encodeX res.query (6 * cantorPair 0 n + 4) := by
      rw [encodeX_tag _ 0 n 4 (by omega), hdn, res.q_nil]
      simp
    rw [hmem]
    constructor
    · intro hx
      refine ⟨encodeX res.query, ?_⟩
      simp only [evalArith2]
      refine ⟨hsound.1, ?_⟩
      rw [fO, evalArith2_fTag _ _ 4 .zero (.var 0) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simpa [evalNumTerm] using hx
    · rintro ⟨X, hX⟩
      simp only [evalArith2] at hX
      rw [fO, evalArith2_fTag _ _ 4 .zero (.var 0) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at hX
      simp only [evalNumTerm] at hX
      exact (hsound.2 X hX.1 _).mp hX.2
  · refine ⟨fImp (phiForm φLeaf φColor) (fO .zero (.var 0)), ?_⟩
    intro n
    have hsound := part3_arith_sound φLeaf φColor hOnlyL hOnlyC hCl (fun _ => n)
    have hdn : decodeNode res.query 0 = res.query [] := decodeNode_zero res.query
    have hmem : InRange res.outSet n ↔ encodeX res.query (6 * cantorPair 0 n + 4) := by
      rw [encodeX_tag _ 0 n 4 (by omega), hdn, res.q_nil]
      simp
    rw [hmem]
    constructor
    · intro hx X
      rw [evalArith2_fImp, fO, evalArith2_fTag _ _ 4 .zero (.var 0) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])]
      simp only [evalNumTerm]
      intro hphi
      exact (hsound.2 X hphi _).mpr hx
    · intro hall
      have h0 := hall (encodeX res.query)
      rw [evalArith2_fImp, fO, evalArith2_fTag _ _ 4 .zero (.var 0) (by simp [UsesVarsBelow]) (by simp [UsesVarsBelow])] at h0
      simp only [evalNumTerm] at h0
      exact h0 hsound.1

-- ============================================================
-- Section 5: Part 4 (Diagonalization) and Main Solution
-- ============================================================

def encNum : NumTerm → Nat
  | .var v => 5 * v
  | .zero => 1
  | .succ t => 5 * encNum t + 2
  | .add t₁ t₂ => 5 * cantorPair (encNum t₁) (encNum t₂) + 3
  | .mul t₁ t₂ => 5 * cantorPair (encNum t₁) (encNum t₂) + 4

theorem encNum_inj {t₁ t₂ : NumTerm} (h : encNum t₁ = encNum t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | var v₁ =>
    cases t₂ <;> simp only [encNum] at h <;> try omega
    congr 1; omega
  | zero =>
    cases t₂ <;> simp only [encNum] at h <;> try omega
    rfl
  | succ t₁ ih =>
    cases t₂ with
    | succ t₂ => simp only [encNum] at h; rw [ih (show encNum t₁ = encNum t₂ by omega)]
    | _ => simp only [encNum] at h; omega
  | add t₁ s₁ ih₁ ih₂ =>
    cases t₂ with
    | add t₂ s₂ =>
      simp only [encNum] at h
      have hcp : cantorPair (encNum t₁) (encNum s₁) = cantorPair (encNum t₂) (encNum s₂) := by omega
      obtain ⟨ht, hs⟩ := cantorPair_inj hcp
      rw [ih₁ ht, ih₂ hs]
    | _ => simp only [encNum] at h; omega
  | mul t₁ s₁ ih₁ ih₂ =>
    cases t₂ with
    | mul t₂ s₂ =>
      simp only [encNum] at h
      have hcp : cantorPair (encNum t₁) (encNum s₁) = cantorPair (encNum t₂) (encNum s₂) := by omega
      obtain ⟨ht, hs⟩ := cantorPair_inj hcp
      rw [ih₁ ht, ih₂ hs]
    | _ => simp only [encNum] at h; omega

def encForm : Arith2Form → Nat
  | .eq t₁ t₂ => 6 * cantorPair (encNum t₁) (encNum t₂) + 0
  | .lt t₁ t₂ => 6 * cantorPair (encNum t₁) (encNum t₂) + 1
  | .mem t => 6 * encNum t + 2
  | .not φ => 6 * encForm φ + 3
  | .and φ ψ => 6 * cantorPair (encForm φ) (encForm ψ) + 4
  | .ex v φ => 6 * cantorPair v (encForm φ) + 5

theorem encForm_inj {φ₁ φ₂ : Arith2Form} (h : encForm φ₁ = encForm φ₂) : φ₁ = φ₂ := by
  induction φ₁ generalizing φ₂ with
  | eq t₁ s₁ =>
    cases φ₂ with
    | eq t₂ s₂ =>
      simp only [encForm] at h
      obtain ⟨ht, hs⟩ := cantorPair_inj (show cantorPair (encNum t₁) (encNum s₁) = cantorPair (encNum t₂) (encNum s₂) by omega)
      rw [encNum_inj ht, encNum_inj hs]
    | _ => simp only [encForm] at h; omega
  | lt t₁ s₁ =>
    cases φ₂ with
    | lt t₂ s₂ =>
      simp only [encForm] at h
      obtain ⟨ht, hs⟩ := cantorPair_inj (show cantorPair (encNum t₁) (encNum s₁) = cantorPair (encNum t₂) (encNum s₂) by omega)
      rw [encNum_inj ht, encNum_inj hs]
    | _ => simp only [encForm] at h; omega
  | mem t₁ =>
    cases φ₂ with
    | mem t₂ =>
      simp only [encForm] at h
      rw [encNum_inj (show encNum t₁ = encNum t₂ by omega)]
    | _ => simp only [encForm] at h; omega
  | not φ₁ ih =>
    cases φ₂ with
    | not φ₂ =>
      simp only [encForm] at h
      rw [ih (show encForm φ₁ = encForm φ₂ by omega)]
    | _ => simp only [encForm] at h; omega
  | and φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ with
    | and φ₂ ψ₂ =>
      simp only [encForm] at h
      obtain ⟨h1, h2⟩ := cantorPair_inj (show cantorPair (encForm φ₁) (encForm ψ₁) = cantorPair (encForm φ₂) (encForm ψ₂) by omega)
      rw [ih₁ h1, ih₂ h2]
    | _ => simp only [encForm] at h; omega
  | ex v₁ φ₁ ih =>
    cases φ₂ with
    | ex v₂ φ₂ =>
      simp only [encForm] at h
      obtain ⟨hv, h1⟩ := cantorPair_inj (show cantorPair v₁ (encForm φ₁) = cantorPair v₂ (encForm φ₂) by omega)
      rw [hv, ih h1]
    | _ => simp only [encForm] at h; omega

theorem part4_theorem :
    (∃ D₁ : Nat → Prop, ¬ IsSigma11 D₁ ∧ ¬ IsHyp D₁) ∧
    (∃ D₂ : Nat → Prop, ¬ IsPi11 D₂ ∧ ¬ IsHyp D₂) := by
  let D₁ : Nat → Prop := fun n => ∀ φ : Arith2Form, encForm φ = n → ¬ ∃ X : Nat → Prop, evalArith2 X (fun _ => n) φ
  let D₂ : Nat → Prop := fun n => ∀ φ : Arith2Form, encForm φ = n → ¬ ∀ X : Nat → Prop, evalArith2 X (fun _ => n) φ
  have h1 : ¬ IsSigma11 D₁ := by
    rintro ⟨φ, hφ⟩
    have hiff := hφ (encForm φ)
    by_cases hex : ∃ X : Nat → Prop, evalArith2 X (fun _ => encForm φ) φ
    · have hD := hiff.mpr hex
      exact hD φ rfl hex
    · have hD : D₁ (encForm φ) := by
        intro ψ hψ
        have heq := encForm_inj hψ
        subst heq
        exact hex
      exact hex (hiff.mp hD)
  have h2 : ¬ IsPi11 D₂ := by
    rintro ⟨φ, hφ⟩
    have hiff := hφ (encForm φ)
    by_cases hall : ∀ X : Nat → Prop, evalArith2 X (fun _ => encForm φ) φ
    · have hD := hiff.mpr hall
      exact hD φ rfl hall
    · have hD : D₂ (encForm φ) := by
        intro ψ hψ
        have heq := encForm_inj hψ
        subst heq
        exact hall
      exact hall (hiff.mp hD)
  exact ⟨⟨D₁, h1, fun h => h1 h.1⟩, ⟨D₂, h2, fun h => h2 h.2⟩⟩

end OMA.P_mo_314621

theorem OMA.solution : type_of% @OMA.S_mo_314621.main :=
  ⟨OMA.P_mo_314621.part1_theorem,
   OMA.P_mo_314621.part2_theorem,
   OMA.P_mo_314621.part3_theorem,
   OMA.P_mo_314621.part4_theorem⟩
