import OMAStatements.S_mo_265137

open OMA.S_mo_265137
open CategoryTheory

namespace OMA.P_mo_265137

/-! Section 1: Nielsen commutator property for `F2` -/

abbrev x0 : F2 := FreeGroup.of 0
abbrev y0 : F2 := FreeGroup.of 1
abbrev commXY : F2 := x0 * y0 * x0⁻¹ * y0⁻¹

def commonPrefix : List (Fin 2 × Bool) → List (Fin 2 × Bool) → ℕ
  | a :: as, b :: bs => if a = b then commonPrefix as bs + 1 else 0
  | _, _ => 0

def cancel (u v : List (Fin 2 × Bool)) : ℕ :=
  commonPrefix (FreeGroup.invRev u) v

lemma commonPrefix_le_left (l₁ l₂ : List (Fin 2 × Bool)) :
    commonPrefix l₁ l₂ ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefix]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix, List.length_cons]
      split_ifs
      · have := ih bs; omega
      · omega

lemma commonPrefix_le_right (l₁ l₂ : List (Fin 2 × Bool)) :
    commonPrefix l₁ l₂ ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefix]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix, List.length_cons]
      split_ifs
      · have := ih bs; omega
      · omega

lemma commonPrefix_comm (l₁ l₂ : List (Fin 2 × Bool)) :
    commonPrefix l₁ l₂ = commonPrefix l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [commonPrefix]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix]
      by_cases h : a = b
      · subst h; simp [ih]
      · have h' : b ≠ a := Ne.symm h
        simp [h, h']

lemma take_eq_of_commonPrefix (l₁ l₂ : List (Fin 2 × Bool)) :
    l₁.take (commonPrefix l₁ l₂) = l₂.take (commonPrefix l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefix]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix]
      split_ifs with h
      · subst h; simp [ih]
      · simp

lemma commonPrefix_head_ne {l₁ l₂ : List (Fin 2 × Bool)} {a b : Fin 2 × Bool}
    {as bs : List (Fin 2 × Bool)}
    (h₁ : l₁.drop (commonPrefix l₁ l₂) = a :: as)
    (h₂ : l₂.drop (commonPrefix l₁ l₂) = b :: bs) :
    a ≠ b := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefix] at h₁
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [commonPrefix] at h₂
    | cons y ys =>
      simp only [commonPrefix] at h₁ h₂
      split_ifs at h₁ h₂ with hxy
      · simp only [List.drop_succ_cons] at h₁ h₂
        exact ih h₁ h₂
      · simp only [List.drop_zero, List.cons.injEq] at h₁ h₂
        rw [← h₁.1, ← h₂.1]
        exact hxy

lemma invRev_length (l : List (Fin 2 × Bool)) :
    (FreeGroup.invRev l).length = l.length := by
  simp [FreeGroup.invRev]

lemma invRev_append (l₁ l₂ : List (Fin 2 × Bool)) :
    FreeGroup.invRev (l₁ ++ l₂) = FreeGroup.invRev l₂ ++ FreeGroup.invRev l₁ := by
  simp [FreeGroup.invRev, List.reverse_append]

lemma invRev_invRev (l : List (Fin 2 × Bool)) :
    FreeGroup.invRev (FreeGroup.invRev l) = l := by
  exact FreeGroup.invRev_invRev


lemma mk_append (L₁ L₂ : List (Fin 2 × Bool)) :
    FreeGroup.mk (L₁ ++ L₂) = FreeGroup.mk L₁ * FreeGroup.mk L₂ :=
  FreeGroup.mul_mk.symm

lemma reduce_length_le (L : List (Fin 2 × Bool)) :
    (FreeGroup.reduce L).length ≤ L.length :=
  FreeGroup.reduce.red.length_le

lemma invRev_take_eq_drop (l : List (Fin 2 × Bool)) (k : ℕ) :
    (FreeGroup.invRev l).take k = FreeGroup.invRev (l.drop (l.length - k)) := by
  simp only [FreeGroup.invRev, List.take_reverse, List.length_map, List.map_drop]

lemma invRev_drop_eq_take (l : List (Fin 2 × Bool)) (k : ℕ) :
    (FreeGroup.invRev l).drop k = FreeGroup.invRev (l.take (l.length - k)) := by
  simp only [FreeGroup.invRev, List.drop_reverse, List.length_map, List.map_take]

lemma cancel_le_left (u v : List (Fin 2 × Bool)) : cancel u v ≤ u.length := by
  have := commonPrefix_le_left (FreeGroup.invRev u) v
  rwa [invRev_length] at this

lemma cancel_le_right (u v : List (Fin 2 × Bool)) : cancel u v ≤ v.length :=
  commonPrefix_le_right (FreeGroup.invRev u) v

lemma cancel_invRev (u v : List (Fin 2 × Bool)) :
    cancel (FreeGroup.invRev v) (FreeGroup.invRev u) = cancel u v := by
  simp only [cancel, invRev_invRev]
  exact commonPrefix_comm v (FreeGroup.invRev u)

lemma commonPrefix_append_of_lt {l₁ l₂ r : List (Fin 2 × Bool)}
    (h : commonPrefix l₁ l₂ < l₁.length) :
    commonPrefix (l₁ ++ r) l₂ = commonPrefix l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at h
  | cons a as ih =>
    cases l₂ with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [List.cons_append, commonPrefix] at h ⊢
      split_ifs at h ⊢
      · simp only [List.length_cons] at h
        rw [ih (by omega)]
      · rfl

lemma reduce_append_of_reduced {u v : List (Fin 2 × Bool)}
    (hu : FreeGroup.reduce u = u) (hv : FreeGroup.reduce v = v) :
    FreeGroup.reduce (u ++ v) = u.take (u.length - cancel u v) ++ v.drop (cancel u v) := by
  set c := cancel u v
  have hc1 : c ≤ u.length := cancel_le_left u v
  have hc2 : c ≤ v.length := cancel_le_right u v
  have htake : (FreeGroup.invRev u).take c = v.take c :=
    take_eq_of_commonPrefix (FreeGroup.invRev u) v
  rw [invRev_take_eq_drop] at htake
  have hdrop_u : u.drop (u.length - c) = FreeGroup.invRev (v.take c) := by
    rw [← htake, invRev_invRev]
  have hmk : FreeGroup.mk (u ++ v) =
      FreeGroup.mk (u.take (u.length - c) ++ v.drop c) := by
    have hu_split : u = u.take (u.length - c) ++ u.drop (u.length - c) :=
      (List.take_append_drop _ _).symm
    have hv_split : v = v.take c ++ v.drop c :=
      (List.take_append_drop _ _).symm
    conv_lhs => rw [hu_split, hv_split, hdrop_u]
    have : FreeGroup.mk (u.take (u.length - c) ++ FreeGroup.invRev (v.take c) ++
        (v.take c ++ v.drop c)) =
        FreeGroup.mk (u.take (u.length - c)) *
        (FreeGroup.mk (FreeGroup.invRev (v.take c)) * FreeGroup.mk (v.take c)) *
        FreeGroup.mk (v.drop c) := by
      simp only [mk_append, mul_assoc]
    rw [this]
    have hinv : FreeGroup.mk (FreeGroup.invRev (v.take c)) * FreeGroup.mk (v.take c) = 1 := by
      change (FreeGroup.mk (v.take c))⁻¹ * FreeGroup.mk (v.take c) = 1
      exact inv_mul_cancel _
    rw [hinv, mul_one, ← mk_append]
  have hred_eq : FreeGroup.reduce (u ++ v) =
      FreeGroup.reduce (u.take (u.length - c) ++ v.drop c) := by
    rw [← FreeGroup.toWord_mk, ← FreeGroup.toWord_mk, hmk]
  rw [hred_eq]
  -- Now show `u.take (u.length - c) ++ v.drop c` is reduced
  have hred_u' : FreeGroup.reduce (u.take (u.length - c)) = u.take (u.length - c) := by
    exact FreeGroup.isReduced_iff_reduce_eq.mp
      ((FreeGroup.isReduced_iff_reduce_eq.mpr hu).take _)
  have hred_v' : FreeGroup.reduce (v.drop c) = v.drop c := by
    exact FreeGroup.isReduced_iff_reduce_eq.mp
      ((FreeGroup.isReduced_iff_reduce_eq.mpr hv).suffix (List.drop_suffix _ _))
  rw [← FreeGroup.isReduced_iff_reduce_eq]
  unfold FreeGroup.IsReduced
  refine List.isChain_append.mpr ⟨FreeGroup.isReduced_iff_reduce_eq.mpr hred_u',
    FreeGroup.isReduced_iff_reduce_eq.mpr hred_v', ?_⟩
  intro a ha b hb he
  obtain ⟨as, has⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨bs, hbs⟩ := List.head?_eq_some_iff.mp hb
  have hrev : (FreeGroup.invRev u).drop c = (a.1, !a.2) :: FreeGroup.invRev as := by
    rw [invRev_drop_eq_take, has, invRev_append]; rfl
  have hne := commonPrefix_head_ne (l₁ := FreeGroup.invRev u) (l₂ := v) hrev hbs
  by_contra h
  apply hne
  refine Prod.ext he ?_
  change (!a.2) = b.2
  revert h
  cases a.2 <;> cases b.2 <;> decide

lemma toWord_mul_eq (x y : F2) :
    (x * y).toWord =
      x.toWord.take (x.toWord.length - cancel x.toWord y.toWord) ++
      y.toWord.drop (cancel x.toWord y.toWord) := by
  rw [FreeGroup.toWord_mul]
  exact reduce_append_of_reduced (FreeGroup.reduce_toWord x) (FreeGroup.reduce_toWord y)

lemma toWord_mul_length (x y : F2) :
    (x * y).toWord.length =
      x.toWord.length + y.toWord.length - 2 * cancel x.toWord y.toWord := by
  rw [toWord_mul_eq, List.length_append, List.length_take, List.length_drop]
  have h1 := cancel_le_left x.toWord y.toWord
  have h2 := cancel_le_right x.toWord y.toWord
  omega

lemma two_mul_cancel_self_lt {x : F2} (hx : x ≠ 1) :
    2 * cancel x.toWord x.toWord < x.toWord.length := by
  by_contra h
  push_neg at h
  set u := x.toWord
  have hu_pos : 0 < u.length := by
    by_contra h0
    have : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hx (FreeGroup.toWord_eq_nil_iff.mp this)
  have hu_red : FreeGroup.reduce u = u := FreeGroup.reduce_toWord x
  have htake : (FreeGroup.invRev u).take (cancel u u) = u.take (cancel u u) :=
    take_eq_of_commonPrefix (FreeGroup.invRev u) u
  have hc_le : cancel u u ≤ u.length := cancel_le_right u u
  by_cases heven : Even u.length
  · obtain ⟨k, hk⟩ := heven
    have hk_pos : 0 < k := by omega
    have hkc : k ≤ cancel u u := by omega
    have hget : (FreeGroup.invRev u)[k - 1]'(by rw [invRev_length]; omega) =
        u[k - 1]'(by omega) := by
      have h1 := congrArg (fun l => l[k - 1]?) htake
      simp only [List.getElem?_take_of_lt (by omega : k - 1 < cancel u u),
        List.getElem?_eq_getElem (by rw [invRev_length]; omega : k - 1 < (FreeGroup.invRev u).length),
        List.getElem?_eq_getElem (by omega : k - 1 < u.length), Option.some.injEq] at h1
      exact h1
    have hinv_el : (FreeGroup.invRev u)[k - 1]'(by rw [invRev_length]; omega) =
        ((u[u.length - 1 - (k - 1)]'(by omega)).1, !(u[u.length - 1 - (k - 1)]'(by omega)).2) := by
      simp [FreeGroup.invRev, List.getElem_reverse]
    rw [hinv_el] at hget
    have hchain := List.isChain_iff_getElem.mp (FreeGroup.isReduced_iff_reduce_eq.mpr hu_red)
    have hbad := hchain (k - 1) (by omega)
    have hidx : u.length - 1 - (k - 1) = k - 1 + 1 := by omega
    simp only [hidx] at hget
    have h1 := congrArg Prod.fst hget
    change u[k - 1 + 1].1 = u[k - 1].1 at h1
    have h2 := congrArg Prod.snd hget
    change (!u[k - 1 + 1].2) = u[k - 1].2 at h2
    have h3 := hbad h1.symm
    rw [h3] at h2
    simp at h2
  · have hodd : u.length % 2 = 1 := Nat.not_even_iff_odd.mp heven |>.elim fun k hk => by omega
    set k := u.length / 2
    have hkc : k < cancel u u := by omega
    have hget : (FreeGroup.invRev u)[k]'(by rw [invRev_length]; omega) =
        u[k]'(by omega) := by
      have h1 := congrArg (fun l => l[k]?) htake
      simp only [List.getElem?_take_of_lt hkc,
        List.getElem?_eq_getElem (by rw [invRev_length]; omega : k < (FreeGroup.invRev u).length),
        List.getElem?_eq_getElem (by omega : k < u.length), Option.some.injEq] at h1
      exact h1
    have hinv_el : (FreeGroup.invRev u)[k]'(by rw [invRev_length]; omega) =
        ((u[u.length - 1 - k]'(by omega)).1, !(u[u.length - 1 - k]'(by omega)).2) := by
      simp [FreeGroup.invRev, List.getElem_reverse]
    rw [hinv_el] at hget
    have hidx : u.length - 1 - k = k := by omega
    simp only [hidx] at hget
    have h2 := congrArg Prod.snd hget
    simp at h2

def EquivComm (u v : F2) : Prop :=
  ∃ g : F2, u * v * u⁻¹ * v⁻¹ = g * commXY * g⁻¹ ∨
    u * v * u⁻¹ * v⁻¹ = g * commXY⁻¹ * g⁻¹

lemma equivComm_swap {u v : F2} (h : EquivComm v u) : EquivComm u v := by
  obtain ⟨g, h1 | h2⟩ := h
  · refine ⟨g, Or.inr ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = (v * u * v⁻¹ * u⁻¹)⁻¹ := by group
    rw [this, h1]; group
  · refine ⟨g, Or.inl ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = (v * u * v⁻¹ * u⁻¹)⁻¹ := by group
    rw [this, h2]; group

lemma equivComm_inv_left {u v : F2} (h : EquivComm u⁻¹ v) : EquivComm u v := by
  obtain ⟨g, h1 | h2⟩ := h
  · rw [inv_inv] at h1
    refine ⟨u * g, Or.inr ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = u * (u⁻¹ * v * u * v⁻¹)⁻¹ * u⁻¹ := by group
    rw [this, h1]; group
  · rw [inv_inv] at h2
    refine ⟨u * g, Or.inl ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = u * (u⁻¹ * v * u * v⁻¹)⁻¹ * u⁻¹ := by group
    rw [this, h2]; group

lemma equivComm_inv_right {u v : F2} (h : EquivComm u v⁻¹) : EquivComm u v :=
  equivComm_swap (equivComm_inv_left (equivComm_swap h))

lemma equivComm_mul_right {u v : F2} (h : EquivComm (u * v) v) : EquivComm u v := by
  obtain ⟨g, h1 | h2⟩ := h
  · refine ⟨g, Or.inl ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = (u * v) * v * (u * v)⁻¹ * v⁻¹ := by group
    rw [this, h1]
  · refine ⟨g, Or.inr ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = (u * v) * v * (u * v)⁻¹ * v⁻¹ := by group
    rw [this, h2]

lemma equivComm_mul_left {u v : F2} (h : EquivComm (v * u) v) : EquivComm u v := by
  obtain ⟨g, h1 | h2⟩ := h
  · refine ⟨v⁻¹ * g, Or.inl ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = v⁻¹ * ((v * u) * v * (v * u)⁻¹ * v⁻¹) * v := by group
    rw [this, h1]; group
  · refine ⟨v⁻¹ * g, Or.inr ?_⟩
    have : u * v * u⁻¹ * v⁻¹ = v⁻¹ * ((v * u) * v * (v * u)⁻¹ * v⁻¹) * v := by group
    rw [this, h2]; group

lemma equivComm_conj {u v : F2} (q : F2) (h : EquivComm (q * u * q⁻¹) (q * v * q⁻¹)) :
    EquivComm u v := by
  obtain ⟨g, h1 | h2⟩ := h
  · refine ⟨q⁻¹ * g, Or.inl ?_⟩
    have : u * v * u⁻¹ * v⁻¹ =
        q⁻¹ * ((q * u * q⁻¹) * (q * v * q⁻¹) * (q * u * q⁻¹)⁻¹ * (q * v * q⁻¹)⁻¹) * q := by group
    rw [this, h1]; group
  · refine ⟨q⁻¹ * g, Or.inr ?_⟩
    have : u * v * u⁻¹ * v⁻¹ =
        q⁻¹ * ((q * u * q⁻¹) * (q * v * q⁻¹) * (q * u * q⁻¹)⁻¹ * (q * v * q⁻¹)⁻¹) * q := by group
    rw [this, h2]; group

lemma closure_conj {u v : F2} (q : F2) (h : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    Subgroup.closure ({q * u * q⁻¹, q * v * q⁻¹} : Set F2) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : q⁻¹ * w * q ∈ Subgroup.closure ({u, v} : Set F2) := by rw [h]; trivial
  have hmem : ∀ z ∈ Subgroup.closure ({u, v} : Set F2),
      q * z * q⁻¹ ∈ Subgroup.closure ({q * u * q⁻¹, q * v * q⁻¹} : Set F2) := by
    intro z hz
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
    · rintro z (rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
    · simpa using one_mem _
    · intro a b _ _ ha hb
      have : q * (a * b) * q⁻¹ = (q * a * q⁻¹) * (q * b * q⁻¹) := by group
      rw [this]; exact mul_mem ha hb
    · intro a _ ha
      have : q * a⁻¹ * q⁻¹ = (q * a * q⁻¹)⁻¹ := by group
      rw [this]; exact inv_mem ha
  simpa [mul_assoc] using hmem (q⁻¹ * w * q) hw

lemma closure_mul_right {u v : F2} (h : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    Subgroup.closure ({u * v, v} : Set F2) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w ∈ Subgroup.closure ({u, v} : Set F2) := by rw [h]; trivial
  refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ha hb => mul_mem ha hb)
    (fun _ _ ha => inv_mem ha) hw
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz <;> subst z
  · have h1 : u * v ∈ Subgroup.closure ({u * v, v} : Set F2) := Subgroup.subset_closure (Or.inl rfl)
    have h2 : v ∈ Subgroup.closure ({u * v, v} : Set F2) := Subgroup.subset_closure (Or.inr rfl)
    simpa using mul_mem h1 (inv_mem h2)
  · exact Subgroup.subset_closure (Or.inr rfl)

lemma closure_mul_left {u v : F2} (h : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    Subgroup.closure ({v * u, v} : Set F2) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w ∈ Subgroup.closure ({u, v} : Set F2) := by rw [h]; trivial
  refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ha hb => mul_mem ha hb)
    (fun _ _ ha => inv_mem ha) hw
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz <;> subst z
  · have h1 : v * u ∈ Subgroup.closure ({v * u, v} : Set F2) := Subgroup.subset_closure (Or.inl rfl)
    have h2 : v ∈ Subgroup.closure ({v * u, v} : Set F2) := Subgroup.subset_closure (Or.inr rfl)
    simpa using mul_mem (inv_mem h2) h1
  · exact Subgroup.subset_closure (Or.inr rfl)

lemma closure_inv_left {u v : F2} (h : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    Subgroup.closure ({u⁻¹, v} : Set F2) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w ∈ Subgroup.closure ({u, v} : Set F2) := by rw [h]; trivial
  refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ha hb => mul_mem ha hb)
    (fun _ _ ha => inv_mem ha) hw
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz <;> subst z
  · have hu : u⁻¹ ∈ Subgroup.closure ({u⁻¹, v} : Set F2) := Subgroup.subset_closure (Or.inl rfl)
    simpa using inv_mem hu
  · exact Subgroup.subset_closure (Or.inr rfl)

lemma closure_swap {u v : F2} (h : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    Subgroup.closure ({v, u} : Set F2) = ⊤ := by
  rwa [Set.pair_comm]

lemma f2_not_cyclic_gen (u : F2) : Subgroup.closure ({u} : Set F2) ≠ ⊤ := by
  intro h
  have hx : x0 ∈ Subgroup.closure ({u} : Set F2) := by rw [h]; trivial
  have hy : y0 ∈ Subgroup.closure ({u} : Set F2) := by rw [h]; trivial
  rw [Subgroup.mem_closure_singleton] at hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hcomm : x0 * y0 = y0 * x0 := by
    rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  have hword := congrArg FreeGroup.toWord hcomm
  have h1 : (x0 * y0).toWord = [(0, true), (1, true)] := by decide
  have h2 : (y0 * x0).toWord = [(1, true), (0, true)] := by decide
  rw [h1, h2] at hword
  exact absurd hword (by decide)

lemma ne_one_of_closure_eq_top {u v : F2} (h : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    u ≠ 1 ∧ v ≠ 1 := by
  constructor
  · rintro rfl
    apply f2_not_cyclic_gen v
    rw [← h]
    apply le_antisymm
    · exact Subgroup.closure_mono (by simp)
    · rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.subset_closure rfl
  · rintro rfl
    apply f2_not_cyclic_gen u
    rw [← h]
    apply le_antisymm
    · exact Subgroup.closure_mono (by simp)
    · rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · exact one_mem _

lemma list_reduce_generators {S : Set F2} (hS : ∀ g ∈ S, g⁻¹ ∈ S) (h1 : (1 : F2) ∉ S)
    {w : F2} (hw : w ∈ Subgroup.closure S) :
    ∃ l : List F2, (∀ g ∈ l, g ∈ S) ∧ l.IsChain (fun a b => a * b ≠ 1) ∧ l.prod = w := by
  have hex : ∃ l : List F2, (∀ g ∈ l, g ∈ S) ∧ l.prod = w := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · intro x hx; exact ⟨[x], by simp [hx], by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro x y _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
      exact ⟨l₁ ++ l₂, fun g hg => (List.mem_append.mp hg).elim (hl₁ g) (hl₂ g), by simp⟩
    · rintro x hx ⟨l, hl, rfl⟩
      refine ⟨(l.map (·⁻¹)).reverse, ?_, ?_⟩
      · intro g hg
        rw [List.mem_reverse, List.mem_map] at hg
        obtain ⟨a, ha, rfl⟩ := hg
        exact hS a (hl a ha)
      · clear hl hx
        induction l with
        | nil => simp
        | cons a as ih => simp [ih, mul_inv_rev]
  obtain ⟨l, hl, hprod⟩ := hex
  -- Induct on length of l to cancel adjacent inverses
  suffices ∀ n (l : List F2), l.length ≤ n → (∀ g ∈ l, g ∈ S) → l.prod = w →
      ∃ l' : List F2, (∀ g ∈ l', g ∈ S) ∧ l'.IsChain (fun a b => a * b ≠ 1) ∧ l'.prod = w from
    this l.length l le_rfl hl hprod
  intro n
  induction n with
  | zero =>
    intro l hlen hl hprod
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], by simp, by simp, hprod⟩
  | succ n ih =>
    intro l hlen hl hprod
    by_cases hchain : l.IsChain (fun a b => a * b ≠ 1)
    · exact ⟨l, hl, hchain, hprod⟩
    · rw [List.isChain_iff_getElem] at hchain
      push_neg at hchain
      obtain ⟨i, hi, heq⟩ := hchain
      let l' := l.take i ++ l.drop (i + 2)
      have hl'_len : l'.length ≤ n := by
        simp only [l', List.length_append, List.length_take, List.length_drop]
        omega
      have hl'_mem : ∀ g ∈ l', g ∈ S := by
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hl g (List.mem_of_mem_take h1)
        · exact hl g (List.mem_of_mem_drop h2)
      have hl'_prod : l'.prod = w := by
        rw [← hprod]
        have hsplit : l = l.take i ++ [l[i]'(by omega), l[i + 1]'hi] ++ l.drop (i + 2) := by
          have h1 : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
          have h2 : l.drop i = l[i]'(by omega) :: l.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
          have h3 : l.drop (i + 1) = l[i + 1]'hi :: l.drop (i + 2) := List.drop_eq_getElem_cons hi
          conv_lhs => rw [h1, h2, h3]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        conv_rhs => rw [hsplit]
        simp only [l', List.prod_append, List.prod_cons, List.prod_nil, mul_one, heq]
      exact ih l' hl'_len hl'_mem hl'_prod

lemma chain_prod_length {S : Set F2}
    (h_ne1 : ∀ g ∈ S, g ≠ 1)
    (h_triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b ≠ 1 → b * c ≠ 1 →
      cancel a.toWord b.toWord + cancel b.toWord c.toWord < b.toWord.length)
    (h_pair : ∀ a ∈ S, ∀ b ∈ S, a * b ≠ 1 →
      cancel a.toWord b.toWord < a.toWord.length ∧ cancel a.toWord b.toWord < b.toWord.length)
    (l : List F2) (hl : ∀ g ∈ l, g ∈ S) (hchain : l.IsChain (fun a b => a * b ≠ 1))
    (hne : l ≠ []) :
    l.length ≤ l.prod.toWord.length := by
  -- Stronger invariant by induction on l (reversed, appending at the end):
  suffices ∀ (xs : List F2) (last : F2),
      (∀ g ∈ xs ++ [last], g ∈ S) →
      (xs ++ [last]).IsChain (fun a b => a * b ≠ 1) →
      let c_prev := match xs.getLast? with
        | none => 0
        | some prev => cancel prev.toWord last.toWord
      c_prev < last.toWord.length ∧
      (last.toWord.drop c_prev <:+ (xs ++ [last]).prod.toWord) ∧
      xs.length + (last.toWord.length - c_prev) ≤ (xs ++ [last]).prod.toWord.length by
    obtain ⟨last, hlast⟩ : ∃ a, l.getLast? = some a := ⟨_, List.getLast?_eq_getLast hne⟩
    obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have h := this xs last hl hchain
    simp only [List.length_append, List.length_singleton]
    omega
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro last hl hchain
    simp only [List.getLast?_nil, List.nil_append, List.prod_singleton, List.drop_zero,
      List.length_nil, zero_add, Nat.sub_zero]
    have hlast_ne : last ≠ 1 := h_ne1 last (hl last (by simp))
    have hpos : 0 < last.toWord.length := by
      by_contra h0
      exact hlast_ne (FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega)))
    exact ⟨hpos, List.suffix_refl _, le_rfl⟩
  | append_singleton ys prev ih =>
    intro last hl hchain
    have hys_mem : ∀ g ∈ ys ++ [prev], g ∈ S :=
      fun g hg => hl g (by simp only [List.append_assoc, List.mem_append] at hg ⊢; tauto)
    have hys_chain : (ys ++ [prev]).IsChain (fun a b => a * b ≠ 1) := by
      have : ys ++ [prev] ++ [last] = (ys ++ [prev]) ++ [last] := by simp
      rw [this] at hchain
      exact hchain.left_of_append
    have h_ih := ih prev hys_mem hys_chain
    set c_pp := match ys.getLast? with
      | none => 0
      | some p => cancel p.toWord prev.toWord
    have h_prev_last_ne : prev * last ≠ 1 := by
      rw [List.append_assoc] at hchain
      have hsub := hchain.suffix (List.suffix_append ys [prev, last])
      simpa using hsub
    have hprev_S : prev ∈ S := hl prev (by simp)
    have hlast_S : last ∈ S := hl last (by simp)
    have hc_lt : cancel prev.toWord last.toWord < prev.toWord.length ∧
        cancel prev.toWord last.toWord < last.toWord.length :=
      h_pair prev hprev_S last hlast_S h_prev_last_ne
    have h_sum_lt : c_pp + cancel prev.toWord last.toWord < prev.toWord.length := by
      cases hys : ys.getLast? with
      | none => simp only [c_pp, hys, zero_add]; exact hc_lt.1
      | some p =>
        simp only [c_pp, hys]
        have hp_S : p ∈ S := by
          have : p ∈ ys := List.mem_of_getLast? hys
          exact hl p (by simp [this])
        have hp_prev_ne : p * prev ≠ 1 := by
          exact (List.isChain_append.mp hys_chain).2.2 p hys prev rfl
        exact h_triple p hp_S prev hprev_S last hlast_S hp_prev_ne h_prev_last_ne
    -- Now compute cancel ((ys ++ [prev]).prod).toWord last.toWord = cancel prev.toWord last.toWord
    set wP := (ys ++ [prev]).prod
    have h_suf : prev.toWord.drop c_pp <:+ wP.toWord := h_ih.2.1
    obtain ⟨pref, hpref⟩ := h_suf
    have h_cancel_eq : cancel wP.toWord last.toWord = cancel prev.toWord last.toWord := by
      simp only [cancel]
      rw [← hpref, invRev_append]
      have h_lt1 : commonPrefix (FreeGroup.invRev (prev.toWord.drop c_pp)) last.toWord =
          commonPrefix (FreeGroup.invRev prev.toWord) last.toWord := by
        have hsplit : prev.toWord = prev.toWord.take c_pp ++ prev.toWord.drop c_pp :=
          (List.take_append_drop _ _).symm
        conv_rhs => rw [hsplit, invRev_append]
        symm
        apply commonPrefix_append_of_lt
        rw [invRev_length, List.length_drop]
        have mono : ∀ (A C B : List (Fin 2 × Bool)),
            commonPrefix A B ≤ commonPrefix (A ++ C) B := by
          intro A C B
          induction A generalizing B with
          | nil => simp [commonPrefix]
          | cons a as ihA =>
            cases B with
            | nil => simp [commonPrefix]
            | cons b bs =>
              simp only [List.cons_append, commonPrefix]
              split <;> simp [ihA bs]
        have hm := mono (FreeGroup.invRev (prev.toWord.drop c_pp))
          (FreeGroup.invRev (prev.toWord.take c_pp)) last.toWord
        rw [← invRev_append, List.take_append_drop] at hm
        exact lt_of_le_of_lt hm (show cancel prev.toWord last.toWord < prev.toWord.length - c_pp by omega)
      rw [← h_lt1]
      apply commonPrefix_append_of_lt
      rw [h_lt1, invRev_length, List.length_drop]
      change cancel prev.toWord last.toWord < prev.toWord.length - c_pp
      omega
    have hprod_eq : ((ys ++ [prev]) ++ [last]).prod = wP * last := by simp [wP, mul_assoc]
    simp only [List.getLast?_concat]
    refine ⟨hc_lt.2, ?_, ?_⟩
    · rw [hprod_eq, toWord_mul_eq, h_cancel_eq]
      exact List.suffix_append _ _
    · rw [hprod_eq, toWord_mul_length, h_cancel_eq]
      simp only [List.length_append, List.length_singleton]
      have hlen_ih := h_ih.2.2
      omega

set_option maxHeartbeats 5000000 in
theorem nielsen_equivComm (u v : F2) (hgen : Subgroup.closure ({u, v} : Set F2) = ⊤) :
    EquivComm u v := by
  suffices ∀ n (u v : F2), u.toWord.length + v.toWord.length ≤ n →
      Subgroup.closure ({u, v} : Set F2) = ⊤ → EquivComm u v from
    this (u.toWord.length + v.toWord.length) u v le_rfl hgen
  intro n
  induction n with
  | zero =>
    intro u v hlen hgen
    have ⟨hu, _⟩ := ne_one_of_closure_eq_top hgen
    have : u.toWord = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact absurd (FreeGroup.toWord_eq_nil_iff.mp this) hu
  | succ n ih =>
    intro u v hlen hgen
    have ⟨hu_ne1, hv_ne1⟩ := ne_one_of_closure_eq_top hgen
    -- Check if any elementary Nielsen move strictly reduces length
    by_cases h1 : (u * v).toWord.length < u.toWord.length
    · exact equivComm_mul_right (ih (u * v) v (by omega) (closure_mul_right hgen))
    by_cases h2 : (v * u).toWord.length < u.toWord.length
    · exact equivComm_mul_left (ih (v * u) v (by omega) (closure_mul_left hgen))
    by_cases h3 : (u * v⁻¹).toWord.length < u.toWord.length
    · exact equivComm_inv_right (equivComm_mul_right (ih (u * v⁻¹) v⁻¹
        (by rw [FreeGroup.toWord_inv, invRev_length]; omega)
        (closure_mul_right (closure_swap (closure_inv_left (closure_swap hgen))))))
    by_cases h4 : (v⁻¹ * u).toWord.length < u.toWord.length
    · exact equivComm_inv_right (equivComm_mul_left (ih (v⁻¹ * u) v⁻¹
        (by rw [FreeGroup.toWord_inv, invRev_length]; omega)
        (closure_mul_left (closure_swap (closure_inv_left (closure_swap hgen))))))
    by_cases h5 : (v * u).toWord.length < v.toWord.length
    · exact equivComm_swap (equivComm_mul_right (ih (v * u) u (by omega)
        (closure_mul_right (closure_swap hgen))))
    by_cases h6 : (u * v).toWord.length < v.toWord.length
    · exact equivComm_swap (equivComm_mul_left (ih (u * v) u (by omega)
        (closure_mul_left (closure_swap hgen))))
    by_cases h7 : (v * u⁻¹).toWord.length < v.toWord.length
    · exact equivComm_inv_left (equivComm_swap (equivComm_mul_right (ih (v * u⁻¹) u⁻¹
        (by rw [FreeGroup.toWord_inv, invRev_length]; omega)
        (closure_mul_right (closure_swap (closure_inv_left hgen))))))
    by_cases h8 : (u⁻¹ * v).toWord.length < v.toWord.length
    · exact equivComm_inv_left (equivComm_swap (equivComm_mul_left (ih (u⁻¹ * v) u⁻¹
        (by rw [FreeGroup.toWord_inv, invRev_length]; omega)
        (closure_mul_left (closure_swap (closure_inv_left hgen))))))
    push_neg at h1 h2 h3 h4 h5 h6 h7 h8
    -- Now every pair in S = {u, u⁻¹, v, v⁻¹} has 2 * cancel(a, b) ≤ min(|a|, |b|)
    let S : Set F2 := {u, u⁻¹, v, v⁻¹}
    have hS_inv : ∀ g ∈ S, g⁻¹ ∈ S := by
      rintro g (rfl | rfl | rfl | rfl) <;> simp [S]
    have hS_ne1 : ∀ g ∈ S, g ≠ 1 := by
      rintro g (rfl | rfl | rfl | rfl)
      · exact hu_ne1
      · exact inv_ne_one.mpr hu_ne1
      · exact hv_ne1
      · exact inv_ne_one.mpr hv_ne1
    have h_cancel_bound : ∀ a ∈ S, ∀ b ∈ S, a * b ≠ 1 →
        2 * cancel a.toWord b.toWord ≤ a.toWord.length ∧
        2 * cancel a.toWord b.toWord ≤ b.toWord.length := by
      intro a ha b hb hab
      have hlen_ab := toWord_mul_length a b
      have hu_pos := two_mul_cancel_self_lt hu_ne1
      have hv_pos := two_mul_cancel_self_lt hv_ne1
      have hlen_inv : ∀ z : F2, z⁻¹.toWord.length = z.toWord.length := fun z => by
        rw [FreeGroup.toWord_inv, invRev_length]
      have hinv_cancel : ∀ x y : F2, cancel y⁻¹.toWord x⁻¹.toWord = cancel x.toWord y.toWord :=
        fun x y => by rw [FreeGroup.toWord_inv, FreeGroup.toWord_inv, cancel_invRev]
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> subst a <;> subst b
      · have := two_mul_cancel_self_lt hu_ne1; omega
      · exact absurd (mul_inv_cancel u) hab
      · omega
      · have := toWord_mul_length u v⁻¹; have := hlen_inv v
        have hlen_vi : (v * u⁻¹).toWord.length = (u * v⁻¹).toWord.length := by
          have : (u * v⁻¹)⁻¹ = v * u⁻¹ := by group
          rw [← this, hlen_inv]
        omega
      · exact absurd (inv_mul_cancel u) hab
      · have := two_mul_cancel_self_lt (inv_ne_one.mpr hu_ne1); omega
      · have := toWord_mul_length u⁻¹ v; have := hlen_inv u
        have hlen_iv : (v⁻¹ * u).toWord.length = (u⁻¹ * v).toWord.length := by
          have : (u⁻¹ * v)⁻¹ = v⁻¹ * u := by group
          rw [← this, hlen_inv]
        omega
      · have := hinv_cancel v u; have := toWord_mul_length v u; have := hlen_inv u; have := hlen_inv v
        omega
      · omega
      · have := toWord_mul_length v u⁻¹; have := hlen_inv u
        have hlen_iv : (u * v⁻¹).toWord.length = (v * u⁻¹).toWord.length := by
          have : (v * u⁻¹)⁻¹ = u * v⁻¹ := by group
          rw [← this, hlen_inv]
        omega
      · have := two_mul_cancel_self_lt hv_ne1; omega
      · exact absurd (mul_inv_cancel v) hab
      · have := toWord_mul_length v⁻¹ u; have := hlen_inv v
        have hlen_iv : (u⁻¹ * v).toWord.length = (v⁻¹ * u).toWord.length := by
          have : (v⁻¹ * u)⁻¹ = u⁻¹ * v := by group
          rw [← this, hlen_inv]
        omega
      · have := hinv_cancel u v; have := toWord_mul_length u v; have := hlen_inv u; have := hlen_inv v
        omega
      · exact absurd (inv_mul_cancel v) hab
      · have := two_mul_cancel_self_lt (inv_ne_one.mpr hv_ne1); omega
    -- Check if any triple violates cancel(a, b) + cancel(b, c) < |b|
    by_cases htriple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b ≠ 1 → b * c ≠ 1 →
        cancel a.toWord b.toWord + cancel b.toWord c.toWord < b.toWord.length
    · -- No triple cancels all of b! Then every reduced product in S has length ≥ list length.
      have h_pair : ∀ a ∈ S, ∀ b ∈ S, a * b ≠ 1 →
          cancel a.toWord b.toWord < a.toWord.length ∧ cancel a.toWord b.toWord < b.toWord.length := by
        intro a ha b hb hab
        have ⟨h_a, h_b⟩ := h_cancel_bound a ha b hb hab
        have ha_pos : 0 < a.toWord.length := by
          by_contra h0; exact hS_ne1 a ha (FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega)))
        have hb_pos : 0 < b.toWord.length := by
          by_contra h0; exact hS_ne1 b hb (FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega)))
        omega
      have hS_closure : Subgroup.closure S = ⊤ := by
        rw [eq_top_iff, ← hgen, Subgroup.closure_le]
        rintro z (rfl | rfl)
        · exact Subgroup.subset_closure (Or.inl rfl)
        · exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      have hx_mem : x0 ∈ Subgroup.closure S := by rw [hS_closure]; trivial
      have hy_mem : y0 ∈ Subgroup.closure S := by rw [hS_closure]; trivial
      obtain ⟨lx, hlx_S, hlx_ch, hlx_prod⟩ := list_reduce_generators hS_inv
        (fun h => hS_ne1 1 h rfl) hx_mem
      obtain ⟨ly, hly_S, hly_ch, hly_prod⟩ := list_reduce_generators hS_inv
        (fun h => hS_ne1 1 h rfl) hy_mem
      have hlx_ne : lx ≠ [] := by
        rintro rfl; simp at hlx_prod
      have hly_ne : ly ≠ [] := by
        rintro rfl; simp at hly_prod
      have hlx_len : lx.length ≤ 1 := by
        have := chain_prod_length hS_ne1 htriple h_pair lx hlx_S hlx_ch hlx_ne
        rw [hlx_prod] at this; simpa [x0] using this
      have hly_len : ly.length ≤ 1 := by
        have := chain_prod_length hS_ne1 htriple h_pair ly hly_S hly_ch hly_ne
        rw [hly_prod] at this; simpa [y0] using this
      have hxS : x0 ∈ S := by
        cases lx with
        | nil => exact absurd rfl hlx_ne
        | cons a as =>
          cases as with
          | nil => simp at hlx_prod; rw [← hlx_prod]; exact hlx_S a (by simp)
          | cons _ _ => simp at hlx_len
      have hyS : y0 ∈ S := by
        cases ly with
        | nil => exact absurd rfl hly_ne
        | cons a as =>
          cases as with
          | nil => simp at hly_prod; rw [← hly_prod]; exact hly_S a (by simp)
          | cons _ _ => simp at hly_len
      -- Now x0, y0 ∈ {u, u⁻¹, v, v⁻¹}, so {u, v} = {x0^±1, y0^±1}
      have hxy_ne : x0 ≠ y0 := by decide
      have hxyi_ne : x0 ≠ y0⁻¹ := by decide
      have hxiy_ne : x0⁻¹ ≠ y0 := by decide
      have hxiyi_ne : x0⁻¹ ≠ y0⁻¹ := by decide
      have hbase : EquivComm x0 y0 := ⟨1, Or.inl (by group)⟩
      have eq_inv_of_eq_inv {a b : F2} (h : a⁻¹ = b) : a = b⁻¹ := inv_eq_iff_eq_inv.mp h
      rcases hxS with rfl | hxu | rfl | hxv <;> rcases hyS with hyu | hyui | hyv | hyvi
      · exact absurd hyu.symm hxy_ne
      · exact absurd (inv_eq_iff_eq_inv.mp hyui.symm) hxyi_ne
      · subst hyv; exact hbase
      · have hv_eq : v = y0⁻¹ := eq_inv_of_eq_inv hyvi.symm
        rw [hv_eq]; exact equivComm_inv_right (by simpa using hbase)
      · have hu_eq : u = x0⁻¹ := eq_inv_of_eq_inv hxu.symm
        rw [hu_eq] at hyu; exact absurd hyu.symm hxiy_ne
      · have hu_eq : u = x0⁻¹ := eq_inv_of_eq_inv hxu.symm
        rw [hu_eq, inv_inv] at hyui; exact absurd hyui.symm hxy_ne
      · have hu_eq : u = x0⁻¹ := eq_inv_of_eq_inv hxu.symm
        subst hyv; rw [hu_eq]; exact equivComm_inv_left (by simpa using hbase)
      · have hu_eq : u = x0⁻¹ := eq_inv_of_eq_inv hxu.symm
        have hv_eq : v = y0⁻¹ := eq_inv_of_eq_inv hyvi.symm
        rw [hu_eq, hv_eq]; exact equivComm_inv_left (equivComm_inv_right (by simpa using hbase))
      · subst hyu; exact equivComm_swap hbase
      · have hu_eq : u = y0⁻¹ := eq_inv_of_eq_inv hyui.symm
        rw [hu_eq]; exact equivComm_inv_left (equivComm_swap (by simpa using hbase))
      · exact absurd hyv.symm hxy_ne
      · exact absurd (inv_eq_iff_eq_inv.mp hyvi.symm) hxyi_ne
      · have hv_eq : v = x0⁻¹ := eq_inv_of_eq_inv hxv.symm
        subst hyu; rw [hv_eq]; exact equivComm_inv_right (equivComm_swap (by simpa using hbase))
      · have hv_eq : v = x0⁻¹ := eq_inv_of_eq_inv hxv.symm
        have hu_eq : u = y0⁻¹ := eq_inv_of_eq_inv hyui.symm
        rw [hu_eq, hv_eq]; exact equivComm_inv_left (equivComm_inv_right (equivComm_swap (by simpa using hbase)))
      · have hv_eq : v = x0⁻¹ := eq_inv_of_eq_inv hxv.symm
        rw [hv_eq] at hyv; exact absurd hyv.symm hxiy_ne
      · have hv_eq : v = x0⁻¹ := eq_inv_of_eq_inv hxv.symm
        rw [hv_eq, inv_inv] at hyvi; exact absurd hyvi.symm hxy_ne
    · -- Some triple (a, b, c) has cancel(a, b) + cancel(b, c) ≥ |b|.
      -- Then b is even length 2k, cancel(a,b) = cancel(b,c) = k, and a = c ∈ other generator!
      push_neg at htriple
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hsum⟩ := htriple
      have ⟨hab_l, hab_r⟩ := h_cancel_bound a ha b hb hab
      have ⟨hbc_l, hbc_r⟩ := h_cancel_bound b hb c hc hbc
      have hcab_eq : 2 * cancel a.toWord b.toWord = b.toWord.length := by omega
      have hcbc_eq : 2 * cancel b.toWord c.toWord = b.toWord.length := by omega
      have ha_ne_b : a ≠ b := by
        rintro rfl; have := two_mul_cancel_self_lt (hS_ne1 a ha); omega
      have hc_ne_b : c ≠ b := by
        rintro rfl; have := two_mul_cancel_self_lt (hS_ne1 c hc); omega
      have ha_ne_bi : a ≠ b⁻¹ := fun h => hab (by rw [h, inv_mul_cancel])
      have hc_ne_bi : c ≠ b⁻¹ := fun h => hbc (by rw [h, mul_inv_cancel])
      -- Helper: if w₁, w₂ are in the same generator (w₁ = w₂⁻¹ impossible, so w₁ = w₂)
      -- and we have a pair (w_mid, w_side) with 2*cancel(w_side, w_mid) = |w_mid| and
      -- 2*cancel(w_mid, w_side) = |w_mid|, we can conjugate (w_mid, w_side * w_mid) to reduce length!
      have h_reduce_conj : ∀ (p q : F2),
          Subgroup.closure ({p, q} : Set F2) = ⊤ →
          p.toWord.length + q.toWord.length = u.toWord.length + v.toWord.length →
          p ≠ 1 → q ≠ 1 → p * q ≠ 1 →
          2 * cancel q.toWord p.toWord = p.toWord.length →
          2 * cancel p.toWord q.toWord = p.toWord.length →
          2 * cancel q.toWord p.toWord ≤ q.toWord.length →
          EquivComm p q := by
        intro p q hpq_gen hpq_len hp1 hq1 hpq1 hc1 hc2 hcle
        set k := cancel p.toWord q.toWord
        have hk_pos : 0 < k := by
          have : 0 < p.toWord.length := by
            by_contra h0; exact hp1 (FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega)))
          omega
        have hp_len : p.toWord.length = 2 * k := by omega
        have hc1_eq : cancel q.toWord p.toWord = k := by omega
        -- Write p = p₁ * p₂ where p₁ = mk (p.toWord.take k), p₂ = mk (p.toWord.drop k)
        let p₁ : F2 := FreeGroup.mk (p.toWord.take k)
        let p₂ : F2 := FreeGroup.mk (p.toWord.drop k)
        have hp_eq : p = p₁ * p₂ := by
          rw [← mk_append, List.take_append_drop, FreeGroup.mk_toWord]
        -- Since cancel q p = k, q ends with invRev (p.toWord.take k) = p₁⁻¹
        have hq_end : q.toWord.drop (q.toWord.length - k) = FreeGroup.invRev (p.toWord.take k) := by
          have ht := take_eq_of_commonPrefix (FreeGroup.invRev q.toWord) p.toWord
          rw [← cancel, hc1_eq, invRev_take_eq_drop] at ht
          rw [← ht, invRev_invRev]
        -- Since cancel p q = k, q starts with invRev (p.toWord.drop (2k - k)) = p₂⁻¹
        have hq_start : q.toWord.take k = FreeGroup.invRev (p.toWord.drop k) := by
          have ht := take_eq_of_commonPrefix (FreeGroup.invRev p.toWord) q.toWord
          rw [← cancel, invRev_take_eq_drop] at ht
          have hsub : p.toWord.length - k = k := by omega
          rw [hsub] at ht
          exact ht.symm
        -- Check q.toWord.length > 2 * k (if = 2 * k, then q = p₂⁻¹ * p₁⁻¹ = p⁻¹, impossible!)
        have hq_gt : 2 * k < q.toWord.length := by
          by_contra hle
          have hq_eq_2k : q.toWord.length = 2 * k := by omega
          have hq_split : q.toWord = q.toWord.take k ++ q.toWord.drop k :=
            (List.take_append_drop k q.toWord).symm
          have hq_eq : q = p⁻¹ := by
            have hend : q.toWord.drop k = FreeGroup.invRev (p.toWord.take k) := by
              have hh : q.toWord.length - k = k := by omega
              rwa [hh] at hq_end
            rw [← FreeGroup.mk_toWord (x := q), hq_split, hq_start, hend, mk_append]
            conv_rhs => rw [hp_eq, mul_inv_rev]
            rfl
          exact hpq1 (by rw [hq_eq, mul_inv_cancel])
        -- Now conjugate (p, q * p) by p₂:
        -- p₂ * p * p₂⁻¹ = p₂ * p₁, length ≤ 2k = |p|
        -- p₂ * (q * p) * p₂⁻¹ = p₂ * q * p₁:
        -- q = p₂⁻¹ * m * p₁⁻¹, so p₂ * q * p₁ = m, length = |q| - 2k < |q|!
        let m_list := (q.toWord.drop k).take (q.toWord.length - 2 * k)
        let m : F2 := FreeGroup.mk m_list
        have hq_decomp : q = p₂⁻¹ * m * p₁⁻¹ := by
          have hsplit1 : q.toWord = q.toWord.take k ++ q.toWord.drop k :=
            (List.take_append_drop k q.toWord).symm
          have hsplit2 : q.toWord.drop k = m_list ++ q.toWord.drop (q.toWord.length - k) := by
            have := (List.take_append_drop (q.toWord.length - 2 * k) (q.toWord.drop k)).symm
            rw [List.drop_drop, show k + (q.toWord.length - 2 * k) = q.toWord.length - k by omega] at this
            exact this
          rw [← FreeGroup.mk_toWord (x := q), hsplit1, hsplit2, hq_start, hq_end,
            ← List.append_assoc, mk_append, mk_append]
          rfl
        have hm_len : m.toWord.length ≤ q.toWord.length - 2 * k := by
          have hsub : m.toWord.length ≤ m_list.length := by
            rw [FreeGroup.toWord_mk]
            exact reduce_length_le _
          have : m_list.length = q.toWord.length - 2 * k := by
            simp [m_list, List.length_take, List.length_drop]; omega
          omega
        have hp'_len : (p₂ * p * p₂⁻¹).toWord.length ≤ 2 * k := by
          have : p₂ * p * p₂⁻¹ = p₂ * p₁ := by rw [hp_eq]; group
          rw [this, toWord_mul_length]
          have h1 : p₂.toWord.length ≤ (p.toWord.drop k).length := by
            rw [FreeGroup.toWord_mk]; exact reduce_length_le _
          have h2 : p₁.toWord.length ≤ (p.toWord.take k).length := by
            rw [FreeGroup.toWord_mk]; exact reduce_length_le _
          simp only [List.length_drop, List.length_take] at h1 h2
          omega
        have hqp'_eq : p₂ * (q * p) * p₂⁻¹ = m := by
          rw [hq_decomp, hp_eq]; group
        have hsum_lt : (p₂ * p * p₂⁻¹).toWord.length + (p₂ * (q * p) * p₂⁻¹).toWord.length ≤ n := by
          rw [hqp'_eq]; omega
        have hgen' : Subgroup.closure ({p₂ * p * p₂⁻¹, p₂ * (q * p) * p₂⁻¹} : Set F2) = ⊤ :=
          closure_conj p₂ (closure_swap (closure_mul_right (closure_swap hpq_gen)))
        exact equivComm_swap (equivComm_mul_right (equivComm_swap
          (equivComm_conj p₂ (ih _ _ hsum_lt hgen'))))
      -- Also rule out a = c⁻¹: if a = c⁻¹, then cancel(c⁻¹, b) = k and cancel(b, c) = k
      -- means b starts with c's initial segment AND b ends with its inverse,
      -- so b = p₁ * p₁⁻¹ = 1, contradiction!
      have h_not_inv : a ≠ c⁻¹ := by
        rintro rfl
        have ht1 := take_eq_of_commonPrefix (FreeGroup.invRev c⁻¹.toWord) b.toWord
        have ht2 := take_eq_of_commonPrefix (FreeGroup.invRev b.toWord) c.toWord
        rw [← cancel] at ht1 ht2
        have hc_eq : cancel c⁻¹.toWord b.toWord = cancel b.toWord c.toWord := by omega
        rw [hc_eq, FreeGroup.toWord_inv, invRev_invRev] at ht1
        set k := cancel b.toWord c.toWord
        rw [invRev_take_eq_drop] at ht2
        have hsub : b.toWord.length - k = k := by omega
        rw [hsub] at ht2
        -- Now b.toWord.take k = c.toWord.take k = invRev (b.toWord.drop k)!
        have h1 : b.toWord.take k = FreeGroup.invRev (b.toWord.drop k) := ht1.symm.trans ht2.symm
        have h2 : b = 1 := by
          rw [← FreeGroup.mk_toWord (x := b), ← List.take_append_drop k b.toWord, h1, mk_append]
          change (FreeGroup.mk (b.toWord.drop k))⁻¹ * FreeGroup.mk (b.toWord.drop k) = 1
          exact inv_mul_cancel _
        exact hS_ne1 b hb h2
      -- Therefore a = c! Dispatch on the 4 cases of (b, a) ∈ S × S
      have hlen_inv : ∀ z : F2, z⁻¹.toWord.length = z.toWord.length := fun z => by
        rw [FreeGroup.toWord_inv, invRev_length]
      have ha_eq_c : a = c := by
        rcases hb with rfl | rfl | rfl | rfl <;>
        rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd rfl ha_ne_b
        | exact absurd rfl hc_ne_b
        | exact absurd rfl ha_ne_bi
        | exact absurd rfl hc_ne_bi
        | exact absurd (inv_inv _).symm ha_ne_bi
        | exact absurd (inv_inv _).symm hc_ne_bi
        | exact absurd rfl h_not_inv
        | exact absurd (inv_inv _).symm h_not_inv
      subst c
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases hb with hb|hb|hb|hb <;> rcases ha with ha|ha|ha|ha <;> subst b <;> subst a
      · exact absurd rfl ha_ne_b
      · exact absurd rfl ha_ne_bi
      · exact h_reduce_conj u v hgen rfl hu_ne1 hv_ne1 hbc hcab_eq hcbc_eq hab_l
      · exact equivComm_inv_right (h_reduce_conj u v⁻¹
          (closure_swap (closure_inv_left (closure_swap hgen)))
          (by rw [hlen_inv]) hu_ne1 (inv_ne_one.mpr hv_ne1) hbc hcab_eq hcbc_eq hab_l)
      · exact absurd (inv_inv u).symm ha_ne_bi
      · exact absurd rfl ha_ne_b
      · exact equivComm_inv_left (h_reduce_conj u⁻¹ v
          (closure_inv_left hgen)
          (by rw [hlen_inv]) (inv_ne_one.mpr hu_ne1) hv_ne1 hbc hcab_eq hcbc_eq hab_l)
      · exact equivComm_inv_left (equivComm_inv_right (h_reduce_conj u⁻¹ v⁻¹
          (closure_inv_left (closure_swap (closure_inv_left (closure_swap hgen))))
          (by rw [hlen_inv, hlen_inv]) (inv_ne_one.mpr hu_ne1) (inv_ne_one.mpr hv_ne1) hbc hcab_eq hcbc_eq hab_l))
      · exact equivComm_swap (h_reduce_conj v u (closure_swap hgen) (add_comm _ _) hv_ne1 hu_ne1 hbc hcab_eq hcbc_eq hab_l)
      · exact equivComm_inv_left (equivComm_swap (h_reduce_conj v u⁻¹
          (closure_swap (closure_inv_left hgen))
          (by rw [hlen_inv, add_comm]) hv_ne1 (inv_ne_one.mpr hu_ne1) hbc hcab_eq hcbc_eq hab_l))
      · exact absurd rfl ha_ne_b
      · exact absurd rfl ha_ne_bi
      · exact equivComm_inv_right (equivComm_swap (h_reduce_conj v⁻¹ u
          (closure_inv_left (closure_swap hgen))
          (by rw [hlen_inv, add_comm]) (inv_ne_one.mpr hv_ne1) hu_ne1 hbc hcab_eq hcbc_eq hab_l))
      · exact equivComm_inv_left (equivComm_inv_right (equivComm_swap (h_reduce_conj v⁻¹ u⁻¹
          (closure_inv_left (closure_swap (closure_inv_left hgen)))
          (by rw [hlen_inv, hlen_inv, add_comm]) (inv_ne_one.mpr hv_ne1) (inv_ne_one.mpr hu_ne1) hbc hcab_eq hcbc_eq hab_l)))
      · exact absurd (inv_inv _).symm ha_ne_bi
      · exact absurd rfl ha_ne_b

lemma aut_commutator_conj (α : MulAut F2) :
    ∃ g : F2, α commXY = g * commXY * g⁻¹ ∨ α commXY = g * commXY⁻¹ * g⁻¹ := by
  have hgen : Subgroup.closure ({α x0, α y0} : Set F2) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : α.symm w ∈ Subgroup.closure ({x0, y0} : Set F2) := by
      have : Subgroup.closure ({x0, y0} : Set F2) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        suffices ∀ u : F2, u ∈ Subgroup.closure ({x0, y0} : Set F2) from this z
        intro u
        induction u using FreeGroup.induction_on with
        | C1 => exact one_mem _
        | of i =>
          fin_cases i
          · exact Subgroup.subset_closure (Or.inl rfl)
          · exact Subgroup.subset_closure (Or.inr rfl)
        | inv_of i =>
          fin_cases i
          · exact inv_mem (Subgroup.subset_closure (Or.inl rfl))
          · exact inv_mem (Subgroup.subset_closure (Or.inr rfl))
        | mul a b ha hb => exact mul_mem ha hb
      rw [this]; trivial
    have hmap : ∀ z ∈ Subgroup.closure ({x0, y0} : Set F2),
        α z ∈ Subgroup.closure ({α x0, α y0} : Set F2) := by
      intro z hz
      refine Subgroup.closure_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_mul]; exact mul_mem ha hb)
        (fun a _ ha => by rw [map_inv]; exact inv_mem ha) hz
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr rfl)
    simpa using hmap (α.symm w) hw
  have h := nielsen_equivComm (α x0) (α y0) hgen
  simpa [EquivComm, commXY, map_mul, map_inv] using h

/-! Section 2: The 5-adic automorphism `phi5 : AutF2Hat` -/

abbrev etaF2 (g : F2) : F2Hat := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of F2) g

lemma etaF2_mul (a b : F2) : etaF2 (a * b) = etaF2 a * etaF2 b := rfl
lemma etaF2_one : etaF2 1 = 1 := rfl
lemma etaF2_inv (a : F2) : etaF2 a⁻¹ = (etaF2 a)⁻¹ := by
  exact map_inv (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom a

lemma lift_eta_apply {P : ProfiniteGrp.{0}} (f : F2 →* P) (g : F2) :
    (ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom f)) (etaF2 g) = f g := by
  have h := ProfiniteGrp.ProfiniteCompletion.lift_eta (GrpCat.ofHom f)
  exact ConcreteCategory.congr_hom h g

lemma expMod5_coprime {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (5 ^ (n.factorization 5)) (n / 5 ^ (n.factorization 5)) :=
  Nat.Coprime.pow_left _ (Nat.coprime_ordCompl (by decide) hn)

/-- Compute an integer `k` with `k ≡ r [MOD 5^c]` and `k ≡ 1 [MOD m]` where `n = 5^c * m`, `5 ∤ m`. -/
def expMod5 (n : ℕ) (r : ℕ → ℕ) : ℕ :=
  if hn : n = 0 then 0
  else
    let c := n.factorization 5
    let p := 5 ^ c
    let m := n / p
    (Nat.chineseRemainder (expMod5_coprime hn) (r c % p) (1 % m)).1

lemma expMod5_mod_pow {n : ℕ} (hn : n ≠ 0) (r : ℕ → ℕ) :
    expMod5 n r ≡ r (n.factorization 5) [MOD 5 ^ (n.factorization 5)] := by
  unfold expMod5
  simp only [hn, ↓reduceDIte]
  exact ((Nat.chineseRemainder (expMod5_coprime hn)
    (r (n.factorization 5) % 5 ^ n.factorization 5)
    (1 % (n / 5 ^ n.factorization 5))).2.1).trans (Nat.mod_modEq _ _)

lemma expMod5_mod_coprime {n : ℕ} (hn : n ≠ 0) (r : ℕ → ℕ) :
    expMod5 n r ≡ 1 [MOD n / 5 ^ (n.factorization 5)] := by
  unfold expMod5
  simp only [hn, ↓reduceDIte]
  exact ((Nat.chineseRemainder (expMod5_coprime hn)
    (r (n.factorization 5) % 5 ^ n.factorization 5)
    (1 % (n / 5 ^ n.factorization 5))).2.2).trans (Nat.mod_modEq _ _)

lemma expMod5_dvd_congr {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hdvd : n₁ ∣ n₂)
    (r : ℕ → ℕ) (hr : ∀ c₁ c₂, c₁ ≤ c₂ → r c₂ ≡ r c₁ [MOD 5 ^ c₁]) :
    expMod5 n₂ r ≡ expMod5 n₁ r [MOD n₁] := by
  set c₁ := n₁.factorization 5
  set c₂ := n₂.factorization 5
  have hc : c₁ ≤ c₂ := Nat.factorization_le_iff_dvd hn₁ hn₂ |>.mpr hdvd 5
  have hp1_dvd_p2 : 5 ^ c₁ ∣ 5 ^ c₂ := Nat.pow_dvd_pow 5 hc
  have hm1_dvd_m2 : n₁ / 5 ^ c₁ ∣ n₂ / 5 ^ c₂ := by
    have h1 : 5 ^ c₁ * (n₁ / 5 ^ c₁) = n₁ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ 5)
    have h2 : 5 ^ c₂ * (n₂ / 5 ^ c₂) = n₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ 5)
    have hcop : Nat.Coprime (5 ^ c₂) (n₁ / 5 ^ c₁) :=
      Nat.Coprime.pow_left c₂ (Nat.coprime_ordCompl (by decide) hn₁)
    have h3 : n₁ / 5 ^ c₁ ∣ 5 ^ c₂ * (n₂ / 5 ^ c₂) := by
      rw [h2]; exact (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n₁ 5)).trans hdvd
    exact hcop.symm.dvd_of_dvd_mul_left h3
  have hmod_p : expMod5 n₂ r ≡ expMod5 n₁ r [MOD 5 ^ c₁] := by
    have h2 := (expMod5_mod_pow hn₂ r).of_dvd hp1_dvd_p2
    have h1 := expMod5_mod_pow hn₁ r
    exact h2.trans ((hr c₁ c₂ hc).trans h1.symm)
  have hmod_m : expMod5 n₂ r ≡ expMod5 n₁ r [MOD n₁ / 5 ^ c₁] := by
    have h2 := (expMod5_mod_coprime hn₂ r).of_dvd hm1_dvd_m2
    have h1 := expMod5_mod_coprime hn₁ r
    exact h2.trans h1.symm
  have hcop : Nat.Coprime (5 ^ c₁) (n₁ / 5 ^ c₁) :=
    Nat.Coprime.pow_left c₁ (Nat.coprime_ordCompl (by decide) hn₁)
  have hprod : 5 ^ c₁ * (n₁ / 5 ^ c₁) = n₁ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ 5)
  have hres := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_m⟩
  rwa [hprod] at hres

noncomputable def xPow5 (r : ℕ → ℕ) (hr : ∀ c₁ c₂, c₁ ≤ c₂ → r c₂ ≡ r c₁ [MOD 5 ^ c₁]) :
    F2Hat :=
  ⟨fun H =>
      let g : F2 ⧸ H.toSubgroup := QuotientGroup.mk x0
      g ^ expMod5 (orderOf g) r,
   by
     intro H₁ H₂ f
     dsimp only [ProfiniteGrp.ProfiniteCompletion.diagram,
       ProfiniteGrp.ProfiniteCompletion.finiteGrpDiagram, Functor.comp_obj, Functor.comp_map]
     set g₁ : F2 ⧸ H₁.toSubgroup := QuotientGroup.mk x0
     set g₂ : F2 ⧸ H₂.toSubgroup := QuotientGroup.mk x0
     let q : F2 ⧸ H₁.toSubgroup →* F2 ⧸ H₂.toSubgroup :=
       QuotientGroup.map H₁.toSubgroup H₂.toSubgroup (MonoidHom.id F2) f.le
     change q (g₁ ^ expMod5 (orderOf g₁) r) = g₂ ^ expMod5 (orderOf g₂) r
     rw [map_pow]
     have hqg : q g₁ = g₂ := rfl
     rw [hqg]
     have hfin₁ : Finite (F2 ⧸ H₁.toSubgroup) := inferInstance
     have hfin₂ : Finite (F2 ⧸ H₂.toSubgroup) := inferInstance
     have hn₁ : orderOf g₁ ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g₁)).ne'
     have hn₂ : orderOf g₂ ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g₂)).ne'
     have hdvd : orderOf g₂ ∣ orderOf g₁ := by
       rw [← hqg]; exact orderOf_map_dvd q g₁
     have hcongr := expMod5_dvd_congr hn₂ hn₁ hdvd r hr
     exact pow_eq_pow_iff_modEq.mpr hcongr⟩

lemma lift_xPow5_finite {G : Type} [Group G] [Finite G] (f : F2 →* G)
    (r : ℕ → ℕ) (hr : ∀ c₁ c₂, c₁ ≤ c₂ → r c₂ ≡ r c₁ [MOD 5 ^ c₁]) :
    (ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of G))
      (GrpCat.ofHom f)) (xPow5 r hr) =
      (f x0) ^ expMod5 (orderOf (f x0)) r := by
  let P : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of G)
  let H : FiniteIndexNormalSubgroup F2 := { toSubgroup := f.ker }
  have hpi : ∀ z : F2Hat,
      (ProfiniteGrp.ProfiniteCompletion.lift (P := P) (GrpCat.ofHom f)) z =
        QuotientGroup.kerLift f (z.1 H) := by
    intro z
    let qH : F2Hat ⟶ ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (F2 ⧸ H.toSubgroup)) :=
      (ProfiniteGrp.limitCone (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of F2))).π.app H
    let lH : ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (F2 ⧸ H.toSubgroup)) ⟶ P :=
      ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom (QuotientGroup.kerLift f))
    have heq : ProfiniteGrp.ProfiniteCompletion.lift (P := P) (GrpCat.ofHom f) = qH ≫ lH := by
      apply ProfiniteGrp.ProfiniteCompletion.lift_unique
      simp [ProfiniteGrp.ProfiniteCompletion.lift_eta]
      rfl
    rw [heq]
    rfl
  rw [hpi (xPow5 r hr)]
  dsimp only [xPow5]
  rw [map_pow]
  set gH : F2 ⧸ f.ker := QuotientGroup.mk x0
  have hlift_gH : QuotientGroup.kerLift f gH = f x0 := rfl
  have hord : orderOf gH = orderOf (f x0) := by
    rw [← hlift_gH]
    exact (orderOf_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f) gH).symm
  change (QuotientGroup.kerLift f gH) ^ expMod5 (orderOf gH) r = (f x0) ^ expMod5 (orderOf (f x0)) r
  rw [hlift_gH, hord]

def rTwo : ℕ → ℕ := fun _ => 2
def rInvTwo : ℕ → ℕ := fun c => (5 ^ c + 1) / 2

lemma rTwo_compat (c₁ c₂ : ℕ) (_ : c₁ ≤ c₂) : rTwo c₂ ≡ rTwo c₁ [MOD 5 ^ c₁] := rfl

lemma two_mul_rInvTwo (c : ℕ) : 2 * rInvTwo c = 5 ^ c + 1 := by
  unfold rInvTwo
  have hodd : Odd (5 ^ c) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hodd
  omega

lemma rInvTwo_compat (c₁ c₂ : ℕ) (h : c₁ ≤ c₂) : rInvTwo c₂ ≡ rInvTwo c₁ [MOD 5 ^ c₁] := by
  have h1 : 2 * rInvTwo c₂ ≡ 1 [MOD 5 ^ c₁] := by
    rw [two_mul_rInvTwo]
    have hdvd : 5 ^ c₁ ∣ 5 ^ c₂ := Nat.pow_dvd_pow 5 h
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.ModEq, Nat.mul_add_mod]
  have h2 : 2 * rInvTwo c₁ ≡ 1 [MOD 5 ^ c₁] := by
    rw [two_mul_rInvTwo, Nat.ModEq]
    simp
  have hmul : 2 * rInvTwo c₂ ≡ 2 * rInvTwo c₁ [MOD 5 ^ c₁] := h1.trans h2.symm
  have hcop : Nat.Coprime 2 (5 ^ c₁) := Nat.Coprime.pow_right c₁ (by decide)
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmul

noncomputable def xTwo : F2Hat := xPow5 rTwo rTwo_compat
noncomputable def xInvTwo : F2Hat := xPow5 rInvTwo rInvTwo_compat

noncomputable def phiFwdHom : F2Hat ⟶ F2Hat :=
  ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then xInvTwo else etaF2 y0)))

noncomputable def phiBwdHom : F2Hat ⟶ F2Hat :=
  ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then xTwo else etaF2 y0)))

lemma phiFwd_x0 : phiFwdHom (etaF2 x0) = xInvTwo :=
  (lift_eta_apply _ x0).trans (by simp [x0])

lemma phiFwd_y0 : phiFwdHom (etaF2 y0) = etaF2 y0 :=
  (lift_eta_apply _ y0).trans (by simp [y0])

lemma phiBwd_x0 : phiBwdHom (etaF2 x0) = xTwo :=
  (lift_eta_apply _ x0).trans (by simp [x0])

lemma phiBwd_y0 : phiBwdHom (etaF2 y0) = etaF2 y0 :=
  (lift_eta_apply _ y0).trans (by simp [y0])

lemma phi_comp_eq_id_aux (f g : F2Hat ⟶ F2Hat)
    (r₁ r₂ : ℕ → ℕ) (hr₁ : ∀ c₁ c₂, c₁ ≤ c₂ → r₁ c₂ ≡ r₁ c₁ [MOD 5 ^ c₁])
    (hr₂ : ∀ c₁ c₂, c₁ ≤ c₂ → r₂ c₂ ≡ r₂ c₁ [MOD 5 ^ c₁])
    (hprod : ∀ c, r₁ c * r₂ c ≡ 1 [MOD 5 ^ c])
    (hfx : f (etaF2 x0) = xPow5 r₁ hr₁) (hfy : f (etaF2 y0) = etaF2 y0)
    (hgx : g (etaF2 x0) = xPow5 r₂ hr₂) (hgy : g (etaF2 y0) = etaF2 y0) :
    f ≫ g = 𝟙 F2Hat := by
  apply ProfiniteGrp.ProfiniteCompletion.lift_unique
  ext i
  fin_cases i
  · change g (f (etaF2 x0)) = etaF2 x0
    rw [hfx]
    apply ProfiniteGrp.toLimit_injective F2Hat
    ext U
    let P := (ProfiniteGrp.diagram F2Hat).obj U
    have hfin : Finite P := by change Finite (F2Hat ⧸ U.toSubgroup); infer_instance
    let projU : F2Hat ⟶ P := ProfiniteGrp.proj U
    let h_hom : F2 →* P := (projU.hom.toMonoidHom.comp g.hom.toMonoidHom).comp
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom
    have h_eq : g ≫ projU = ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom h_hom) := by
      apply ProfiniteGrp.ProfiniteCompletion.lift_unique
      simp [ProfiniteGrp.ProfiniteCompletion.lift_eta]
      rfl
    change (g ≫ projU) (xPow5 r₁ hr₁) = projU (etaF2 x0)
    have h1' : (g ≫ projU) (xPow5 r₁ hr₁) = h_hom x0 ^ expMod5 (orderOf (h_hom x0)) r₁ := by
      rw [h_eq]; exact lift_xPow5_finite h_hom r₁ hr₁
    have h2' : h_hom x0 = projU (xPow5 r₂ hr₂) := by
      change projU (g (etaF2 x0)) = projU (xPow5 r₂ hr₂)
      rw [hgx]
    have h3' : projU (xPow5 r₂ hr₂) =
        (projU (etaF2 x0)) ^ expMod5 (orderOf (projU (etaF2 x0))) r₂ := by
      let h_eta : F2 →* P := projU.hom.toMonoidHom.comp
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom
      have hproj_eq : projU = ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom h_eta) := by
        apply ProfiniteGrp.ProfiniteCompletion.lift_unique
        simp [ProfiniteGrp.ProfiniteCompletion.lift_eta]
        rfl
      conv_lhs => rw [hproj_eq]
      exact lift_xPow5_finite h_eta r₂ hr₂
    rw [h1', h2', h3', ← pow_mul]
    set a : P := projU (etaF2 x0)
    set n := orderOf a
    have hn : n ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)).ne'
    have hord_eq : orderOf (a ^ expMod5 n r₂) = n := by
      rw [orderOf_pow]
      have hcop : Nat.Coprime n (expMod5 n r₂) := by
        set c := n.factorization 5
        have hprod_n : 5 ^ c * (n / 5 ^ c) = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 5)
        have hcop_l : Nat.Coprime (5 ^ c) (expMod5 n r₂) := by
          have hmod := expMod5_mod_pow hn r₂
          have hcop_r2 : Nat.Coprime (5 ^ c) (r₂ c) := by
            have hinv := hprod c
            rw [Nat.coprime_iff_gcd_eq_one]
            have hd1 : Nat.gcd (5 ^ c) (r₂ c) ∣ 5 ^ c := Nat.gcd_dvd_left _ _
            have hd2 : Nat.gcd (5 ^ c) (r₂ c) ∣ r₁ c * r₂ c :=
              (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)
            have hmod' : r₁ c * r₂ c ≡ 1 [MOD Nat.gcd (5 ^ c) (r₂ c)] := hinv.of_dvd hd1
            have h0 : r₁ c * r₂ c % Nat.gcd (5 ^ c) (r₂ c) = 0 := Nat.mod_eq_zero_of_dvd hd2
            rw [Nat.ModEq, h0] at hmod'
            exact Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero hmod'.symm)
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd (5 ^ c) (expMod5 n r₂) = Nat.gcd (5 ^ c) (r₂ c) := by
            rw [Nat.gcd_rec (5 ^ c) (expMod5 n r₂), Nat.gcd_rec (5 ^ c) (r₂ c),
              show expMod5 n r₂ % 5 ^ c = r₂ c % 5 ^ c from hmod]
          rw [hg]
          exact hcop_r2.gcd_eq_one
        have hcop_r : Nat.Coprime (n / 5 ^ c) (expMod5 n r₂) := by
          have hmod := expMod5_mod_coprime hn r₂
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
            show expMod5 n r₂ % (n / 5 ^ c) = 1 % (n / 5 ^ c) from hmod, ← Nat.gcd_rec]
          simp
        have hres := Nat.Coprime.mul_left hcop_l hcop_r
        rwa [hprod_n] at hres
      rw [hcop.gcd_eq_one, Nat.div_one]
    rw [hord_eq]
    have hmul_mod : expMod5 n r₂ * expMod5 n r₁ ≡ 1 [MOD n] := by
      set c := n.factorization 5
      have hprod_n : 5 ^ c * (n / 5 ^ c) = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 5)
      have hcop : Nat.Coprime (5 ^ c) (n / 5 ^ c) :=
        Nat.Coprime.pow_left c (Nat.coprime_ordCompl (by decide) hn)
      have hres : expMod5 n r₂ * expMod5 n r₁ ≡ 1 [MOD 5 ^ c * (n / 5 ^ c)] := by
        apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        constructor
        · have h1m := expMod5_mod_pow hn r₁
          have h2m := expMod5_mod_pow hn r₂
          calc expMod5 n r₂ * expMod5 n r₁ ≡ r₂ c * r₁ c [MOD 5 ^ c] := h2m.mul h1m
            _ = r₁ c * r₂ c := mul_comm _ _
            _ ≡ 1 [MOD 5 ^ c] := hprod c
        · have h1m := expMod5_mod_coprime hn r₁
          have h2m := expMod5_mod_coprime hn r₂
          simpa using h2m.mul h1m
      rwa [hprod_n] at hres
    simpa using (pow_eq_pow_iff_modEq (x := a)).mpr hmul_mod
  · change g (f (etaF2 y0)) = etaF2 y0
    rw [hfy, hgy]

noncomputable def phi5 : AutF2Hat :=
  have hfb : phiFwdHom ≫ phiBwdHom = 𝟙 F2Hat :=
    phi_comp_eq_id_aux phiFwdHom phiBwdHom rInvTwo rTwo rInvTwo_compat rTwo_compat
      (fun c => by dsimp [rTwo]; rw [mul_comm, two_mul_rInvTwo, Nat.ModEq]; simp)
      phiFwd_x0 phiFwd_y0 phiBwd_x0 phiBwd_y0
  have hbf : phiBwdHom ≫ phiFwdHom = 𝟙 F2Hat :=
    phi_comp_eq_id_aux phiBwdHom phiFwdHom rTwo rInvTwo rTwo_compat rInvTwo_compat
      (fun c => by dsimp [rTwo]; rw [two_mul_rInvTwo, Nat.ModEq]; simp)
      phiBwd_x0 phiBwd_y0 phiFwd_x0 phiFwd_y0
  ⟨{ toFun := phiFwdHom
     invFun := phiBwdHom
     left_inv := fun z => by
       have := congrArg (fun k : F2Hat ⟶ F2Hat => k z) hfb
       simpa [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply] using this
     right_inv := fun z => by
       have := congrArg (fun k : F2Hat ⟶ F2Hat => k z) hbf
       simpa [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply] using this
     map_mul' := map_mul phiFwdHom.hom },
   ⟨phiFwdHom.hom.continuous_toFun, phiBwdHom.hom.continuous_toFun⟩⟩

/-! Section 3: No subgroup of `SL 2 (ZMod m)` surjects onto `alternatingGroup (Fin 10)` -/


noncomputable def liftRangeOfKerLe {A B C : Type*} [Group A] [Group B] [Group C]
    (r : A →* B) (f : A →* C) (hker : r.ker ≤ f.ker) : r.range →* C :=
  have hwd : ∀ (y : r.range) (g : A), r g = y.1 → f y.2.choose = f g := fun y g hg => by
    have hmem : y.2.choose * g⁻¹ ∈ r.ker := by
      change r (y.2.choose * g⁻¹) = 1
      rw [map_mul, map_inv, y.2.choose_spec, hg, mul_inv_cancel]
    have hf1 : f (y.2.choose * g⁻¹) = 1 := hker hmem
    rwa [map_mul, map_inv, mul_inv_eq_one] at hf1
  { toFun := fun y => f y.2.choose
    map_one' := (hwd 1 1 (map_one r)).trans (map_one f)
    map_mul' := fun y₁ y₂ =>
      (hwd (y₁ * y₂) (y₁.2.choose * y₂.2.choose)
        (by rw [map_mul, y₁.2.choose_spec, y₂.2.choose_spec]; rfl)).trans (map_mul f _ _) }

lemma liftRangeOfKerLe_surjective {A B C : Type*} [Group A] [Group B] [Group C]
    (r : A →* B) (f : A →* C) (hker : r.ker ≤ f.ker) (hf : Function.Surjective f) :
    Function.Surjective (liftRangeOfKerLe r f hker) := by
  intro c
  obtain ⟨g, rfl⟩ := hf c
  refine ⟨⟨r g, g, rfl⟩, ?_⟩
  change f (⟨r g, g, rfl⟩ : r.range).2.choose = f g
  have hmem : (⟨r g, g, rfl⟩ : r.range).2.choose * g⁻¹ ∈ r.ker := by
    change r ((⟨r g, g, rfl⟩ : r.range).2.choose * g⁻¹) = 1
    rw [map_mul, map_inv, (⟨r g, g, rfl⟩ : r.range).2.choose_spec, mul_inv_cancel]
  have hf1 : f ((⟨r g, g, rfl⟩ : r.range).2.choose * g⁻¹) = 1 := hker hmem
  rwa [map_mul, map_inv, mul_inv_eq_one] at hf1

abbrev A10 := alternatingGroup (Fin 10)

lemma isSimpleGroup_A10 : IsSimpleGroup A10 :=
  alternatingGroup.isSimpleGroup (by simp)

lemma card_A10 : Nat.card A10 = 1814400 := by
  have h := Subgroup.index_mul_card (alternatingGroup (Fin 10))
  rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin] at h
  have hf : Nat.factorial 10 = 3628800 := by decide
  rw [Nat.card_eq_fintype_card]
  change Fintype.card ↥(alternatingGroup (Fin 10)) = 1814400
  omega

lemma A10_not_cyclic_three_subgroup :
    ∃ P : Subgroup A10, IsPGroup 3 P ∧ ¬ IsCyclic P := by
  let c1 : Equiv.Perm (Fin 10) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c2 : Equiv.Perm (Fin 10) := Equiv.swap 3 4 * Equiv.swap 4 5
  have hc1 : c1 ∈ A10 := Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; rfl)
  have hc2 : c2 ∈ A10 := Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; rfl)
  let g1 : A10 := ⟨c1, hc1⟩
  let g2 : A10 := ⟨c2, hc2⟩
  let P : Subgroup A10 := Subgroup.closure {g1, g2}
  have hcomm : g1 * g2 = g2 * g1 := by
    apply Subtype.ext; change c1 * c2 = c2 * c1; decide
  have hg1_3 : g1 ^ 3 = 1 := by
    apply Subtype.ext; simp only [Subgroup.coe_pow, Subgroup.coe_one]; change c1 ^ 3 = 1; decide
  have hg2_3 : g2 ^ 3 = 1 := by
    apply Subtype.ext; simp only [Subgroup.coe_pow, Subgroup.coe_one]; change c2 ^ 3 = 1; decide
  have h_pow3 : ∀ x ∈ P, x ^ 3 = 1 := by
    intro x hx
    -- Every element of P is of the form g1^a * g2^b
    have hcomm_sub : ∀ y ∈ P, ∀ z ∈ P, y * z = z * y := by
      have h1 : ∀ y ∈ P, y * g1 = g1 * y := fun y hy => by
        refine Subgroup.closure_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
          (fun a _ ha => by
            calc a⁻¹ * g1 = a⁻¹ * (g1 * a) * a⁻¹ := by group
              _ = a⁻¹ * (a * g1) * a⁻¹ := by rw [← ha]
              _ = g1 * a⁻¹ := by group) hy
        rintro a (rfl | rfl)
        · rfl
        · exact hcomm.symm
      have h2 : ∀ y ∈ P, y * g2 = g2 * y := fun y hy => by
        refine Subgroup.closure_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
          (fun a _ ha => by
            calc a⁻¹ * g2 = a⁻¹ * (g2 * a) * a⁻¹ := by group
              _ = a⁻¹ * (a * g2) * a⁻¹ := by rw [← ha]
              _ = g2 * a⁻¹ := by group) hy
        rintro a (rfl | rfl)
        · exact hcomm
        · rfl
      intro y hy z hz
      refine Subgroup.closure_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
        (fun a _ ha => by
          calc y * a⁻¹ = a⁻¹ * (a * y) * a⁻¹ := by group
            _ = a⁻¹ * (y * a) * a⁻¹ := by rw [← ha]
            _ = a⁻¹ * y := by group) hz
      rintro a (rfl | rfl)
      · exact h1 y hy
      · exact h2 y hy
    refine Subgroup.closure_induction ?_ (by simp)
      (fun a b ha hb hpa hpb => by
        have hba : a * b = b * a := hcomm_sub a ha b hb
        have hpow3_ab : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]
          calc a * b * (a * b) * (a * b)
              = a * (b * a) * (b * a) * b := by group
            _ = a * (a * b) * (a * b) * b := by rw [← hba]
            _ = a * a * (b * a) * (b * b) := by group
            _ = a * a * (a * b) * (b * b) := by rw [← hba]
            _ = a * a * a * (b * b * b) := by group
        rw [hpow3_ab, hpa, hpb, one_mul])
      (fun a _ hpa => by rw [inv_pow, hpa, inv_one]) hx
    rintro a (rfl | rfl)
    · exact hg1_3
    · exact hg2_3
  refine ⟨P, ?_, ?_⟩
  · intro ⟨x, hx⟩
    exact ⟨1, Subtype.ext (by simpa using h_pow3 x hx)⟩
  · intro hcyc
    have : IsCyclic P := hcyc
    obtain ⟨gP, hgP⟩ := IsCyclic.exists_generator (α := P)
    have hcard_le : Nat.card P ≤ 3 := by
      have hord : orderOf gP ∣ 3 := by
        rw [orderOf_dvd_iff_pow_eq_one]
        exact Subtype.ext (by simpa using h_pow3 gP.1 gP.2)
      have hle : orderOf gP ≤ 3 := Nat.le_of_dvd (by decide) hord
      have hcard_eq : orderOf gP = Nat.card P :=
        orderOf_eq_card_of_forall_mem_zpowers hgP
      omega
    -- P has at least 4 distinct elements: 1, g1, g2, g1*g2
    have hmem1 : (1 : A10) ∈ P := one_mem P
    have hmem2 : g1 ∈ P := Subgroup.subset_closure (Or.inl rfl)
    have hmem3 : g2 ∈ P := Subgroup.subset_closure (Or.inr rfl)
    have hmem4 : g1 * g2 ∈ P := mul_mem hmem2 hmem3
    let f0 : Fin 4 → Equiv.Perm (Fin 10) := fun i =>
      if i = 0 then 1 else if i = 1 then c1 else if i = 2 then c2 else c1 * c2
    have hf0_inj : Function.Injective f0 := by decide
    let f : Fin 4 → P := fun i =>
      if i = 0 then ⟨1, hmem1⟩
      else if i = 1 then ⟨g1, hmem2⟩
      else if i = 2 then ⟨g2, hmem3⟩
      else ⟨g1 * g2, hmem4⟩
    have hf_eq : ∀ i : Fin 4, (f i).1.1 = f0 i := by
      intro i; fin_cases i <;> rfl
    have hinj : Function.Injective f := by
      intro i j hij
      apply hf0_inj
      rw [← hf_eq i, ← hf_eq j]
      exact congrArg (fun p : P => p.1.1) hij
    have h4 : 4 ≤ Nat.card P := by
      calc (4 : ℕ) = Nat.card (Fin 4) := by simp
        _ ≤ Nat.card P := Nat.card_le_card_of_injective f hinj
    omega

lemma sl2_centralizer_span {p : ℕ} [Fact p.Prime] (M A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hns : ∀ c : ZMod p, M ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hcomm : A * M = M * A) :
    ∃ a b : ZMod p, A = a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • M := by
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  have h10 := congrFun (congrFun hcomm 1) 0
  have h11 := congrFun (congrFun hcomm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hm01 : M 0 1 ≠ 0
  · refine ⟨A 0 0 - (A 0 1 / M 0 1) * M 0 0, A 0 1 / M 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, smul_eq_mul, mul_one, mul_zero,
      zero_add, add_zero, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one]
    · ring
    · field_simp [hm01]
    · field_simp [hm01]
      linear_combination -h00
    · field_simp [hm01]
      linear_combination -h01
  · push_neg at hm01
    by_cases hm10 : M 1 0 ≠ 0
    · refine ⟨A 0 0 - (A 1 0 / M 1 0) * M 0 0, A 1 0 / M 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.isValue, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, smul_eq_mul, mul_one, mul_zero,
        zero_add, add_zero, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one]
      · ring
      · rw [hm01, mul_zero]
        have : A 0 1 * M 1 0 = 0 := by rw [hm01] at h00; linear_combination h00
        exact (mul_eq_zero.mp this).resolve_right hm10
      · field_simp [hm10]
      · field_simp [hm10]
        linear_combination h10
    · push_neg at hm10
      have hdiag_ne : M 0 0 - M 1 1 ≠ 0 := by
        intro heq
        apply hns (M 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hm01, hm10]
        exact (sub_eq_zero.mp heq).symm
      have ha01 : A 0 1 = 0 := by
        rw [hm01] at h01
        have : A 0 1 * (M 0 0 - M 1 1) = 0 := by linear_combination -h01
        exact (mul_eq_zero.mp this).resolve_right hdiag_ne
      have ha10 : A 1 0 = 0 := by
        rw [hm10] at h10
        have : A 1 0 * (M 0 0 - M 1 1) = 0 := by linear_combination h10
        exact (mul_eq_zero.mp this).resolve_right hdiag_ne
      refine ⟨A 0 0 - ((A 0 0 - A 1 1) / (M 0 0 - M 1 1)) * M 0 0,
        (A 0 0 - A 1 1) / (M 0 0 - M 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hm01, hm10, ha01, ha10]
      field_simp [hdiag_ne]; ring

lemma sl2_order3_poly {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (hdet : M.det = 1) (h3 : M ^ 3 = 1) (hne : M ≠ 1) :
    (∀ c : ZMod p, M ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ∧
    M ^ 2 + M + 1 = 0 ∧
    M 0 0 + M 1 1 = -1 := by
  have hns : ∀ c : ZMod p, M ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    intro c hc
    have hdet' : c ^ 2 = 1 := by
      have := hdet; rw [hc, Matrix.det_smul, Matrix.det_one] at this; simpa using this
    have h3' : c ^ 3 = 1 := by
      have := congrFun (congrFun h3 0) 0
      rw [hc] at this
      simp [pow_succ, Matrix.mul_apply] at this
      linear_combination this
    have hc1 : c = 1 := by
      have : c * c ^ 2 = 1 := by rw [← pow_succ']; exact h3'
      rw [hdet', mul_one] at this; exact this
    exact hne (by rw [hc, hc1, one_smul])
  -- Cayley-Hamilton for 2x2 matrices: M^2 - (tr M)•M + (det M)•1 = 0
  set t : ZMod p := M 0 0 + M 1 1
  have hch : M ^ 2 = t • M - 1 := by
    ext i j
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, t]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  have hm3 : (t ^ 2 - 1) • M = (t + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    have h1 : M ^ 3 = (t ^ 2 - 1) • M - t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      calc M ^ 3 = M ^ 2 * M := by rw [pow_succ]
        _ = (t • M - 1) * M := by rw [hch]
        _ = t • M ^ 2 - M := by rw [sub_mul, Matrix.smul_mul, one_mul, pow_two]
        _ = t • (t • M - 1) - M := by rw [hch]
        _ = (t ^ 2 - 1) • M - t • 1 := by
          ext i j; simp [pow_two]; ring
    rw [h3] at h1
    ext i j
    have := congrFun (congrFun h1 i) j
    simp at this ⊢
    linear_combination -this
  have ht2 : t ^ 2 - 1 = 0 := by
    by_contra hne0
    apply hns ((t + 1) / (t ^ 2 - 1))
    ext i j
    have := congrFun (congrFun hm3 i) j
    simp at this ⊢
    field_simp [hne0]
    linear_combination this
  have ht1 : t + 1 = 0 := by
    rw [ht2, zero_smul] at hm3
    have := congrFun (congrFun hm3 0) 0
    simp at this
    exact this.symm
  have ht_eq : t = -1 := eq_neg_of_add_eq_zero_left ht1
  refine ⟨hns, ?_, ht_eq⟩
  rw [hch, ht_eq]
  ext i j; simp; ring

lemma isCyclic_of_three_group_sl2_fp {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (Q : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) (hQ : IsPGroup 3 Q) :
    IsCyclic Q := by
  by_cases hbot : Q = ⊥
  · subst hbot
    exact isCyclic_of_subsingleton
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hnt : Nontrivial Q := by
      rw [Subgroup.nontrivial_iff_ne_bot]; exact hbot
    have hZ_nt : Nontrivial (Subgroup.center Q) :=
      IsPGroup.center_nontrivial hQ
    obtain ⟨⟨z, hz_mem⟩, hz_ne1⟩ := exists_ne (1 : Subgroup.center Q)
    have hz_ne1' : z ≠ 1 := fun h => hz_ne1 (Subtype.ext h)
    obtain ⟨k, hk⟩ := hQ z
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at hk; exact hz_ne1' hk
    -- Pick z0 = z ^ (3^(k-1)) of order 3 in center Q
    have hord_dvd : orderOf z ∣ 3 ^ k := orderOf_dvd_iff_pow_eq_one.mpr hk
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hord_dvd
    have hj_pos : 0 < j := by
      by_contra h0
      have : j = 0 := by omega
      subst this; simp at hj
      exact hz_ne1' hj
    let z0 : Q := z ^ (3 ^ (j - 1))
    have hz0_center : z0 ∈ Subgroup.center Q := pow_mem hz_mem _
    have hz0_3 : z0 ^ 3 = 1 := by
      dsimp only [z0]
      rw [← pow_mul, ← pow_succ, show j - 1 + 1 = j by omega, ← hj, pow_orderOf_eq_one]
    have hz0_ne1 : z0 ≠ 1 := by
      intro h1
      have hdvd : orderOf z ∣ 3 ^ (j - 1) := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hj] at hdvd
      have hle := Nat.le_of_dvd (by positivity) hdvd
      have : 3 ^ (j - 1) < 3 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    let M : Matrix (Fin 2) (Fin 2) (ZMod p) := z0.1.1
    have hM_det : M.det = 1 := z0.1.2
    have hM_3 : M ^ 3 = 1 := by
      have := congrArg (fun g : Q => g.1.1) hz0_3
      simpa [M] using this
    have hM_ne1 : M ≠ 1 := fun h => hz0_ne1 (Subtype.ext (Subtype.ext h))
    obtain ⟨hns, hM_poly, hM_tr⟩ := sl2_order3_poly hp5 M hM_det hM_3 hM_ne1
    -- Every element of Q has matrix a•1 + b•M with a^2 - a*b + b^2 = 1
    have hQ_span : ∀ g : Q, ∃ a b : ZMod p,
        g.1.1 = a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • M := by
      intro g
      have hcomm : g * z0 = z0 * g := Subgroup.mem_center_iff.mp hz0_center g
      exact sl2_centralizer_span M g.1.1 hns (congrArg (fun x : Q => x.1.1) hcomm)
    have h_uniq : ∀ a b : ZMod p,
        a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • M = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb
        simp only [zero_smul, add_zero] at hab
        have := congrFun (congrFun hab 0) 0
        simp at this
        exact ⟨this, rfl⟩
      · exfalso
        apply hns (-a / b)
        have hbm : b • M = (-a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
        rw [← inv_smul_smul₀ hb M, hbm, smul_smul]
        congr 1; ring
    have h_det_ab : ∀ a b : ZMod p,
        (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • M).det = a ^ 2 - a * b + b ^ 2 := by
      intro a b
      have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hM_det
      simp [Matrix.det_fin_two]
      linear_combination a * b * hM_tr + b ^ 2 * hd
    -- Split on whether X^2 + X + 1 has a root in ZMod p
    by_cases hroot : ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0
    · obtain ⟨ω, hω⟩ := hroot
      have h2ω : 2 * ω + 1 ≠ 0 := by
        intro h0
        have h3zero : (3 : ZMod p) = 0 := by
          linear_combination 4 * hω - (2 * ω + 1) * h0
        have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3zero)
        have := Nat.le_of_dvd (by decide) hdvd
        omega
      -- Inject Q into (ZMod p)ˣ via a•1 + b•M ↦ a + b*ω
      let toUnitVal (g : Q) : ZMod p :=
        let a := (hQ_span g).choose
        let b := (hQ_span g).choose_spec.choose
        a + b * ω
      have h_ab_mul : ∀ a₁ b₁ a₂ b₂ : ZMod p,
          (a₁ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b₁ • M) *
          (a₂ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b₂ • M) =
          (a₁ * a₂ - b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) • M := by
        intro a₁ b₁ a₂ b₂
        have hM2 : M * M = -M - 1 := by
          ext i j
          have := congrFun (congrFun hM_poly i) j
          simp [pow_two] at this ⊢
          linear_combination this
        calc (a₁ • 1 + b₁ • M) * (a₂ • 1 + b₂ • M)
            = (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • M + (b₁ * b₂) • (M * M) := by
              simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
                smul_smul, add_smul, mul_comm a₂ a₁, mul_comm a₂ b₁, mul_comm b₂ a₁, mul_comm b₂ b₁]; abel
          _ = (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • M + (b₁ * b₂) • (-M - 1) := by rw [hM2]
          _ = (a₁ * a₂ - b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) • M := by
              ext i j; simp; ring
      let φ : Q →* (ZMod p)ˣ := MonoidHom.toHomUnits
        { toFun := toUnitVal
          map_one' := by
            set a := (hQ_span 1).choose
            set b := (hQ_span 1).choose_spec.choose
            have heq : (a - 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • M = 0 := by
              have h1 := (hQ_span 1).choose_spec.choose_spec
              change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = a • 1 + b • M at h1
              ext i j; have := congrFun (congrFun h1 i) j; simp at this ⊢; linear_combination -this
            obtain ⟨ha, hb⟩ := h_uniq (a - 1) b heq
            have ha1 : a = 1 := sub_eq_zero.mp ha
            change a + b * ω = 1
            rw [ha1, hb]; ring
          map_mul' := fun g₁ g₂ => by
            set a₁ := (hQ_span g₁).choose
            set b₁ := (hQ_span g₁).choose_spec.choose
            set a₂ := (hQ_span g₂).choose
            set b₂ := (hQ_span g₂).choose_spec.choose
            set a₃ := (hQ_span (g₁ * g₂)).choose
            set b₃ := (hQ_span (g₁ * g₂)).choose_spec.choose
            have hg₁ := (hQ_span g₁).choose_spec.choose_spec
            have hg₂ := (hQ_span g₂).choose_spec.choose_spec
            have hg₃ := (hQ_span (g₁ * g₂)).choose_spec.choose_spec
            have hmul_eq : a₃ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b₃ • M =
                (a₁ * a₂ - b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) • M := by
              rw [← hg₃, show (g₁ * g₂).1.1 = g₁.1.1 * g₂.1.1 from rfl, hg₁, hg₂, h_ab_mul]
            have hdiff : (a₃ - (a₁ * a₂ - b₁ * b₂)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
                (b₃ - (a₁ * b₂ + b₁ * a₂ - b₁ * b₂)) • M = 0 := by
              ext i j; have := congrFun (congrFun hmul_eq i) j; simp at this ⊢; linear_combination this
            obtain ⟨ha, hb⟩ := h_uniq _ _ hdiff
            have ha' : a₃ = a₁ * a₂ - b₁ * b₂ := sub_eq_zero.mp ha
            have hb' : b₃ = a₁ * b₂ + b₁ * a₂ - b₁ * b₂ := sub_eq_zero.mp hb
            change a₃ + b₃ * ω = (a₁ + b₁ * ω) * (a₂ + b₂ * ω)
            rw [ha', hb']
            linear_combination -b₁ * b₂ * hω }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        intro g hg
        have hval : toUnitVal g = 1 := congrArg Units.val hg
        dsimp only [toUnitVal] at hval
        set a := (hQ_span g).choose
        set b := (hQ_span g).choose_spec.choose
        have hg_eq := (hQ_span g).choose_spec.choose_spec
        have hdet1 : a ^ 2 - a * b + b ^ 2 = 1 := by
          rw [← h_det_ab a b, ← hg_eq]; exact g.1.2
        have ha_eq : a = 1 - b * ω := by linear_combination hval
        rw [ha_eq] at hdet1
        have hb0 : b * (2 * ω + 1) = 0 := by
          linear_combination -hdet1 + b ^ 2 * hω
        have hb_eq : b = 0 := (mul_eq_zero.mp hb0).resolve_right h2ω
        have ha1 : a = 1 := by rw [ha_eq, hb_eq]; ring
        apply Subtype.ext; apply Subtype.ext
        rw [hg_eq]
        change a • 1 + b • M = 1
        rw [ha1, hb_eq]; simp
      exact isCyclic_of_injective φ hφ_inj
    · -- No root of X^2 + X + 1 in ZMod p: the span R = {a•1 + b•M} is a finite field!
      push_neg at hroot
      have h_nontriv_det : ∀ a b : ZMod p, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
        intro a b h0
        by_cases hb : b = 0
        · subst hb; simp at h0; exact ⟨h0, rfl⟩
        · exfalso
          apply hroot (-a / b)
          field_simp [hb]
          linear_combination h0
      -- Define a finite field on ZMod p × ZMod p with multiplication matching a•1 + b•M
      -- Actually even simpler: Q is abelian, and for every n ≥ 1, |{g ∈ Q | g^n = 1}| ≤ n!
      -- Wait: every element of Q embeds into a finite domain (the subring R ⊆ M_2(ZMod p))!
      let R : Subring (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
        { carrier := {X | ∃ a b : ZMod p, X = a • 1 + b • M}
          one_mem' := ⟨1, 0, by simp⟩
          zero_mem' := ⟨0, 0, by simp⟩
          add_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ =>
            ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂, add_smul, add_smul]; abel⟩
          neg_mem' := fun ⟨a, b, h⟩ =>
            ⟨-a, -b, by rw [h, neg_smul, neg_smul, neg_add]⟩
          mul_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ => by
            refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ - b₁ * b₂, ?_⟩
            have hM2 : M * M = -M - 1 := by
              ext i j; have := congrFun (congrFun hM_poly i) j
              simp [pow_two] at this ⊢; linear_combination this
            rw [h₁, h₂]
            calc (a₁ • 1 + b₁ • M) * (a₂ • 1 + b₂ • M)
                = (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • M + (b₁ * b₂) • (M * M) := by
                  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
                    smul_smul, add_smul, mul_comm a₂ a₁, mul_comm a₂ b₁, mul_comm b₂ a₁, mul_comm b₂ b₁]; abel
              _ = (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • M + (b₁ * b₂) • (-M - 1) := by rw [hM2]
              _ = (a₁ * a₂ - b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) • M := by
                  ext i j; simp; ring }
      letI : CommRing R :=
        { R.toRing with
          mul_comm := fun x y => by
            obtain ⟨a₁, b₁, h₁⟩ := x.2
            obtain ⟨a₂, b₂, h₂⟩ := y.2
            apply Subtype.ext
            change x.1 * y.1 = y.1 * x.1
            rw [h₁, h₂]
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
              smul_smul, mul_comm a₂ a₁, mul_comm a₂ b₁, mul_comm b₂ a₁, mul_comm b₂ b₁]
            abel }
      have : Nontrivial R := ⟨⟨1, 0, fun h => by
        have := congrArg (fun x : R => x.1 0 0) h
        simp at this⟩⟩
      have : NoZeroDivisors R :=
        ⟨fun {x y} hxy => by
          obtain ⟨a₁, b₁, hx⟩ := x.2
          obtain ⟨a₂, b₂, hy⟩ := y.2
          have hd : x.1.det * y.1.det = 0 := by
            rw [← Matrix.det_mul, show x.1 * y.1 = 0 from congrArg (fun z : R => z.1) hxy, Matrix.det_zero]
          rcases mul_eq_zero.mp hd with h1 | h2
          · rw [hx, h_det_ab] at h1
            obtain ⟨ha, hb⟩ := h_nontriv_det a₁ b₁ h1
            left; apply Subtype.ext; change x.1 = 0; rw [hx, ha, hb]; simp
          · rw [hy, h_det_ab] at h2
            obtain ⟨ha, hb⟩ := h_nontriv_det a₂ b₂ h2
            right; apply Subtype.ext; change y.1 = 0; rw [hy, ha, hb]; simp⟩
      have : IsDomain R := NoZeroDivisors.to_isDomain R
      let ψ : Q →* R :=
        { toFun := fun g => ⟨g.1.1, hQ_span g⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hψ_inj : Function.Injective ψ := fun g₁ g₂ h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : R => x.1) h))
      exact isCyclic_of_injective_ringHom ψ hψ_inj

lemma no_surj_sl2_fp_A10 {p : ℕ} [Fact p.Prime]
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))
    (f : G →* A10) (hf : Function.Surjective f) : False := by
  by_cases hp5 : 5 ≤ p
  · obtain ⟨P, hP3, hP_not_cyc⟩ := A10_not_cyclic_three_subgroup
    let H : Subgroup G := P.comap f
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨Q, -⟩ := (IsPGroup.of_bot (p := 3) (G := H)).exists_le_sylow
    -- Q is a Sylow 3-subgroup of H; its image in P must be all of P!
    let Q' : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
      (Q.toSubgroup.map H.subtype).map G.subtype
    have hQ'_3 : IsPGroup 3 Q' :=
      ((Q.isPGroup'.map H.subtype).map G.subtype)
    have hQ'_cyc : IsCyclic Q' := isCyclic_of_three_group_sl2_fp hp5 Q' hQ'_3
    -- Show f maps Q onto P
    have h_surj_P : Function.Surjective (f.comp (H.subtype.comp Q.toSubgroup.subtype) |>.codRestrict P
        (fun x => x.1.2)) := by
      -- Index of image in P divides index of Q in H (coprime to 3) AND divides |P| (power of 3)
      let im : Subgroup P := (Q.toSubgroup.map (f.comp H.subtype |>.codRestrict P (fun x => x.2)))
      have him_eq_top : im = ⊤ := by
        rw [← Subgroup.index_eq_one]
        have h_dvd1 : im.index ∣ Q.toSubgroup.index := by
          let fH : H →* P := (f.comp H.subtype).codRestrict P (fun x => x.2)
          have hsurjH : Function.Surjective fH := by
            intro ⟨y, hy⟩
            obtain ⟨g, rfl⟩ := hf y
            exact ⟨⟨g, hy⟩, rfl⟩
          have hcomap_idx : (im.comap fH).index = im.index :=
            Subgroup.index_comap_of_surjective im hsurjH
          rw [← hcomap_idx]
          exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map fH Q.toSubgroup)
        have h_dvd2 : im.index ∣ Nat.card P := Subgroup.index_dvd_card im
        have h_not3 : ¬ 3 ∣ Q.toSubgroup.index := Q.not_dvd_index
        have h_not3' : ¬ 3 ∣ im.index := fun h => h_not3 (h.trans h_dvd1)
        obtain ⟨k, hk⟩ := hP3.exists_card_eq
        rw [hk] at h_dvd2
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp h_dvd2
        cases j with
        | zero => simpa using hj
        | succ j =>
          exfalso; apply h_not3'; rw [hj]; exact dvd_pow_self 3 (Nat.succ_ne_zero j)
      intro y
      have hy : y ∈ im := by rw [him_eq_top]; trivial
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    -- Q is isomorphic to Q', hence cyclic, so P is cyclic!
    have hQ_cyc : IsCyclic Q.toSubgroup := by
      let e : Q.toSubgroup →* Q' :=
        ((G.subtype.comp H.subtype).comp Q.toSubgroup.subtype).codRestrict Q'
          (fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩, rfl⟩)
      have hinj : Function.Injective e := fun x y h =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : Q' => z.1) h)))
      exact isCyclic_of_injective e hinj
    exact hP_not_cyc (isCyclic_of_surjective _ h_surj_P)
  · -- p = 2 or p = 3: |G| ≤ |M_2(ZMod p)| = p^4 ≤ 81 < 1814400 = |A10|
    have hcard_le : Nat.card A10 ≤ Nat.card G :=
      Nat.card_le_card_of_surjective f hf
    have hG_le : Nat.card G ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      apply Nat.card_le_card_of_injective (fun g : G => g.1.1)
      intro a b h; exact Subtype.ext (Subtype.ext h)
    have hM_card : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      let eM2 : Matrix (Fin 2) (Fin 2) (ZMod p) ≃ (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
        { toFun := fun M => ((M 0 0, M 0 1), (M 1 0, M 1 1))
          invFun := fun q => !![q.1.1, q.1.2; q.2.1, q.2.2]
          left_inv := fun M => by ext i j; fin_cases i <;> fin_cases j <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eM2,
        Fintype.card_prod, Fintype.card_prod, ZMod.card]
      ring
    rw [card_A10] at hcard_le
    have hp4 : p ^ 4 ≤ 4 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega

lemma no_surj_sl2_prime_pow_A10 {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k)
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k))))
    (f : G →* A10) (hf : Function.Surjective f) : False := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let red : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k)) →*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
  let redG : G →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := red.comp G.subtype
  let K : Subgroup G := redG.ker
  -- K is a p-group: every element g ∈ K has g ^ (p ^ k) = 1
  have hK_pgroup : IsPGroup p K := by
    have hstep : ∀ (j : ℕ) (hj : 1 ≤ j) (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))),
        ∃ B' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
          (1 + ((p ^ j : ℕ) : ZMod (p ^ k)) • B) ^ p =
            1 + ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) • B' := by
      intro j hj B
      have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
          (((p ^ j : ℕ) : ZMod (p ^ k)) • B) := Commute.one_left _
      rw [hcomm.add_pow]
      have hsplit : ∑ m ∈ Finset.range (p + 1),
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) ^ m *
            (((p ^ j : ℕ) : ZMod (p ^ k)) • B) ^ (p - m) * (p.choose m) =
          1 + ∑ m ∈ Finset.range p,
            (((p ^ j : ℕ) : ZMod (p ^ k)) • B) ^ (p - m) * (p.choose m) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_pow, mul_one,
          Nat.choose_self, Nat.cast_one, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by simp
      rw [hsplit]
      -- Each term in the sum over m ∈ range p is divisible by p^(j+1)
      have hterm : ∀ m ∈ Finset.range p, ∃ C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
          (((p ^ j : ℕ) : ZMod (p ^ k)) • B) ^ (p - m) * (p.choose m) =
            ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) • C := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [smul_pow, ← Nat.cast_pow, ← pow_mul]
        have h_dvd : p ^ (j + 1) ∣ p ^ (j * (p - m)) * p.choose m := by
          by_cases hm0 : m = 0
          · subst hm0
            rw [Nat.sub_zero, Nat.choose_zero_right, mul_one]
            apply Nat.pow_dvd_pow p
            have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
            nlinarith
          · have hpm : 1 ≤ p - m := by omega
            have hd1 : p ^ j ∣ p ^ (j * (p - m)) :=
              Nat.pow_dvd_pow p (Nat.le_mul_of_pos_right j hpm)
            have hd2 : p ∣ p.choose m :=
              (Fact.out : p.Prime).dvd_choose_self hm0 (by omega)
            rw [pow_succ]
            exact mul_dvd_mul hd1 hd2
        obtain ⟨q, hq⟩ := h_dvd
        refine ⟨(q : ZMod (p ^ k)) • B ^ (p - m), ?_⟩
        ext r s
        have hcast : ((p ^ (j * (p - m)) : ℕ) : ZMod (p ^ k)) * ((p.choose m : ℕ) : ZMod (p ^ k)) =
            ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) * (q : ZMod (p ^ k)) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hq]
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.natCast_apply,
          Matrix.diagonal_apply, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        calc ((p ^ (j * (p - m)) : ℕ) : ZMod (p ^ k)) * (B ^ (p - m)) r s * (p.choose m : ZMod (p ^ k))
            = (((p ^ (j * (p - m)) : ℕ) : ZMod (p ^ k)) * (p.choose m : ZMod (p ^ k))) * (B ^ (p - m)) r s := by ring
          _ = (((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) * (q : ZMod (p ^ k))) * (B ^ (p - m)) r s := by rw [hcast]
          _ = ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) * ((q : ZMod (p ^ k)) * (B ^ (p - m)) r s) := by ring
      choose C hC using hterm
      refine ⟨∑ m ∈ Finset.range p, if hm : m ∈ Finset.range p then C m hm else 0, ?_⟩
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [dif_pos hm, hC m hm]
    have hpow_ind : ∀ (m : ℕ) (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))),
        ∃ B' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
          (1 + ((p : ℕ) : ZMod (p ^ k)) • B) ^ (p ^ m) =
            1 + ((p ^ (m + 1) : ℕ) : ZMod (p ^ k)) • B' := by
      intro m
      induction m with
      | zero => intro B; exact ⟨B, by simp⟩
      | succ m ih =>
        intro B
        obtain ⟨B₁, hB₁⟩ := ih B
        obtain ⟨B₂, hB₂⟩ := hstep (m + 1) (by omega) B₁
        refine ⟨B₂, ?_⟩
        rw [pow_succ, pow_mul, hB₁, hB₂]
    intro g
    refine ⟨k, ?_⟩
    -- Write g.1.1.1 = 1 + p • B
    have hdiv : ∀ i j : Fin 2, ∃ c : ZMod (p ^ k),
        g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j = (p : ZMod (p ^ k)) * c := by
      intro i j
      have hred1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (g.1.1.1 i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j :=
        congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => M.1 i j) g.2
      have hsub : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
          (g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) = 0 := by
        rw [map_sub, hred1]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, map_one, sub_self]
        · simp only [Matrix.one_apply_ne hij, map_zero, sub_self]
      have hval_cast : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
          (g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j) =
          ((g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j).val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j)]
        exact map_natCast _ _
      rw [hval_cast, ZMod.natCast_eq_zero_iff] at hsub
      obtain ⟨q, hq⟩ := hsub
      refine ⟨(q : ZMod (p ^ k)), ?_⟩
      have hval : ((g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j).val : ZMod (p ^ k)) =
          g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j := ZMod.natCast_zmod_val _
      rw [← hval, hq, Nat.cast_mul]
    choose B hB using hdiv
    have hg_eq : g.1.1.1 = 1 + ((p : ℕ) : ZMod (p ^ k)) • Matrix.of B := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      linear_combination hB i j
    obtain ⟨B', hB'⟩ := hpow_ind k (Matrix.of B)
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change g.1.1.1 ^ (p ^ k) = 1
    rw [hg_eq, hB']
    have hzero : ((p ^ (k + 1) : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    rw [hzero, zero_smul, add_zero]
  -- Now f(K) is a normal p-subgroup of simple A10, hence f(K) = ⊥
  have : IsSimpleGroup A10 := isSimpleGroup_A10
  have hfK_norm : (K.map f).Normal :=
    ⟨fun n hn g => by
      obtain ⟨a, ha, rfl⟩ := hn
      obtain ⟨b, rfl⟩ := hf g
      exact ⟨b * a * b⁻¹, Subgroup.Normal.conj_mem inferInstance a ha b, by simp⟩⟩
  have hfK_bot : K.map f = ⊥ := by
    rcases hfK_norm.eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · exfalso
      have hA10_pg : IsPGroup p (⊤ : Subgroup A10) := htop ▸ (hK_pgroup.map f)
      obtain ⟨m, hm⟩ := hA10_pg.exists_card_eq
      have hcard_top : Nat.card (⊤ : Subgroup A10) = 1814400 := by
        rw [Subgroup.card_top, card_A10]
      rw [hcard_top] at hm
      -- 1814400 is divisible by both 2 and 3, so it cannot be a prime power p^m!
      have h2 : 2 ∣ p ^ m := by rw [← hm]; decide
      have h3 : 3 ∣ p ^ m := by rw [← hm]; decide
      have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq (by decide) Fact.out).mp
        (Nat.Prime.dvd_of_dvd_pow (by decide) h2)
      have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide) Fact.out).mp
        (Nat.Prime.dvd_of_dvd_pow (by decide) h3)
      omega
  -- Therefore K ≤ f.ker, so f factors through redG.range ≤ SL 2 (ZMod p)!
  have hK_le : K ≤ f.ker := by
    intro g hg
    have : f g ∈ K.map f := ⟨g, hg, rfl⟩
    rw [hfK_bot, Subgroup.mem_bot] at this
    exact this
  exact no_surj_sl2_fp_A10 redG.range (liftRangeOfKerLe redG f hK_le)
    (liftRangeOfKerLe_surjective redG f hK_le hf)

lemma no_surj_prod_A10 {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (G : Subgroup (G₁ × G₂)) (f : G →* A10) (hf : Function.Surjective f) :
    (∃ (H₁ : Subgroup G₁) (f₁ : H₁ →* A10), Function.Surjective f₁) ∨
    (∃ (H₂ : Subgroup G₂) (f₂ : H₂ →* A10), Function.Surjective f₂) := by
  have : IsSimpleGroup A10 := isSimpleGroup_A10
  let p₁ : G →* G₁ := (MonoidHom.fst G₁ G₂).comp G.subtype
  let N : Subgroup G := p₁.ker
  have hfN_norm : (N.map f).Normal :=
    ⟨fun n hn g => by
      obtain ⟨a, ha, rfl⟩ := hn
      obtain ⟨b, rfl⟩ := hf g
      exact ⟨b * a * b⁻¹, Subgroup.Normal.conj_mem inferInstance a ha b, by simp⟩⟩
  rcases hfN_norm.eq_bot_or_eq_top with hbot | htop
  · left
    have hN_le : N ≤ f.ker := by
      intro g hg
      have : f g ∈ N.map f := ⟨g, hg, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact this
    exact ⟨p₁.range, liftRangeOfKerLe p₁ f hN_le,
      liftRangeOfKerLe_surjective p₁ f hN_le hf⟩
  · right
    -- p₂ restricted to N is injective, and f(N) = ⊤!
    let p₂ : N →* G₂ := (MonoidHom.snd G₁ G₂).comp (G.subtype.comp N.subtype)
    have hp₂_inj : Function.Injective p₂ := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact a.2.trans b.2.symm
      · exact hab
    let e : N ≃* p₂.range := MulEquiv.ofBijective (p₂.rangeRestrict)
      ⟨fun a b h => hp₂_inj (congrArg Subtype.val h), p₂.rangeRestrict_surjective⟩
    refine ⟨p₂.range, (f.comp N.subtype).comp e.symm.toMonoidHom, fun y => ?_⟩
    have hy : y ∈ N.map f := by rw [htop]; trivial
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨e ⟨g, hg⟩, ?_⟩
    simp

lemma no_surj_sl2_zmod_A10 : ∀ (m : ℕ) [NeZero m]
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod m)))
    (f : G →* A10), ¬ Function.Surjective f := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G f hf
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.out
    by_cases hm1 : m = 1
    · subst hm1
      have hcard : Nat.card A10 ≤ Nat.card G := Nat.card_le_card_of_surjective f hf
      have hG1 : Nat.card G ≤ 1 := by
        have hsub : Subsingleton (Matrix.SpecialLinearGroup (Fin 2) (ZMod 1)) := by
          constructor; intro a b; apply Subtype.ext; ext i j; exact Subsingleton.elim _ _
        have : Subsingleton G := inferInstance
        calc Nat.card G ≤ Nat.card (Fin 1) :=
              Nat.card_le_card_of_injective (fun _ : G => (0 : Fin 1))
                (fun a b _ => Subsingleton.elim a b)
          _ = 1 := by simp
      rw [card_A10] at hcard; omega
    · -- Pick a prime factor p of m, write m = p^k * m' with Coprime (p^k) m'
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have : Fact p.Prime := ⟨hp⟩
      let k := m.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hm.out (Nat.minFac_dvd m)
      let m' := m / p ^ k
      have hprod : p ^ k * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hcop : Nat.Coprime (p ^ k) m' :=
        Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp hm.out)
      by_cases hm'1 : m' = 1
      · have hm_eq : m = p ^ k := by rw [← hprod, hm'1, mul_one]
        let eR : ZMod m ≃+* ZMod (p ^ k) := ZMod.ringEquivCongr hm_eq
        let eM : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) →*
            Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k)) :=
          Matrix.SpecialLinearGroup.map eR.toRingHom
        have heM_inj : Function.Injective eM := by
          intro a b hab; apply Subtype.ext; ext i j
          exact eR.injective (congrFun (congrFun (congrArg Subtype.val hab) i) j)
        let G' : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k))) := G.map eM
        let eG' : G ≃* G' := MulEquiv.ofBijective
          ((eM.comp G.subtype).codRestrict G' (fun x => ⟨x.1, x.2, rfl⟩))
          ⟨fun a b h => Subtype.ext (heM_inj (congrArg Subtype.val h)),
           fun ⟨_, g, hg, hEq⟩ => ⟨⟨g, hg⟩, Subtype.ext hEq⟩⟩
        exact no_surj_sl2_prime_pow_A10 k hk G' (f.comp eG'.symm.toMonoidHom)
          (hf.comp eG'.symm.surjective)
      · have hm'_pos : 0 < m' := Nat.pos_iff_ne_zero.mpr fun h0 =>
          hm.out (by rw [← hprod, h0, mul_zero])
        have : NeZero m' := ⟨by omega⟩
        have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        have hm'_lt : m' < m := by
          have hp2 : 2 ≤ p ^ k := by
            have := hp.two_le
            calc 2 ≤ p := this
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
          nlinarith
        -- Embed SL 2 (ZMod m) into SL 2 (ZMod (p^k)) × SL 2 (ZMod m') via CRT
        let eRing : ZMod m ≃+* ZMod (p ^ k) × ZMod m' :=
          (ZMod.ringEquivCongr hprod.symm).trans (ZMod.chineseRemainder hcop)
        let eSL : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) →*
            Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k)) ×
            Matrix.SpecialLinearGroup (Fin 2) (ZMod m') :=
          MonoidHom.prod
            (Matrix.SpecialLinearGroup.map ((RingHom.fst _ _).comp eRing.toRingHom))
            (Matrix.SpecialLinearGroup.map ((RingHom.snd _ _).comp eRing.toRingHom))
        have heSL_inj : Function.Injective eSL := by
          intro a b hab
          apply Subtype.ext; ext i j
          apply eRing.injective
          apply Prod.ext
          · exact congrFun (congrFun (congrArg (fun x => x.1.1) hab) i) j
          · exact congrFun (congrFun (congrArg (fun x => x.2.1) hab) i) j
        let Gprod : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ k)) ×
            Matrix.SpecialLinearGroup (Fin 2) (ZMod m')) := G.map eSL
        let eG : G ≃* Gprod := MulEquiv.ofBijective
          ((eSL.comp G.subtype).codRestrict Gprod (fun x => ⟨x.1, x.2, rfl⟩))
          ⟨fun a b h => Subtype.ext (heSL_inj (congrArg Subtype.val h)),
           fun ⟨_, g, hg, hEq⟩ => ⟨⟨g, hg⟩, Subtype.ext hEq⟩⟩
        have hsurj_prod : Function.Surjective (f.comp eG.symm.toMonoidHom) :=
          hf.comp eG.symm.surjective
        rcases no_surj_prod_A10 Gprod (f.comp eG.symm.toMonoidHom) hsurj_prod with
          ⟨H₁, f₁, hf₁⟩ | ⟨H₂, f₂, hf₂⟩
        · exact no_surj_sl2_prime_pow_A10 k hk H₁ f₁ hf₁
        · exact ih m' hm'_lt H₂ f₂ hf₂

/-! Section 4: The `S5` orbit, `S10` action of `H = ⟨tauL, tauR⟩`, and congruence elements -/

abbrev S5 := Equiv.Perm (Fin 5)

def mkP5 (f g : Fin 5 → Fin 5) (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) : S5 :=
  ⟨f, g, hgf, hfg⟩

def vec5 (a b c d e : Fin 5) : Fin 5 → Fin 5
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

def orbPair : Fin 10 → S5 × S5
  | 0 => (mkP5 (vec5 0 1 3 4 2) (vec5 0 1 4 2 3) (by decide) (by decide),
          mkP5 (vec5 2 3 0 1 4) (vec5 2 3 0 1 4) (by decide) (by decide))
  | 1 => (mkP5 (vec5 0 1 3 4 2) (vec5 0 1 4 2 3) (by decide) (by decide),
          mkP5 (vec5 2 3 4 0 1) (vec5 3 4 0 1 2) (by decide) (by decide))
  | 2 => (mkP5 (vec5 1 2 4 0 3) (vec5 3 0 1 4 2) (by decide) (by decide),
          mkP5 (vec5 2 0 3 4 1) (vec5 1 4 0 2 3) (by decide) (by decide))
  | 3 => (mkP5 (vec5 1 2 4 0 3) (vec5 3 0 1 4 2) (by decide) (by decide),
          mkP5 (vec5 1 3 4 2 0) (vec5 4 0 3 1 2) (by decide) (by decide))
  | 4 => (mkP5 (vec5 1 2 4 0 3) (vec5 3 0 1 4 2) (by decide) (by decide),
          mkP5 (vec5 0 2 3 1 4) (vec5 0 3 1 2 4) (by decide) (by decide))
  | 5 => (mkP5 (vec5 0 2 1 4 3) (vec5 0 2 1 4 3) (by decide) (by decide),
          mkP5 (vec5 1 4 2 3 0) (vec5 4 0 2 3 1) (by decide) (by decide))
  | 6 => (mkP5 (vec5 1 2 4 0 3) (vec5 3 0 1 4 2) (by decide) (by decide),
          mkP5 (vec5 0 3 1 2 4) (vec5 0 2 3 1 4) (by decide) (by decide))
  | 7 => (mkP5 (vec5 0 2 1 4 3) (vec5 0 2 1 4 3) (by decide) (by decide),
          mkP5 (vec5 1 2 4 0 3) (vec5 3 0 1 4 2) (by decide) (by decide))
  | 8 => (mkP5 (vec5 0 1 3 4 2) (vec5 0 1 4 2 3) (by decide) (by decide),
          mkP5 (vec5 2 3 1 4 0) (vec5 4 2 0 1 3) (by decide) (by decide))
  | 9 => (mkP5 (vec5 1 2 4 0 3) (vec5 3 0 1 4 2) (by decide) (by decide),
          mkP5 (vec5 0 2 1 4 3) (vec5 0 2 1 4 3) (by decide) (by decide))

def ConjPair (p q : S5 × S5) : Prop :=
  ∃ g : S5, g * p.1 * g⁻¹ = q.1 ∧ g * p.2 * g⁻¹ = q.2

instance : DecidableRel ConjPair := fun p q =>
  Fintype.decidableExistsFintype

lemma conjPair_refl (p : S5 × S5) : ConjPair p p := ⟨1, by simp, by simp⟩
lemma conjPair_symm {p q : S5 × S5} (h : ConjPair p q) : ConjPair q p := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g⁻¹, by rw [← h1]; group, by rw [← h2]; group⟩
lemma conjPair_trans {p q r : S5 × S5} (h1 : ConjPair p q) (h2 : ConjPair q r) :
    ConjPair p r := by
  obtain ⟨g₁, ha₁, hb₁⟩ := h1
  obtain ⟨g₂, ha₂, hb₂⟩ := h2
  exact ⟨g₂ * g₁, by rw [← ha₂, ← ha₁]; group, by rw [← hb₂, ← hb₁]; group⟩

def permL : Equiv.Perm (Fin 10) :=
  ⟨![9, 7, 1, 2, 6, 4, 5, 8, 3, 0], ![9, 2, 3, 8, 5, 6, 4, 1, 7, 0], by decide, by decide⟩

def permR : Equiv.Perm (Fin 10) :=
  ⟨![8, 0, 6, 2, 3, 7, 9, 5, 1, 4], ![1, 8, 3, 4, 9, 7, 2, 5, 0, 6], by decide, by decide⟩

lemma orbPair_disjoint : ∀ i j : Fin 10, ConjPair (orbPair i) (orbPair j) → i = j := by
  decide +kernel

lemma orbPair_L : ∀ i : Fin 10,
    ConjPair ((orbPair i).1 * (orbPair i).2, (orbPair i).2) (orbPair (permL i)) := by
  decide +kernel

lemma orbPair_R : ∀ i : Fin 10,
    ConjPair ((orbPair i).1, (orbPair i).2 * (orbPair i).1) (orbPair (permR i)) := by
  decide +kernel

lemma orbPair_0_orders :
    orderOf (orbPair 0).1 = 3 ∧
    orderOf ((orbPair 0).1 * (orbPair 0).2 * (orbPair 0).1⁻¹ * (orbPair 0).2⁻¹) = 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide)⟩

lemma orbPair_2_orders :
    orderOf (orbPair 2).1 = 5 ∧
    orderOf (((orbPair 2).1 ^ 2) * (orbPair 2).2 * ((orbPair 2).1 ^ 2)⁻¹ * (orbPair 2).2⁻¹) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide)⟩

-- Define tauL, tauR ∈ MulAut F2 such that tauL.symm(x,y) = (x*y, y) and tauR.symm(x,y) = (x, y*x)
def tauL : MulAut F2 :=
  let f : F2 →* F2 := FreeGroup.lift (fun i : Fin 2 => if i = 0 then x0 * y0⁻¹ else y0)
  let g : F2 →* F2 := FreeGroup.lift (fun i : Fin 2 => if i = 0 then x0 * y0 else y0)
  have hgf : g.comp f = MonoidHom.id F2 := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [f, g, x0, y0]
  have hfg : f.comp g = MonoidHom.id F2 := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [f, g, x0, y0]
  { toFun := f
    invFun := g
    left_inv := fun w => congrArg (fun φ => φ w) hgf
    right_inv := fun w => congrArg (fun φ => φ w) hfg
    map_mul' := map_mul f }

def tauR : MulAut F2 :=
  let f : F2 →* F2 := FreeGroup.lift (fun i : Fin 2 => if i = 0 then x0 else y0 * x0⁻¹)
  let g : F2 →* F2 := FreeGroup.lift (fun i : Fin 2 => if i = 0 then x0 else y0 * x0)
  have hgf : g.comp f = MonoidHom.id F2 := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [f, g, x0, y0]
  have hfg : f.comp g = MonoidHom.id F2 := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [f, g, x0, y0]
  { toFun := f
    invFun := g
    left_inv := fun w => congrArg (fun φ => φ w) hgf
    right_inv := fun w => congrArg (fun φ => φ w) hfg
    map_mul' := map_mul f }

def H_aut : Subgroup (MulAut F2) := Subgroup.closure {tauL, tauR}

-- Action of MulAut F2 on S5 × S5 via Hom(F2, S5): α • (a, b) = (π(α.symm x), π(α.symm y))
def pairToHom (p : S5 × S5) : F2 →* S5 :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then p.1 else p.2)

def actPair (α : MulAut F2) (p : S5 × S5) : S5 × S5 :=
  (pairToHom p (α.symm x0), pairToHom p (α.symm y0))

lemma actPair_one (p : S5 × S5) : actPair 1 p = p := by
  change (pairToHom p x0, pairToHom p y0) = p
  simp [pairToHom, x0, y0]

lemma actPair_mul (α β : MulAut F2) (p : S5 × S5) :
    actPair (α * β) p = actPair α (actPair β p) := by
  have hcomp : ∀ w : F2, pairToHom (actPair β p) w = pairToHom p (β.symm w) := by
    have h : pairToHom (actPair β p) = (pairToHom p).comp β.symm.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro i; fin_cases i <;> simp [pairToHom, actPair, x0, y0]
    exact fun w => congrArg (fun φ => φ w) h
  apply Prod.ext
  · change pairToHom p ((α * β).symm x0) = pairToHom (actPair β p) (α.symm x0)
    rw [hcomp]; rfl
  · change pairToHom p ((α * β).symm y0) = pairToHom (actPair β p) (α.symm y0)
    rw [hcomp]; rfl

lemma actPair_conj {α : MulAut F2} {p q : S5 × S5} (h : ConjPair p q) :
    ConjPair (actPair α p) (actPair α q) := by
  obtain ⟨g, h1, h2⟩ := h
  have hhom : (MulAut.conj g).toMonoidHom.comp (pairToHom p) = pairToHom q := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> simp [pairToHom, MulAut.conj_apply, h1, h2]
  exact ⟨g, congrArg (fun φ => φ (α.symm x0)) hhom, congrArg (fun φ => φ (α.symm y0)) hhom⟩

lemma actPair_tauL (i : Fin 10) : ConjPair (actPair tauL (orbPair i)) (orbPair (permL i)) := by
  have h : actPair tauL (orbPair i) = ((orbPair i).1 * (orbPair i).2, (orbPair i).2) := by
    change (pairToHom (orbPair i) (tauL.invFun x0), pairToHom (orbPair i) (tauL.invFun y0)) = _
    simp [tauL, pairToHom, x0, y0]
  rw [h]; exact orbPair_L i

lemma actPair_tauR (i : Fin 10) : ConjPair (actPair tauR (orbPair i)) (orbPair (permR i)) := by
  have h : actPair tauR (orbPair i) = ((orbPair i).1, (orbPair i).2 * (orbPair i).1) := by
    change (pairToHom (orbPair i) (tauR.invFun x0), pairToHom (orbPair i) (tauR.invFun y0)) = _
    simp [tauR, pairToHom, x0, y0]
  rw [h]; exact orbPair_R i

lemma H_aut_preserves_orb (α : MulAut F2) (hα : α ∈ H_aut) :
    ∀ i : Fin 10, ∃ j : Fin 10, ConjPair (actPair α (orbPair i)) (orbPair j) := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hα
  · rintro _ (rfl | rfl) i
    · exact ⟨permL i, actPair_tauL i⟩
    · exact ⟨permR i, actPair_tauR i⟩
  · intro i; exact ⟨i, by rw [actPair_one]; exact conjPair_refl _⟩
  · intro a b _ _ ha hb i
    obtain ⟨j, hj⟩ := hb i
    obtain ⟨k, hk⟩ := ha j
    exact ⟨k, by rw [actPair_mul]; exact conjPair_trans (actPair_conj hj) hk⟩
  · intro a _ ha i
    have hfun : ∃ f : Fin 10 → Fin 10, ∀ j, ConjPair (actPair a (orbPair j)) (orbPair (f j)) :=
      ⟨fun j => (ha j).choose, fun j => (ha j).choose_spec⟩
    obtain ⟨f, hf⟩ := hfun
    have hinj : Function.Injective f := by
      intro j₁ j₂ hEq
      have h1 := hf j₁
      have h2 := hf j₂
      rw [hEq] at h1
      have h3 : ConjPair (actPair a (orbPair j₁)) (actPair a (orbPair j₂)) :=
        conjPair_trans h1 (conjPair_symm h2)
      have h4 : ConjPair (actPair (a⁻¹ * a) (orbPair j₁)) (actPair (a⁻¹ * a) (orbPair j₂)) := by
        rw [actPair_mul, actPair_mul]; exact actPair_conj h3
      rw [inv_mul_cancel, actPair_one, actPair_one] at h4
      exact orbPair_disjoint j₁ j₂ h4
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
    obtain ⟨j, hj⟩ := hsurj i
    refine ⟨j, ?_⟩
    have h1 := hf j
    rw [hj] at h1
    have h2 := actPair_conj (α := a⁻¹) (conjPair_symm h1)
    rwa [← actPair_mul, inv_mul_cancel, actPair_one] at h2

noncomputable def rhoHFun (α : H_aut) (i : Fin 10) : Fin 10 :=
  (H_aut_preserves_orb α.1 α.2 i).choose

lemma rhoHFun_spec (α : H_aut) (i : Fin 10) :
    ConjPair (actPair α.1 (orbPair i)) (orbPair (rhoHFun α i)) :=
  (H_aut_preserves_orb α.1 α.2 i).choose_spec

lemma rhoHFun_inj (α : H_aut) : Function.Injective (rhoHFun α) := by
  intro i₁ i₂ heq
  have h1 := rhoHFun_spec α i₁
  have h2 := rhoHFun_spec α i₂
  rw [heq] at h1
  have h3 := actPair_conj (α := α.1⁻¹) (conjPair_trans h1 (conjPair_symm h2))
  rw [← actPair_mul, ← actPair_mul, inv_mul_cancel, actPair_one, actPair_one] at h3
  exact orbPair_disjoint i₁ i₂ h3

noncomputable def rhoH : H_aut →* Equiv.Perm (Fin 10) :=
  { toFun := fun α =>
      Equiv.ofBijective (rhoHFun α) ⟨rhoHFun_inj α, Finite.injective_iff_surjective.mp (rhoHFun_inj α)⟩
    map_one' := by
      apply Equiv.ext; intro i
      change rhoHFun 1 i = i
      have h : ConjPair (actPair 1 (orbPair i)) (orbPair (rhoHFun 1 i)) := rhoHFun_spec 1 i
      rw [actPair_one] at h
      exact (orbPair_disjoint i _ h).symm
    map_mul' := fun α β => by
      apply Equiv.ext; intro i
      change rhoHFun (α * β) i = rhoHFun α (rhoHFun β i)
      have hβ := rhoHFun_spec β i
      have hα := rhoHFun_spec α (rhoHFun β i)
      have hαβ : ConjPair (actPair (α.1 * β.1) (orbPair i)) (orbPair (rhoHFun (α * β) i)) :=
        rhoHFun_spec (α * β) i
      rw [actPair_mul] at hαβ
      have htrans := conjPair_trans (actPair_conj hβ) hα
      exact orbPair_disjoint _ _ (conjPair_trans (conjPair_symm hαβ) htrans) }

lemma rhoH_spec (α : H_aut) (i : Fin 10) :
    ConjPair (actPair α.1 (orbPair i)) (orbPair (rhoH α i)) :=
  rhoHFun_spec α i

lemma rhoH_tauL : rhoH ⟨tauL, Subgroup.subset_closure (Or.inl rfl)⟩ = permL := by
  apply Equiv.ext; intro i
  exact orbPair_disjoint _ _ (conjPair_trans (conjPair_symm (rhoH_spec _ i)) (actPair_tauL i))

lemma rhoH_tauR : rhoH ⟨tauR, Subgroup.subset_closure (Or.inr rfl)⟩ = permR := by
  apply Equiv.ext; intro i
  exact orbPair_disjoint _ _ (conjPair_trans (conjPair_symm (rhoH_spec _ i)) (actPair_tauR i))

lemma closure_permLR_eq_top : Subgroup.closure ({permL, permR} : Set (Equiv.Perm (Fin 10))) = ⊤ := by
  set K := Subgroup.closure ({permL, permR} : Set (Equiv.Perm (Fin 10)))
  have hL : permL ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have hR : permR ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hL15 : permL ^ 15 ∈ K := pow_mem hL 15
  have hswap0 : ∀ k : Fin 10, Equiv.swap (0 : Fin 10) k ∈ K := by
    intro k
    fin_cases k
    · change Equiv.swap (0 : Fin 10) 0 ∈ K; rw [Equiv.swap_self]; exact one_mem K
    · change Equiv.swap (0 : Fin 10) 1 ∈ K
      have h : Equiv.swap (0 : Fin 10) 1 =
          (permL * permR * permL * permR) * permL ^ 15 * (permL * permR * permL * permR)⁻¹ := by decide
      have hw : permL * permR * permL * permR ∈ K := mul_mem (mul_mem (mul_mem hL hR) hL) hR
      rw [h]; exact mul_mem (mul_mem hw hL15) (inv_mem hw)
    · change Equiv.swap (0 : Fin 10) 2 ∈ K
      have h : Equiv.swap (0 : Fin 10) 2 =
          (permR ^ 3) * permL ^ 15 * (permR ^ 3)⁻¹ := by decide
      rw [h]; exact mul_mem (mul_mem (pow_mem hR 3) hL15) (inv_mem (pow_mem hR 3))
    · change Equiv.swap (0 : Fin 10) 3 ∈ K
      have h : Equiv.swap (0 : Fin 10) 3 =
          ((permR⁻¹) ^ 3) * permL ^ 15 * ((permR⁻¹) ^ 3)⁻¹ := by decide
      rw [h]; exact mul_mem (mul_mem (pow_mem (inv_mem hR) 3) hL15) (inv_mem (pow_mem (inv_mem hR) 3))
    · change Equiv.swap (0 : Fin 10) 4 ∈ K
      have h : Equiv.swap (0 : Fin 10) 4 =
          (permR * permL * permR ^ 3) * permL ^ 15 * (permR * permL * permR ^ 3)⁻¹ := by decide
      rw [h]; exact mul_mem (mul_mem (mul_mem (mul_mem hR hL) (pow_mem hR 3)) hL15)
        (inv_mem (mul_mem (mul_mem hR hL) (pow_mem hR 3)))
    · change Equiv.swap (0 : Fin 10) 5 ∈ K
      have h : Equiv.swap (0 : Fin 10) 5 =
          (permR ^ 2 * permL * permR * permL ^ 2 * permR) * permL ^ 15 *
          (permR ^ 2 * permL * permR * permL ^ 2 * permR)⁻¹ := by decide
      have hw : permR ^ 2 * permL * permR * permL ^ 2 * permR ∈ K :=
        mul_mem (mul_mem (mul_mem (mul_mem (pow_mem hR 2) hL) hR) (pow_mem hL 2)) hR
      rw [h]; exact mul_mem (mul_mem hw hL15) (inv_mem hw)
    · change Equiv.swap (0 : Fin 10) 6 ∈ K
      have h : Equiv.swap (0 : Fin 10) 6 =
          (permR⁻¹ * permL⁻¹ * (permR⁻¹) ^ 3) * permL ^ 15 *
          (permR⁻¹ * permL⁻¹ * (permR⁻¹) ^ 3)⁻¹ := by decide
      have hw : permR⁻¹ * permL⁻¹ * (permR⁻¹) ^ 3 ∈ K :=
        mul_mem (mul_mem (inv_mem hR) (inv_mem hL)) (pow_mem (inv_mem hR) 3)
      rw [h]; exact mul_mem (mul_mem hw hL15) (inv_mem hw)
    · change Equiv.swap (0 : Fin 10) 7 ∈ K
      have h : Equiv.swap (0 : Fin 10) 7 =
          (permL ^ 2 * permR ^ 3) * permL ^ 15 * (permL ^ 2 * permR ^ 3)⁻¹ := by decide
      have hw : permL ^ 2 * permR ^ 3 ∈ K := mul_mem (pow_mem hL 2) (pow_mem hR 3)
      rw [h]; exact mul_mem (mul_mem hw hL15) (inv_mem hw)
    · change Equiv.swap (0 : Fin 10) 8 ∈ K
      have h : Equiv.swap (0 : Fin 10) 8 =
          (permL⁻¹ * permR⁻¹ * permL⁻¹ * permR⁻¹) * permL ^ 15 *
          (permL⁻¹ * permR⁻¹ * permL⁻¹ * permR⁻¹)⁻¹ := by decide
      have hw : permL⁻¹ * permR⁻¹ * permL⁻¹ * permR⁻¹ ∈ K :=
        mul_mem (mul_mem (mul_mem (inv_mem hL) (inv_mem hR)) (inv_mem hL)) (inv_mem hR)
      rw [h]; exact mul_mem (mul_mem hw hL15) (inv_mem hw)
    · change Equiv.swap (0 : Fin 10) 9 ∈ K
      have h : Equiv.swap (0 : Fin 10) 9 = permL ^ 15 := by decide
      rw [h]; exact hL15
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨i, j, hij, rfl⟩
  by_cases hi : i = 0
  · subst hi; exact hswap0 j
  · by_cases hj : j = 0
    · subst hj; rw [Equiv.swap_comm]; exact hswap0 i
    · have hconj_all : ∀ a b : Fin 10, a ≠ 0 → b ≠ 0 → a ≠ b →
          Equiv.swap a b = Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a := by
        decide +kernel
      have hconj := hconj_all i j hi hj hij
      rw [hconj]
      exact mul_mem (mul_mem (hswap0 i) (hswap0 j)) (hswap0 i)

lemma rhoH_surjective : Function.Surjective rhoH := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_permLR_eq_top, Subgroup.closure_le]
  rintro σ (rfl | rfl)
  · exact ⟨⟨tauL, Subgroup.subset_closure (Or.inl rfl)⟩, rhoH_tauL⟩
  · exact ⟨⟨tauR, Subgroup.subset_closure (Or.inr rfl)⟩, rhoH_tauR⟩

-- Abelianization mod m: F2 →* Multiplicative (ZMod m × ZMod m)
def abF2 (m : ℕ) : F2 →* Multiplicative (ZMod m × ZMod m) :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1))

def abMatrix (m : ℕ) (α : MulAut F2) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  let v0 := Multiplicative.toAdd (abF2 m (α x0))
  let v1 := Multiplicative.toAdd (abF2 m (α y0))
  !![v0.1, v1.1; v0.2, v1.2]

lemma abF2_apply_aut (m : ℕ) (α : MulAut F2) (w : F2) :
    let v := Multiplicative.toAdd (abF2 m w)
    let M := abMatrix m α
    Multiplicative.toAdd (abF2 m (α w)) =
      (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [abF2]; rfl
  | of i =>
    fin_cases i <;> simp [abF2, abMatrix, x0, y0]
  | inv_of i =>
    fin_cases i <;> (simp [abF2, abMatrix, x0, y0]; rfl)
  | mul a b ha hb =>
    simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add] at ha hb ⊢
    rw [ha, hb]
    ext <;> dsimp <;> ring

lemma abMatrix_one (m : ℕ) : abMatrix m 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [abMatrix, abF2, x0, y0]

lemma abMatrix_mul (m : ℕ) (α β : MulAut F2) :
    abMatrix m (α * β) = abMatrix m α * abMatrix m β := by
  ext i j
  have h0 := abF2_apply_aut m α (β x0)
  have h1 := abF2_apply_aut m α (β y0)
  fin_cases i <;> fin_cases j <;>
    simp [abMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 ⊢
  · exact congrArg Prod.fst h0
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.snd h0
  · exact congrArg Prod.snd h1

lemma abMatrix_det_H (m : ℕ) (α : MulAut F2) (hα : α ∈ H_aut) : (abMatrix m α).det = 1 := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hα
  · rintro _ (rfl | rfl)
    · simp [abMatrix, tauL, abF2, x0, y0, Matrix.det_fin_two]
    · simp [abMatrix, tauR, abF2, x0, y0, Matrix.det_fin_two]
  · rw [abMatrix_one, Matrix.det_one]
  · intro a b _ _ ha hb
    rw [abMatrix_mul, Matrix.det_mul, ha, hb, one_mul]
  · intro a _ ha
    have hmul : (abMatrix m a⁻¹).det * (abMatrix m a).det = 1 := by
      rw [← Matrix.det_mul, ← abMatrix_mul, inv_mul_cancel, abMatrix_one, Matrix.det_one]
    rwa [ha, mul_one] at hmul

def abSL (m : ℕ) : H_aut →* Matrix.SpecialLinearGroup (Fin 2) (ZMod m) where
  toFun α := ⟨abMatrix m α.1, abMatrix_det_H m α.1 α.2⟩
  map_one' := Subtype.ext (abMatrix_one m)
  map_mul' α β := Subtype.ext (abMatrix_mul m α.1 β.1)

lemma exists_congruence_aut (m : ℕ) [NeZero m] :
    ∃ α : MulAut F2, abMatrix m α = 1 ∧
      ConjPair (pairToHom (orbPair 0) (α x0), pairToHom (orbPair 0) (α y0)) (orbPair 2) := by
  -- Let H' = rhoH⁻¹(A10) ≤ H_aut, so rhoH' : H' →* A10 is surjective.
  let H' : Subgroup H_aut := A10.comap rhoH
  let rhoH' : H' →* A10 := (rhoH.comp H'.subtype).codRestrict A10 (fun x => x.2)
  have hsurj : Function.Surjective rhoH' := by
    intro y
    obtain ⟨g, hg⟩ := rhoH_surjective y.1
    exact ⟨⟨g, by change rhoH g ∈ A10; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
  let K : Subgroup H' := ((abSL m).comp H'.subtype).ker
  have : IsSimpleGroup A10 := isSimpleGroup_A10
  have hnorm : (K.map rhoH').Normal :=
    ⟨fun n hn g => by
      obtain ⟨a, ha, rfl⟩ := hn
      obtain ⟨b, rfl⟩ := hsurj g
      exact ⟨b * a * b⁻¹, Subgroup.Normal.conj_mem inferInstance a ha b, by simp⟩⟩
  have htop : K.map rhoH' = ⊤ := by
    rcases hnorm.eq_bot_or_eq_top with hbot | htop
    · exfalso
      have hKle : K ≤ rhoH'.ker := by
        intro g hg
        have : rhoH' g ∈ K.map rhoH' := ⟨g, hg, rfl⟩
        rw [hbot, Subgroup.mem_bot] at this
        exact this
      exact no_surj_sl2_zmod_A10 m ((abSL m).comp H'.subtype).range
        (liftRangeOfKerLe ((abSL m).comp H'.subtype) rhoH' hKle)
        (liftRangeOfKerLe_surjective ((abSL m).comp H'.subtype) rhoH' hKle hsurj)
    · exact htop
  -- Pick the 3-cycle (0 2 1) ∈ A10 mapping 0 to 2!
  let σ : Equiv.Perm (Fin 10) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hσ_mem : σ ∈ A10 := Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; rfl)
  have hσ_0 : σ 0 = 2 := by decide
  have hmem : (⟨σ, hσ_mem⟩ : A10) ∈ K.map rhoH' := by rw [htop]; trivial
  obtain ⟨g, hgK, hg_eq⟩ := hmem
  -- Take α = g.1.1⁻¹! Since g ∈ K, abSL m g.1 = 1, so abMatrix m α = 1!
  refine ⟨g.1.1⁻¹, ?_, ?_⟩
  · have h1 : abMatrix m g.1.1 = 1 := congrArg Subtype.val hgK
    have hinv : abMatrix m g.1.1⁻¹ * abMatrix m g.1.1 = 1 := by
      rw [← abMatrix_mul, inv_mul_cancel, abMatrix_one]
    rwa [h1, mul_one] at hinv
  · have hspec := rhoH_spec g.1 0
    have hrho : rhoH g.1 0 = 2 := by
      have : rhoH g.1 = σ := congrArg Subtype.val hg_eq
      rw [this, hσ_0]
    rw [hrho] at hspec
    exact hspec

/-! Section 5: Compactness in `(F2Hat)^4` yields `ψ ∈ IAut ⊓ nielsenSubgroup` -/


lemma qU_eq_iff (U : OpenNormalSubgroup F2Hat) {x y : F2Hat} :
    QuotientGroup.mk' U.toSubgroup x = QuotientGroup.mk' U.toSubgroup y ↔ x * y⁻¹ ∈ U := by
  have : U.toSubgroup.Normal := U.isNormal'
  change (x : F2Hat ⧸ U.toSubgroup) = (y : F2Hat ⧸ U.toSubgroup) ↔ x * y⁻¹ ∈ U.toSubgroup
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

lemma eq_of_proj_eq {a b : F2Hat}
    (h : ∀ U : OpenNormalSubgroup F2Hat, a * b⁻¹ ∈ U) : a = b := by
  apply eq_of_mul_inv_eq_one
  by_contra hne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := F2Hat) isOpen_compl_singleton (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
  exact hU (h U) rfl

lemma continuous_hom_agree_of_gens {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (f₁ f₂ : F2Hat →* G) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hx : f₁ (etaF2 x0) = f₂ (etaF2 x0)) (hy : f₁ (etaF2 y0) = f₂ (etaF2 y0)) :
    ∀ z : F2Hat, f₁ z = f₂ z := by
  have hF2_hom : f₁.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom =
      f₂.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i
    · exact hx
    · exact hy
  have hF2 : ∀ w : F2, f₁ (etaF2 w) = f₂ (etaF2 w) :=
    fun w => congrArg (fun φ => φ w) hF2_hom
  intro z
  have hdense := ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of F2)
  exact congrFun (hdense.equalizer hf₁ hf₂ (funext hF2)) z

lemma mem_commutator_closure_of_forall_abelian_quotient (w : F2Hat)
    (h : ∀ U : OpenNormalSubgroup F2Hat, commutator F2Hat ≤ U.toSubgroup → w ∈ U) :
    w ∈ (commutator F2Hat).topologicalClosure := by
  by_contra hnot
  set C : Subgroup F2Hat := (commutator F2Hat).topologicalClosure
  have hC_closed : IsClosed (C : Set F2Hat) := Subgroup.isClosed_topologicalClosure _
  have hC_norm : C.Normal := Subgroup.is_normal_topologicalClosure (commutator F2Hat)
  have : ∀ W : OpenNormalSubgroup F2Hat, W.toSubgroup.Normal := fun W => W.isNormal'
  have h_open : IsOpen ((fun x => w * x) ⁻¹' (C : Set F2Hat)ᶜ) :=
    hC_closed.isOpen_compl.preimage (continuous_mul_left w)
  have h1_mem : (1 : F2Hat) ∈ (fun x => w * x) ⁻¹' (C : Set F2Hat)ᶜ := by
    simpa using hnot
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h_open h1_mem
  -- Form U = C ⊔ V, which is an OpenNormalSubgroup containing commutator F2Hat
  let Usub : Subgroup F2Hat := C ⊔ V.toSubgroup
  have hU_open : IsOpen (Usub : Set F2Hat) := by
    have heq : (Usub : Set F2Hat) = ⋃ c ∈ (C : Set F2Hat), (fun x => c * x) '' (V : Set F2Hat) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · intro hz
        change z ∈ C ⊔ V.toSubgroup at hz
        rw [Subgroup.mem_sup_of_normal_right] at hz
        obtain ⟨c, hc, v, hv, rfl⟩ := hz
        exact ⟨c, hc, v, hv, rfl⟩
      · rintro ⟨c, hc, v, hv, rfl⟩
        exact mul_mem (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right hv)
    rw [heq]
    exact isOpen_biUnion fun c _ => (Homeomorph.mulLeft c).isOpenMap _ V.isOpen'
  have hU_norm : Usub.Normal := Subgroup.sup_normal C V.toSubgroup
  let U : OpenNormalSubgroup F2Hat :=
    { toSubgroup := Usub, isOpen' := hU_open, isNormal' := hU_norm }
  have hcomm_le : commutator F2Hat ≤ U.toSubgroup :=
    (Subgroup.le_topologicalClosure _).trans le_sup_left
  have hwU : w ∈ U := h U hcomm_le
  rw [show (w ∈ U) = (w ∈ C ⊔ V.toSubgroup) from rfl, Subgroup.mem_sup_of_normal_right] at hwU
  obtain ⟨c, hc, v, hv, hcv⟩ := hwU
  have hv_inv : v⁻¹ ∈ V := inv_mem hv
  have hbad : w * v⁻¹ ∉ C := hV hv_inv
  apply hbad
  rw [← hcv, mul_inv_cancel_right]
  exact hc


abbrev PS5 : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of S5)

def toS5 : PS5 →* S5 where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

def pair0PS5 : F2 →* PS5 where
  toFun w := pairToHom (orbPair 0) w
  map_one' := map_one (pairToHom (orbPair 0))
  map_mul' := map_mul (pairToHom (orbPair 0))

noncomputable def pi0Hom : F2Hat ⟶ PS5 :=
  ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom pair0PS5)

noncomputable def pi0S5 : F2Hat →* S5 :=
  toS5.comp pi0Hom.hom.toMonoidHom

lemma pi0S5_eta (w : F2) : pi0S5 (etaF2 w) = pairToHom (orbPair 0) w :=
  congrArg toS5 (lift_eta_apply pair0PS5 w)

lemma pi0S5_xTwo : pi0S5 xTwo = (orbPair 0).1 := by
  have hlift : pi0S5 xTwo =
      (pairToHom (orbPair 0) x0) ^ expMod5 (orderOf (pairToHom (orbPair 0) x0)) rTwo :=
    congrArg toS5 (lift_xPow5_finite (pairToHom (orbPair 0)) rTwo rTwo_compat)
  rw [hlift]
  have hpx : pairToHom (orbPair 0) x0 = (orbPair 0).1 := by simp [pairToHom, x0]
  rw [hpx, orbPair_0_orders.1]
  have hmod : expMod5 3 rTwo ≡ 1 [MOD 3] := by
    have := expMod5_mod_coprime (n := 3) (by decide) rTwo
    have hfac : (3 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    simpa [hfac] using this
  have hpow : (orbPair 0).1 ^ expMod5 3 rTwo = (orbPair 0).1 ^ 1 :=
    (pow_eq_pow_iff_modEq (x := (orbPair 0).1)).mpr (by rw [orbPair_0_orders.1]; exact hmod)
  simpa using hpow

lemma exists_psi_in_IAut_nielsen :
    ∃ ψ : AutF2Hat, ψ ∈ IAut ∧ ψ ∈ nielsenSubgroup ∧
      ConjPair (pi0S5 (ψ.1 (etaF2 x0)), pi0S5 (ψ.1 (etaF2 y0))) (orbPair 2) := by
  let T := F2Hat × F2Hat × F2Hat × F2Hat
  let pt : MulAut F2 → T := fun α =>
    (etaF2 (α x0), etaF2 (α y0), etaF2 (α.symm x0), etaF2 (α.symm y0))
  let S : ℕ+ → Set (MulAut F2) := fun m =>
    {α | abMatrix m.1 α = 1 ∧
      ConjPair (pairToHom (orbPair 0) (α x0), pairToHom (orbPair 0) (α y0)) (orbPair 2)}
  let F : ℕ+ → Set T := fun m => closure (pt '' S m)
  have hF_closed : ∀ m : ℕ+, IsClosed (F m) := fun _ => isClosed_closure
  have hF_nonempty : ∀ m : ℕ+, (F m).Nonempty := by
    intro m
    have : NeZero m.1 := ⟨m.2.ne'⟩
    obtain ⟨α, hα1, hα2⟩ := exists_congruence_aut m.1
    exact ⟨pt α, subset_closure ⟨α, ⟨hα1, hα2⟩, rfl⟩⟩
  have hF_dir : Directed (· ⊇ ·) F := by
    intro m₁ m₂
    refine ⟨m₁ * m₂, ?_, ?_⟩
    · apply closure_mono; apply Set.image_mono
      intro α ⟨hab, hconj⟩
      refine ⟨?_, hconj⟩
      have hdvd : m₁.1 ∣ (m₁ * m₂).1 := dvd_mul_right m₁.1 m₂.1
      have hcast : ∀ i j : Fin 2, ZMod.castHom hdvd (ZMod m₁.1) (abMatrix (m₁ * m₂).1 α i j) =
          abMatrix m₁.1 α i j := by
        -- Prove via hom compatibility ZMod.castHom hdvd ∘ abF2 (m₁*m₂) = abF2 m₁
        let cHom : Multiplicative (ZMod (m₁ * m₂).1 × ZMod (m₁ * m₂).1) →*
            Multiplicative (ZMod m₁.1 × ZMod m₁.1) :=
          { toFun := fun z => Multiplicative.ofAdd
              (ZMod.castHom hdvd (ZMod m₁.1) (Multiplicative.toAdd z).1,
               ZMod.castHom hdvd (ZMod m₁.1) (Multiplicative.toAdd z).2)
            map_one' := by
              change Multiplicative.ofAdd
                (ZMod.castHom hdvd (ZMod m₁.1) 0, ZMod.castHom hdvd (ZMod m₁.1) 0) = 1
              rw [map_zero]; rfl
            map_mul' := fun x y => by
              change Multiplicative.ofAdd
                (ZMod.castHom hdvd (ZMod m₁.1) ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1),
                 ZMod.castHom hdvd (ZMod m₁.1) ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2)) = _
              rw [map_add, map_add]; rfl }
        have hcHom_eq : cHom.comp (abF2 (m₁ * m₂).1) = abF2 m₁.1 := by
          apply FreeGroup.ext_hom
          intro k; fin_cases k
          · change cHom (abF2 (m₁ * m₂).1 x0) = abF2 m₁.1 x0
            have hx_hi : abF2 (m₁ * m₂).1 x0 = Multiplicative.ofAdd (1, 0) := by simp [abF2, x0]
            have hx_lo : abF2 m₁.1 x0 = Multiplicative.ofAdd (1, 0) := by simp [abF2, x0]
            rw [hx_hi, hx_lo]
            change Multiplicative.ofAdd
              (ZMod.castHom hdvd (ZMod m₁.1) 1, ZMod.castHom hdvd (ZMod m₁.1) 0) = _
            rw [map_one, map_zero]
          · change cHom (abF2 (m₁ * m₂).1 y0) = abF2 m₁.1 y0
            have hy_hi : abF2 (m₁ * m₂).1 y0 = Multiplicative.ofAdd (0, 1) := by simp [abF2, y0]
            have hy_lo : abF2 m₁.1 y0 = Multiplicative.ofAdd (0, 1) := by simp [abF2, y0]
            rw [hy_hi, hy_lo]
            change Multiplicative.ofAdd
              (ZMod.castHom hdvd (ZMod m₁.1) 0, ZMod.castHom hdvd (ZMod m₁.1) 1) = _
            rw [map_one, map_zero]
        have hhom : ∀ w : F2,
            (ZMod.castHom hdvd (ZMod m₁.1) (Multiplicative.toAdd (abF2 (m₁ * m₂).1 w)).1,
             ZMod.castHom hdvd (ZMod m₁.1) (Multiplicative.toAdd (abF2 (m₁ * m₂).1 w)).2) =
            Multiplicative.toAdd (abF2 m₁.1 w) :=
          fun w => congrArg Multiplicative.toAdd (congrArg (fun φ => φ w) hcHom_eq)
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [abMatrix, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact congrArg Prod.fst (hhom (α x0))
        · exact congrArg Prod.fst (hhom (α y0))
        · exact congrArg Prod.snd (hhom (α x0))
        · exact congrArg Prod.snd (hhom (α y0))
      ext i j
      rw [← hcast i j, hab]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne hij, map_zero]
    · apply closure_mono; apply Set.image_mono
      intro α ⟨hab, hconj⟩
      refine ⟨?_, hconj⟩
      have hdvd : m₂.1 ∣ (m₁ * m₂).1 := dvd_mul_left m₂.1 m₁.1
      have hcast : ∀ i j : Fin 2, ZMod.castHom hdvd (ZMod m₂.1) (abMatrix (m₁ * m₂).1 α i j) =
          abMatrix m₂.1 α i j := by
        let cHom : Multiplicative (ZMod (m₁ * m₂).1 × ZMod (m₁ * m₂).1) →*
            Multiplicative (ZMod m₂.1 × ZMod m₂.1) :=
          { toFun := fun z => Multiplicative.ofAdd
              (ZMod.castHom hdvd (ZMod m₂.1) (Multiplicative.toAdd z).1,
               ZMod.castHom hdvd (ZMod m₂.1) (Multiplicative.toAdd z).2)
            map_one' := by
              change Multiplicative.ofAdd
                (ZMod.castHom hdvd (ZMod m₂.1) 0, ZMod.castHom hdvd (ZMod m₂.1) 0) = 1
              rw [map_zero]; rfl
            map_mul' := fun x y => by
              change Multiplicative.ofAdd
                (ZMod.castHom hdvd (ZMod m₂.1) ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1),
                 ZMod.castHom hdvd (ZMod m₂.1) ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2)) = _
              rw [map_add, map_add]; rfl }
        have hcHom_eq : cHom.comp (abF2 (m₁ * m₂).1) = abF2 m₂.1 := by
          apply FreeGroup.ext_hom
          intro k; fin_cases k
          · change cHom (abF2 (m₁ * m₂).1 x0) = abF2 m₂.1 x0
            have hx_hi : abF2 (m₁ * m₂).1 x0 = Multiplicative.ofAdd (1, 0) := by simp [abF2, x0]
            have hx_lo : abF2 m₂.1 x0 = Multiplicative.ofAdd (1, 0) := by simp [abF2, x0]
            rw [hx_hi, hx_lo]
            change Multiplicative.ofAdd
              (ZMod.castHom hdvd (ZMod m₂.1) 1, ZMod.castHom hdvd (ZMod m₂.1) 0) = _
            rw [map_one, map_zero]
          · change cHom (abF2 (m₁ * m₂).1 y0) = abF2 m₂.1 y0
            have hy_hi : abF2 (m₁ * m₂).1 y0 = Multiplicative.ofAdd (0, 1) := by simp [abF2, y0]
            have hy_lo : abF2 m₂.1 y0 = Multiplicative.ofAdd (0, 1) := by simp [abF2, y0]
            rw [hy_hi, hy_lo]
            change Multiplicative.ofAdd
              (ZMod.castHom hdvd (ZMod m₂.1) 0, ZMod.castHom hdvd (ZMod m₂.1) 1) = _
            rw [map_one, map_zero]
        have hhom : ∀ w : F2,
            (ZMod.castHom hdvd (ZMod m₂.1) (Multiplicative.toAdd (abF2 (m₁ * m₂).1 w)).1,
             ZMod.castHom hdvd (ZMod m₂.1) (Multiplicative.toAdd (abF2 (m₁ * m₂).1 w)).2) =
            Multiplicative.toAdd (abF2 m₂.1 w) :=
          fun w => congrArg Multiplicative.toAdd (congrArg (fun φ => φ w) hcHom_eq)
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [abMatrix, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact congrArg Prod.fst (hhom (α x0))
        · exact congrArg Prod.fst (hhom (α y0))
        · exact congrArg Prod.snd (hhom (α x0))
        · exact congrArg Prod.snd (hhom (α y0))
      ext i j
      rw [← hcast i j, hab]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne hij, map_zero]
  have hne_inter : (⋂ m : ℕ+, F m).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir hF_nonempty
      (fun m => (hF_closed m).isCompact) hF_closed
  obtain ⟨⟨u1, u2, v1, v2⟩, hmem⟩ := hne_inter
  rw [Set.mem_iInter] at hmem
  -- Helper to pick α ∈ S m arbitrarily close to (u1, u2, v1, v2)
  have h_approx : ∀ (m : ℕ+) (U₁ U₂ V₁ V₂ : OpenNormalSubgroup F2Hat),
      ∃ α ∈ S m,
        etaF2 (α x0) * u1⁻¹ ∈ U₁ ∧ etaF2 (α y0) * u2⁻¹ ∈ U₂ ∧
        etaF2 (α.symm x0) * v1⁻¹ ∈ V₁ ∧ etaF2 (α.symm y0) * v2⁻¹ ∈ V₂ := by
    intro m U₁ U₂ V₁ V₂
    let O₁ : Set F2Hat := {z | z * u1⁻¹ ∈ U₁}
    let O₂ : Set F2Hat := {z | z * u2⁻¹ ∈ U₂}
    let O₃ : Set F2Hat := {z | z * v1⁻¹ ∈ V₁}
    let O₄ : Set F2Hat := {z | z * v2⁻¹ ∈ V₂}
    have hO₁ : IsOpen O₁ := U₁.isOpen'.preimage (continuous_mul_right u1⁻¹)
    have hO₂ : IsOpen O₂ := U₂.isOpen'.preimage (continuous_mul_right u2⁻¹)
    have hO₃ : IsOpen O₃ := V₁.isOpen'.preimage (continuous_mul_right v1⁻¹)
    have hO₄ : IsOpen O₄ := V₂.isOpen'.preimage (continuous_mul_right v2⁻¹)
    let O : Set T := O₁ ×ˢ (O₂ ×ˢ (O₃ ×ˢ O₄))
    have hO : IsOpen O := hO₁.prod (hO₂.prod (hO₃.prod hO₄))
    have hpt_O : (u1, u2, v1, v2) ∈ O :=
      ⟨by simp [O₁], by simp [O₂], by simp [O₃], by simp [O₄]⟩
    obtain ⟨_, ⟨h1, h2, h3, h4⟩, α, hαS, rfl⟩ := mem_closure_iff.mp (hmem m) O hO hpt_O
    exact ⟨α, hαS, h1, h2, h3, h4⟩
  -- Define f, g : F2Hat ⟶ F2Hat
  let f : F2Hat ⟶ F2Hat := ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then u1 else u2)))
  let g : F2Hat ⟶ F2Hat := ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then v1 else v2)))
  have hfx : f (etaF2 x0) = u1 := (lift_eta_apply _ x0).trans (by simp [x0])
  have hfy : f (etaF2 y0) = u2 := (lift_eta_apply _ y0).trans (by simp [y0])
  have hgx : g (etaF2 x0) = v1 := (lift_eta_apply _ x0).trans (by simp [x0])
  have hgy : g (etaF2 y0) = v2 := (lift_eta_apply _ y0).trans (by simp [y0])
  -- Show f ≫ g = 𝟙 and g ≫ f = 𝟙
  have hfg : f ≫ g = 𝟙 F2Hat := by
    have hgen : ∀ z ∈ ({x0, y0} : Set F2), g (f (etaF2 z)) = etaF2 z := by
      rintro z (rfl | rfl)
      · rw [hfx]
        apply eq_of_proj_eq
        intro U
        let V : OpenNormalSubgroup F2Hat :=
          { toOpenSubgroup := U.toOpenSubgroup.comap g.hom.toMonoidHom g.hom.continuous_toFun
            isNormal' := ⟨fun n hn a => by
              change g (a * n * a⁻¹) ∈ U
              rw [map_mul, map_mul, map_inv]
              exact U.isNormal'.conj_mem (g n) hn (g a)⟩ }
        obtain ⟨α, _, hu1, _, hv1, hv2⟩ := h_approx 1 V V U U
        let qU : F2Hat →* F2Hat ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
        have hq_hom : (qU.comp g.hom.toMonoidHom).comp
            (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom =
            (qU.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom).comp
              α.symm.toMonoidHom := by
          apply FreeGroup.ext_hom
          intro i; fin_cases i
          · change qU (g (etaF2 x0)) = qU (etaF2 (α.symm x0))
            rw [hgx]; exact ((qU_eq_iff U).mpr hv1).symm
          · change qU (g (etaF2 y0)) = qU (etaF2 (α.symm y0))
            rw [hgy]; exact ((qU_eq_iff U).mpr hv2).symm
        have hq_agree : ∀ t : F2, qU (g (etaF2 t)) = qU (etaF2 (α.symm t)) :=
          fun t => congrArg (fun φ => φ t) hq_hom
        have hstep1 : qU (g (etaF2 (α x0))) = qU (etaF2 x0) := by
          simpa using hq_agree (α x0)
        have hstep2 : qU (g (etaF2 (α x0))) = qU (g u1) := by
          apply (qU_eq_iff U).mpr
          rw [← map_inv, ← map_mul]
          exact hu1
        exact (qU_eq_iff U).mp (hstep2.symm.trans hstep1)
      · rw [hfy]
        apply eq_of_proj_eq
        intro U
        let V : OpenNormalSubgroup F2Hat :=
          { toOpenSubgroup := U.toOpenSubgroup.comap g.hom.toMonoidHom g.hom.continuous_toFun
            isNormal' := ⟨fun n hn a => by
              change g (a * n * a⁻¹) ∈ U
              rw [map_mul, map_mul, map_inv]
              exact U.isNormal'.conj_mem (g n) hn (g a)⟩ }
        obtain ⟨α, _, _, hu2, hv1, hv2⟩ := h_approx 1 V V U U
        let qU : F2Hat →* F2Hat ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
        have hq_hom : (qU.comp g.hom.toMonoidHom).comp
            (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom =
            (qU.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom).comp
              α.symm.toMonoidHom := by
          apply FreeGroup.ext_hom
          intro i; fin_cases i
          · change qU (g (etaF2 x0)) = qU (etaF2 (α.symm x0))
            rw [hgx]; exact ((qU_eq_iff U).mpr hv1).symm
          · change qU (g (etaF2 y0)) = qU (etaF2 (α.symm y0))
            rw [hgy]; exact ((qU_eq_iff U).mpr hv2).symm
        have hq_agree : ∀ t : F2, qU (g (etaF2 t)) = qU (etaF2 (α.symm t)) :=
          fun t => congrArg (fun φ => φ t) hq_hom
        have hstep1 : qU (g (etaF2 (α y0))) = qU (etaF2 y0) := by
          simpa using hq_agree (α y0)
        have hstep2 : qU (g (etaF2 (α y0))) = qU (g u2) := by
          apply (qU_eq_iff U).mpr
          rw [← map_inv, ← map_mul]
          exact hu2
        exact (qU_eq_iff U).mp (hstep2.symm.trans hstep1)
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    ext i
    fin_cases i
    · exact hgen x0 (Or.inl rfl)
    · exact hgen y0 (Or.inr rfl)
  have hgf : g ≫ f = 𝟙 F2Hat := by
    have hgen : ∀ z ∈ ({x0, y0} : Set F2), f (g (etaF2 z)) = etaF2 z := by
      rintro z (rfl | rfl)
      · rw [hgx]
        apply eq_of_proj_eq
        intro U
        let V : OpenNormalSubgroup F2Hat :=
          { toOpenSubgroup := U.toOpenSubgroup.comap f.hom.toMonoidHom f.hom.continuous_toFun
            isNormal' := ⟨fun n hn a => by
              change f (a * n * a⁻¹) ∈ U
              rw [map_mul, map_mul, map_inv]
              exact U.isNormal'.conj_mem (f n) hn (f a)⟩ }
        obtain ⟨α, _, hu1, hu2, hv1, _⟩ := h_approx 1 U U V V
        let qU : F2Hat →* F2Hat ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
        have hq_hom : (qU.comp f.hom.toMonoidHom).comp
            (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom =
            (qU.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom).comp
              α.toMonoidHom := by
          apply FreeGroup.ext_hom
          intro i; fin_cases i
          · change qU (f (etaF2 x0)) = qU (etaF2 (α x0))
            rw [hfx]; exact ((qU_eq_iff U).mpr hu1).symm
          · change qU (f (etaF2 y0)) = qU (etaF2 (α y0))
            rw [hfy]; exact ((qU_eq_iff U).mpr hu2).symm
        have hq_agree : ∀ t : F2, qU (f (etaF2 t)) = qU (etaF2 (α t)) :=
          fun t => congrArg (fun φ => φ t) hq_hom
        have hstep1 : qU (f (etaF2 (α.symm x0))) = qU (etaF2 x0) := by
          simpa using hq_agree (α.symm x0)
        have hstep2 : qU (f (etaF2 (α.symm x0))) = qU (f v1) := by
          apply (qU_eq_iff U).mpr
          rw [← map_inv, ← map_mul]
          exact hv1
        exact (qU_eq_iff U).mp (hstep2.symm.trans hstep1)
      · rw [hgy]
        apply eq_of_proj_eq
        intro U
        let V : OpenNormalSubgroup F2Hat :=
          { toOpenSubgroup := U.toOpenSubgroup.comap f.hom.toMonoidHom f.hom.continuous_toFun
            isNormal' := ⟨fun n hn a => by
              change f (a * n * a⁻¹) ∈ U
              rw [map_mul, map_mul, map_inv]
              exact U.isNormal'.conj_mem (f n) hn (f a)⟩ }
        obtain ⟨α, _, hu1, hu2, _, hv2⟩ := h_approx 1 U U V V
        let qU : F2Hat →* F2Hat ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
        have hq_hom : (qU.comp f.hom.toMonoidHom).comp
            (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom =
            (qU.comp (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom).comp
              α.toMonoidHom := by
          apply FreeGroup.ext_hom
          intro i; fin_cases i
          · change qU (f (etaF2 x0)) = qU (etaF2 (α x0))
            rw [hfx]; exact ((qU_eq_iff U).mpr hu1).symm
          · change qU (f (etaF2 y0)) = qU (etaF2 (α y0))
            rw [hfy]; exact ((qU_eq_iff U).mpr hu2).symm
        have hq_agree : ∀ t : F2, qU (f (etaF2 t)) = qU (etaF2 (α t)) :=
          fun t => congrArg (fun φ => φ t) hq_hom
        have hstep1 : qU (f (etaF2 (α.symm y0))) = qU (etaF2 y0) := by
          simpa using hq_agree (α.symm y0)
        have hstep2 : qU (f (etaF2 (α.symm y0))) = qU (f v2) := by
          apply (qU_eq_iff U).mpr
          rw [← map_inv, ← map_mul]
          exact hv2
        exact (qU_eq_iff U).mp (hstep2.symm.trans hstep1)
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    ext i
    fin_cases i
    · exact hgen x0 (Or.inl rfl)
    · exact hgen y0 (Or.inr rfl)
  let ψ : AutF2Hat :=
    ⟨{ toFun := f
       invFun := g
       left_inv := fun z => by
         have := congrArg (fun k : F2Hat ⟶ F2Hat => k z) hfg
         simpa [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply] using this
       right_inv := fun z => by
         have := congrArg (fun k : F2Hat ⟶ F2Hat => k z) hgf
         simpa [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply] using this
       map_mul' := map_mul f.hom },
     ⟨f.hom.continuous_toFun, g.hom.continuous_toFun⟩⟩
  refine ⟨ψ, ?_, ?_, ?_⟩
  · -- ψ ∈ IAut
    intro z
    apply mem_commutator_closure_of_forall_abelian_quotient
    intro U hcommU
    let Q := F2Hat ⧸ U.toSubgroup
    have : Finite Q := inferInstance
    letI : Fintype Q := Fintype.ofFinite Q
    let m : ℕ+ := ⟨Fintype.card Q, Fintype.card_pos⟩
    obtain ⟨α, hαS, hu1, hu2, _, _⟩ := h_approx m U U U U
    let qU : F2Hat →* Q := QuotientGroup.mk' U.toSubgroup
    have hQ_comm : ∀ a b : Q, a * b = b * a := by
      intro a b
      obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
      apply (qU_eq_iff U).mpr
      change (a' * b') * (b' * a')⁻¹ ∈ U
      have hcomm_mem : a' * b' * a'⁻¹ * b'⁻¹ ∈ U :=
        hcommU (Subgroup.commutator_mem_commutator (Subgroup.mem_top a') (Subgroup.mem_top b'))
      simpa [mul_inv_rev, mul_assoc] using hcomm_mem
    have hQ_pow : ∀ a : Q, a ^ m.1 = 1 := fun a => pow_card_eq_one
    -- Show qU (etaF2 (α x0)) = qU (etaF2 x0) and same for y0 using abMatrix m α = 1!
    have h_ab_factor : ∀ w : F2,
        let v := Multiplicative.toAdd (abF2 m.1 w)
        qU (etaF2 w) = (qU (etaF2 x0)) ^ v.1.val * (qU (etaF2 y0)) ^ v.2.val := by
      intro w
      have hpow_zmod : ∀ (a : Q) (r s : ZMod m.1),
          a ^ (r + s).val = a ^ r.val * a ^ s.val := by
        intro a r s
        have hmod : (r + s).val ≡ r.val + s.val [MOD m.1] := by
          rw [ZMod.val_add]; exact Nat.mod_modEq _ _
        rw [← pow_add]
        have hdvd : orderOf a ∣ m.1 := orderOf_dvd_iff_pow_eq_one.mpr (hQ_pow a)
        exact pow_eq_pow_iff_modEq.mpr (hmod.of_dvd hdvd)
      have hpow_neg : ∀ (a : Q) (r : ZMod m.1), a ^ (-r).val = (a ^ r.val)⁻¹ := by
        intro a r
        apply eq_inv_of_mul_eq_one_left
        rw [← hpow_zmod, neg_add_cancel, ZMod.val_zero, pow_zero]
      induction w using FreeGroup.induction_on with
      | C1 => simp [abF2, etaF2_one]
      | of i =>
        fin_cases i
        · simp [abF2, x0]
          have h1 : (1 : ZMod m.1).val ≡ 1 [MOD m.1] := by
            rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
          have hdvd : orderOf (qU (etaF2 x0)) ∣ m.1 := orderOf_dvd_iff_pow_eq_one.mpr (hQ_pow _)
          simpa using ((pow_eq_pow_iff_modEq (x := qU (etaF2 x0))).mpr (h1.of_dvd hdvd)).symm
        · simp [abF2, y0]
          have h1 : (1 : ZMod m.1).val ≡ 1 [MOD m.1] := by
            rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
          have hdvd : orderOf (qU (etaF2 y0)) ∣ m.1 := orderOf_dvd_iff_pow_eq_one.mpr (hQ_pow _)
          simpa using ((pow_eq_pow_iff_modEq (x := qU (etaF2 y0))).mpr (h1.of_dvd hdvd)).symm
      | inv_of i =>
        fin_cases i
        · dsimp only [Fin.zero_eta]
          simp only [map_inv, etaF2_inv, abF2, FreeGroup.lift_apply_of, ite_true, toAdd_inv,
            toAdd_ofAdd, Prod.neg_mk, neg_zero, ZMod.val_zero, pow_zero, mul_one]
          rw [hpow_neg]
          congr 1
          have h1 : (1 : ZMod m.1).val ≡ 1 [MOD m.1] := by
            rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
          have hdvd : orderOf (qU (etaF2 x0)) ∣ m.1 := orderOf_dvd_iff_pow_eq_one.mpr (hQ_pow _)
          simpa using ((pow_eq_pow_iff_modEq (x := qU (etaF2 x0))).mpr (h1.of_dvd hdvd)).symm
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          change qU (etaF2 y0⁻¹) =
            qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 y0⁻¹)).1.val *
            qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 y0⁻¹)).2.val
          simp only [y0, map_inv, etaF2_inv, abF2, FreeGroup.lift_apply_of, h10,
            ite_false, toAdd_inv, toAdd_ofAdd, Prod.neg_mk, neg_zero,
            ZMod.val_zero, pow_zero, one_mul]
          rw [hpow_neg]
          congr 1
          have h1 : (1 : ZMod m.1).val ≡ 1 [MOD m.1] := by
            rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
          have hdvd : orderOf (qU (etaF2 y0)) ∣ m.1 := orderOf_dvd_iff_pow_eq_one.mpr (hQ_pow _)
          simpa using ((pow_eq_pow_iff_modEq (x := qU (etaF2 y0))).mpr (h1.of_dvd hdvd)).symm
      | mul a b ha hb =>
        simp only [etaF2_mul, map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, hpow_zmod] at ha hb ⊢
        rw [ha, hb]
        have hc := hQ_comm (qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 a)).2.val)
          (qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 b)).1.val)
        calc qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 a)).1.val *
              qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 a)).2.val *
              (qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 b)).1.val *
              qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 b)).2.val)
            = qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 a)).1.val *
              (qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 a)).2.val *
              qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 b)).1.val) *
              qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 b)).2.val := by group
          _ = qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 a)).1.val *
              (qU (etaF2 x0) ^ (Multiplicative.toAdd (abF2 m.1 b)).1.val *
              qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 a)).2.val) *
              qU (etaF2 y0) ^ (Multiplicative.toAdd (abF2 m.1 b)).2.val := by rw [hc]
          _ = _ := by group
    have hx_ab : abF2 m.1 (α x0) = abF2 m.1 x0 := by
      apply Multiplicative.toAdd.injective
      ext
      · have := congrFun (congrFun hαS.1 0) 0; simpa [abMatrix, abF2, x0] using this
      · have := congrFun (congrFun hαS.1 1) 0; simpa [abMatrix, abF2, x0] using this
    have hy_ab : abF2 m.1 (α y0) = abF2 m.1 y0 := by
      apply Multiplicative.toAdd.injective
      ext
      · have := congrFun (congrFun hαS.1 0) 1; simpa [abMatrix, abF2, y0] using this
      · have := congrFun (congrFun hαS.1 1) 1; simpa [abMatrix, abF2, y0] using this
    have hqx : qU (f (etaF2 x0)) = qU (etaF2 x0) := by
      rw [hfx]
      have h1 : qU (etaF2 (α x0)) = qU u1 := (qU_eq_iff U).mpr hu1
      rw [← h1, h_ab_factor (α x0), hx_ab, ← h_ab_factor x0]
    have hqy : qU (f (etaF2 y0)) = qU (etaF2 y0) := by
      rw [hfy]
      have h1 : qU (etaF2 (α y0)) = qU u2 := (qU_eq_iff U).mpr hu2
      rw [← h1, h_ab_factor (α y0), hy_ab, ← h_ab_factor y0]
    let PU := (ProfiniteGrp.diagram F2Hat).obj U
    have : Finite PU := by change Finite (F2Hat ⧸ U.toSubgroup); infer_instance
    let pU : F2Hat →* PU := (ProfiniteGrp.proj U).hom.toMonoidHom
    have hp_cont : Continuous pU := (ProfiniteGrp.proj U).hom.continuous_toFun
    have hag : pU (f z) = pU z :=
      continuous_hom_agree_of_gens (pU.comp f.hom.toMonoidHom) pU
        (hp_cont.comp f.hom.continuous_toFun) hp_cont hqx hqy z
    exact (qU_eq_iff U).mp hag
  · -- ψ ∈ nielsenSubgroup
    intro U
    obtain ⟨α, _, hu1, hu2, _, _⟩ := h_approx 1 U U U U
    refine ⟨α, fun z => ?_⟩
    let PU := (ProfiniteGrp.diagram F2Hat).obj U
    have : Finite PU := by change Finite (F2Hat ⧸ U.toSubgroup); infer_instance
    let pU : F2Hat →* PU := (ProfiniteGrp.proj U).hom.toMonoidHom
    have hp_cont : Continuous pU := (ProfiniteGrp.proj U).hom.continuous_toFun
    have hqx : pU (f (etaF2 x0)) = pU ((extend α).1 (etaF2 x0)) := by
      have hext : (extend α).1 (etaF2 x0) = etaF2 (α x0) :=
        lift_eta_apply ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom.comp α.toMonoidHom) x0
      rw [hfx, hext]; symm
      exact (qU_eq_iff U).mpr hu1
    have hqy : pU (f (etaF2 y0)) = pU ((extend α).1 (etaF2 y0)) := by
      have hext : (extend α).1 (etaF2 y0) = etaF2 (α y0) :=
        lift_eta_apply ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom.comp α.toMonoidHom) y0
      rw [hfy, hext]; symm
      exact (qU_eq_iff U).mpr hu2
    have hag : pU (f z) = pU ((extend α).1 z) :=
      continuous_hom_agree_of_gens (pU.comp f.hom.toMonoidHom) (pU.comp (extend α).1.toMonoidHom)
        (hp_cont.comp f.hom.continuous_toFun) (hp_cont.comp (extend α).2.1) hqx hqy z
    exact (qU_eq_iff U).mp hag
  · -- ConjPair (pi0S5 (ψ x0), pi0S5 (ψ y0)) (orbPair 2)
    have : Finite PS5 := by change Finite S5; infer_instance
    let U : OpenNormalSubgroup F2Hat :=
      { toSubgroup := pi0S5.ker
        isOpen' := by
          show IsOpen (pi0Hom ⁻¹' ({1} : Set PS5))
          exact (isOpen_discrete ({1} : Set PS5)).preimage pi0Hom.hom.continuous_toFun
        isNormal' := pi0S5.normal_ker }
    obtain ⟨α, hαS, hu1, hu2, _, _⟩ := h_approx 1 U U U U
    have hpi_x : pi0S5 u1 = pairToHom (orbPair 0) (α x0) := by
      have h1 : pi0S5 (etaF2 (α x0) * u1⁻¹) = 1 := hu1
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      rw [← h1, pi0S5_eta]
    have hpi_y : pi0S5 u2 = pairToHom (orbPair 0) (α y0) := by
      have h1 : pi0S5 (etaF2 (α y0) * u2⁻¹) = 1 := hu2
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      rw [← h1, pi0S5_eta]
    change ConjPair (pi0S5 (f (etaF2 x0)), pi0S5 (f (etaF2 y0))) (orbPair 2)
    rw [hfx, hfy, hpi_x, hpi_y]
    exact hαS.2

/-! Section 6: Final contradiction -/

lemma orderOf_conj' {G : Type*} [Group G] (g x : G) : orderOf (g * x * g⁻¹) = orderOf x :=
  (MulAut.conj g).orderOf_eq x

theorem not_normal_IAut_inf_nielsen : ¬ (IAut ⊓ nielsenSubgroup).Normal := by
  intro hNorm
  obtain ⟨ψ, hψ_IAut, hψ_nielsen, hψ_orb⟩ := exists_psi_in_IAut_nielsen
  have hconj_mem : phi5 * ψ * phi5⁻¹ ∈ IAut ⊓ nielsenSubgroup :=
    hNorm.conj_mem ψ ⟨hψ_IAut, hψ_nielsen⟩ phi5
  have hconj_nielsen : phi5 * ψ * phi5⁻¹ ∈ nielsenSubgroup := hconj_mem.2
  have : Finite PS5 := by change Finite S5; infer_instance
  let pi1Hom : F2Hat ⟶ PS5 := phiBwdHom ≫ pi0Hom
  let pi1S5 : F2Hat →* S5 := toS5.comp pi1Hom.hom.toMonoidHom
  let U : OpenNormalSubgroup F2Hat :=
    { toSubgroup := pi1S5.ker
      isOpen' := by
        show IsOpen (pi1Hom ⁻¹' ({1} : Set PS5))
        exact (isOpen_discrete ({1} : Set PS5)).preimage pi1Hom.hom.continuous_toFun
      isNormal' := pi1S5.normal_ker }
  obtain ⟨α, hα⟩ := hconj_nielsen U
  have hpi1_eq : pi1S5 ((phi5 * ψ * phi5⁻¹).1 (etaF2 commXY)) =
      pi1S5 ((extend α).1 (etaF2 commXY)) := by
    have hmemU : pi1S5 ((phi5 * ψ * phi5⁻¹).1 (etaF2 commXY) *
        ((extend α).1 (etaF2 commXY))⁻¹) = 1 := hα (etaF2 commXY)
    rwa [map_mul, map_inv, mul_inv_eq_one] at hmemU
  have hx1 : pi1S5 (etaF2 x0) = (orbPair 0).1 := by
    change pi0S5 (phiBwdHom (etaF2 x0)) = (orbPair 0).1
    rw [phiBwd_x0]
    exact pi0S5_xTwo
  have hy1 : pi1S5 (etaF2 y0) = (orbPair 0).2 := by
    change pi0S5 (phiBwdHom (etaF2 y0)) = (orbPair 0).2
    rw [phiBwd_y0, pi0S5_eta]
    simp [pairToHom, y0]
  -- Compute order of RHS: 5!
  have hrhs_ord : orderOf (pi1S5 ((extend α).1 (etaF2 commXY))) = 5 := by
    have hext : (extend α).1 (etaF2 commXY) = etaF2 (α commXY) :=
      lift_eta_apply ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom.comp α.toMonoidHom) commXY
    rw [hext]
    obtain ⟨g, h1 | h2⟩ := aut_commutator_conj α
    · rw [h1, etaF2_mul, etaF2_mul, etaF2_inv, map_mul, map_mul, map_inv, orderOf_conj']
      simp only [commXY, etaF2_mul, etaF2_inv, map_mul, map_inv, hx1, hy1]
      exact orbPair_0_orders.2
    · rw [h2, etaF2_mul, etaF2_mul, etaF2_inv, etaF2_inv, map_mul, map_mul, map_inv, map_inv,
        orderOf_conj', orderOf_inv]
      simp only [commXY, etaF2_mul, etaF2_inv, map_mul, map_inv, hx1, hy1]
      exact orbPair_0_orders.2
  -- Compute order of LHS: 3!
  have hlhs_ord : orderOf (pi1S5 ((phi5 * ψ * phi5⁻¹).1 (etaF2 commXY))) = 3 := by
    have hsimp : pi1S5 ((phi5 * ψ * phi5⁻¹).1 (etaF2 commXY)) =
        pi0S5 (ψ.1 (phiBwdHom (etaF2 commXY))) := by
      change pi0S5 (phiBwdHom (phi5.1 (ψ.1 (phi5.1.symm (etaF2 commXY))))) = _
      have hcancel : phiBwdHom (phi5.1 (ψ.1 (phi5.1.symm (etaF2 commXY)))) =
          ψ.1 (phi5.1.symm (etaF2 commXY)) := phi5.1.symm_apply_apply _
      rw [hcancel]; rfl
    rw [hsimp]
    let ψHom : F2Hat ⟶ F2Hat := ProfiniteGrp.ofHom ⟨ψ.1.toMonoidHom, ψ.2.1⟩
    let theta : F2Hat ⟶ PS5 := ψHom ≫ pi0Hom
    let thetaS5 : F2Hat →* S5 := toS5.comp theta.hom.toMonoidHom
    let thetaF2 : F2 →* S5 := thetaS5.comp
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom
    have htheta_eq : theta = ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom thetaF2) := by
      apply ProfiniteGrp.ProfiniteCompletion.lift_unique
      simp [ProfiniteGrp.ProfiniteCompletion.lift_eta]
      rfl
    obtain ⟨g, hga, hgb⟩ := hψ_orb
    have htx : thetaF2 x0 = g⁻¹ * (orbPair 2).1 * g := by
      change pi0S5 (ψ.1 (etaF2 x0)) = g⁻¹ * (orbPair 2).1 * g
      rw [← hga]; group
    have hty : thetaF2 y0 = g⁻¹ * (orbPair 2).2 * g := by
      change pi0S5 (ψ.1 (etaF2 y0)) = g⁻¹ * (orbPair 2).2 * g
      rw [← hgb]; group
    have hx_two : thetaS5 xTwo = g⁻¹ * (orbPair 2).1 ^ 2 * g := by
      have hlift2 : thetaS5 xTwo = (thetaF2 x0) ^ expMod5 (orderOf (thetaF2 x0)) rTwo := by
        change toS5 (theta xTwo) = _
        rw [htheta_eq, xTwo]
        exact lift_xPow5_finite thetaF2 rTwo rTwo_compat
      rw [hlift2, htx]
      have hord : orderOf (g⁻¹ * (orbPair 2).1 * g) = 5 := by
        rw [show g⁻¹ * (orbPair 2).1 * g = g⁻¹ * (orbPair 2).1 * (g⁻¹)⁻¹ by simp, orderOf_conj']
        exact orbPair_2_orders.1
      rw [hord]
      have hmod : expMod5 5 rTwo ≡ 2 [MOD 5] := by
        have := expMod5_mod_pow (n := 5) (by decide) rTwo
        have hfac : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
        simpa [hfac, rTwo] using this
      have hpow : (g⁻¹ * (orbPair 2).1 * g) ^ expMod5 5 rTwo = (g⁻¹ * (orbPair 2).1 * g) ^ 2 :=
        (pow_eq_pow_iff_modEq (x := g⁻¹ * (orbPair 2).1 * g)).mpr (by rw [hord]; exact hmod)
      rw [hpow, pow_two, pow_two]; group
    have hy_one : thetaS5 (etaF2 y0) = g⁻¹ * (orbPair 2).2 * g := hty
    change orderOf (thetaS5 (phiBwdHom (etaF2 commXY))) = 3
    simp only [commXY, etaF2_mul, etaF2_inv, map_mul, map_inv, phiBwd_x0, phiBwd_y0,
      hx_two, hy_one]
    have hconj_eq : g⁻¹ * (orbPair 2).1 ^ 2 * g * (g⁻¹ * (orbPair 2).2 * g) *
        (g⁻¹ * (orbPair 2).1 ^ 2 * g)⁻¹ * (g⁻¹ * (orbPair 2).2 * g)⁻¹ =
        g⁻¹ * ((orbPair 2).1 ^ 2 * (orbPair 2).2 * ((orbPair 2).1 ^ 2)⁻¹ * (orbPair 2).2⁻¹) *
        (g⁻¹)⁻¹ := by group
    rw [hconj_eq, orderOf_conj']
    exact orbPair_2_orders.2
  rw [hpi1_eq, hrhs_ord] at hlhs_ord
  omega

end OMA.P_mo_265137

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265137.main) :=
  OMA.P_mo_265137.not_normal_IAut_inf_nielsen

