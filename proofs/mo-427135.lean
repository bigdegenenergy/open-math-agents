import OMAStatements.S_mo_427135
import Mathlib.Logic.Denumerable
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_427135

namespace OMA.P_mo_427135

-- ============================================================
-- Part 1A: Criterion s t -> Preserved s t
-- ============================================================

lemma eval_relabel {α β γ : Type} (op : γ → γ → γ) (a : β → γ) (f : α → β) :
    ∀ t : BTerm α, BTerm.eval op a (t.relabel f) = BTerm.eval op (a ∘ f) t
  | .var _ => rfl
  | .mul l r => by simp [BTerm.relabel, BTerm.eval, eval_relabel op a f l, eval_relabel op a f r]

lemma eval_congr_leaves {α β : Type} (op : β → β → β) {a b : α → β} :
    ∀ t : BTerm α, (∀ x ∈ t.leaves, a x = b x) → BTerm.eval op a t = BTerm.eval op b t
  | .var x, h => h x (by simp [BTerm.leaves])
  | .mul l r, h => by
      simp only [BTerm.eval]
      rw [eval_congr_leaves op l (fun x hx => h x (by simp [BTerm.leaves, hx])),
          eval_congr_leaves op r (fun x hx => h x (by simp [BTerm.leaves, hx]))]

lemma bind_const_ultrafilter {α β : Type} (p : Ultrafilter α) (q : Ultrafilter β) :
    p.bind (fun _ => q) = q := by
  ext s
  change {a | s ∈ q} ∈ p ↔ s ∈ q
  by_cases hs : s ∈ q
  · simp only [hs, Set.setOf_true, iff_true]
    exact Filter.univ_mem
  · simp [hs, Ultrafilter.empty_notMem]

lemma bind_map_ultrafilter {α β γ : Type} (p : Ultrafilter α) (f : α → Ultrafilter β) (g : β → γ) :
    (p.bind f).map g = p.bind (fun x => (f x).map g) := by
  ext s
  rfl

def bindList {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β) :
    List α → ((α → β) → Ultrafilter γ) → (α → β) → Ultrafilter γ
  | [], k, env => k env
  | x :: xs, k, env =>
      (p x).bind (fun val => bindList p xs k (Function.update env x val))

lemma bindList_congr {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (L : List α) {k₁ k₂ : (α → β) → Ultrafilter γ} (hk : ∀ env, k₁ env = k₂ env)
    (env : α → β) :
    bindList p L k₁ env = bindList p L k₂ env := by
  induction L generalizing env with
  | nil => exact hk env
  | cons x xs ih =>
      simp only [bindList]
      congr 1
      funext val
      exact ih _

lemma bindList_append {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (L₁ L₂ : List α) (k : (α → β) → Ultrafilter γ) (env : α → β) :
    bindList p (L₁ ++ L₂) k env = bindList p L₁ (fun env' => bindList p L₂ k env') env := by
  induction L₁ generalizing env with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, bindList]
      congr 1
      funext val
      exact ih _

lemma bindList_bind {α β γ δ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (L : List α) (k : (α → β) → Ultrafilter γ) (g : γ → Ultrafilter δ) (env : α → β) :
    (bindList p L k env).bind g = bindList p L (fun env' => (k env').bind g) env := by
  induction L generalizing env with
  | nil => rfl
  | cons x xs ih =>
      simp only [bindList]
      change ((p x) >>= fun val => bindList p xs k (Function.update env x val)) >>= g = _
      rw [bind_assoc]
      congr 1
      funext val
      exact ih _

lemma bindList_map {α β γ δ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (L : List α) (k : (α → β) → Ultrafilter γ) (g : γ → δ) (env : α → β) :
    (bindList p L k env).map g = bindList p L (fun env' => (k env').map g) env := by
  induction L generalizing env with
  | nil => rfl
  | cons x xs ih =>
      simp only [bindList, bind_map_ultrafilter]
      congr 1
      funext val
      exact ih _

lemma bindList_update_eq_of_indep {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (L : List α) (k : (α → β) → Ultrafilter γ) (x : α)
    (hk : ∀ env val, k (Function.update env x val) = k env) (env : α → β) (val : β) :
    bindList p L k (Function.update env x val) = bindList p L k env := by
  induction L generalizing env with
  | nil => exact hk env val
  | cons z zs ih =>
      simp only [bindList]
      congr 1
      funext v
      by_cases hzx : z = x
      · subst hzx
        rw [Function.update_idem]
      · rw [Function.update_comm (Ne.symm hzx)]
        exact ih _

lemma bindList_cons_of_indep {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (x : α) (xs : List α) (k : (α → β) → Ultrafilter γ)
    (hk : ∀ env val, k (Function.update env x val) = k env) (env : α → β) :
    bindList p (x :: xs) k env = bindList p xs k env := by
  simp only [bindList]
  have : (fun val => bindList p xs k (Function.update env x val)) = (fun _ => bindList p xs k env) := by
    funext val
    exact bindList_update_eq_of_indep p xs k x hk env val
  rw [this, bind_const_ultrafilter]

lemma bindList_congr_env_of_disjoint {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (L : List α) {k₁ k₂ : (α → β) → Ultrafilter γ} (env : α → β)
    (hk : ∀ env', (∀ y, y ∉ L → env' y = env y) → k₁ env' = k₂ env') :
    bindList p L k₁ env = bindList p L k₂ env := by
  induction L generalizing env with
  | nil => exact hk env (fun _ _ => rfl)
  | cons x xs ih =>
      simp only [bindList]
      congr 1
      funext val
      apply ih
      intro env' henv'
      apply hk
      intro y hy
      simp only [List.mem_cons, not_or] at hy
      rw [henv' y hy.2, Function.update_of_ne hy.1]

lemma eval_beta_eq_bindList {α β : Type} [DecidableEq α] (op : β → β → β)
    (p : α → Ultrafilter β) :
    ∀ (w : BTerm α), w.leaves.Nodup → ∀ env : α → β,
      BTerm.eval (beta op) p w =
        bindList p w.leaves.reverse (fun env' => pure (BTerm.eval op env' w)) env
  | .var x, _, env => by
      simp only [BTerm.eval, BTerm.leaves, List.reverse_cons, List.reverse_nil, List.nil_append,
        bindList, Function.update_self]
      change p x = (p x).bind pure
      exact (bind_pure (p x)).symm
  | .mul l r, hnd, env => by
      simp only [BTerm.leaves, List.nodup_append] at hnd
      rcases hnd with ⟨hndl, hndr, hdisj⟩
      simp only [BTerm.eval, beta, BTerm.leaves, List.reverse_append]
      rw [eval_beta_eq_bindList op p r hndr env, bindList_bind]
      rw [bindList_append]
      apply bindList_congr
      intro env'
      change (pure (BTerm.eval op env' r) : Ultrafilter β) >>= _ = _
      rw [pure_bind]
      rw [eval_beta_eq_bindList op p l hndl env', bindList_map]
      apply bindList_congr_env_of_disjoint
      intro env'' henv''
      rw [Ultrafilter.map_pure]
      congr 1
      congr 1
      apply eval_congr_leaves op r
      intro y hy
      have hyl : y ∉ l.leaves := fun h => hdisj y h y hy rfl
      have hylr : y ∉ l.leaves.reverse := by simpa using hyl
      exact (henv'' y hylr).symm

lemma bindList_sublist_eq {α β γ : Type} [DecidableEq α] (p : α → Ultrafilter β)
    (k : (α → β) → Ultrafilter γ) {L₁ L₂ : List α} (hsub : L₁.Sublist L₂) (hnd : L₂.Nodup)
    (hindep : ∀ x ∈ L₂, x ∉ L₁ → ∀ env val, k (Function.update env x val) = k env)
    (env : α → β) :
    bindList p L₂ k env = bindList p L₁ k env := by
  induction hsub generalizing env with
  | slnil => rfl
  | cons a h ih =>
      rename_i l₁ l₂
      rw [List.nodup_cons] at hnd
      have ha_not_l1 : a ∉ l₁ := fun ha => hnd.1 (h.subset ha)
      have ha_indep : ∀ env val, k (Function.update env a val) = k env :=
        hindep a (by simp) ha_not_l1
      rw [bindList_cons_of_indep p a l₂ k ha_indep env]
      exact ih hnd.2 (fun x hx hxn => hindep x (by simp [hx]) hxn) env
  | cons_cons a h ih =>
      rw [List.nodup_cons] at hnd
      simp only [bindList]
      congr 1
      funext val
      exact ih hnd.2 (fun x hx hxn => hindep x (by simp [hx]) (by
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hnd.1 hx
        · exact hxn hmem)) _

def mergeSorted : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], l₂ => l₂
  | l₁, [] => l₁
  | a :: as, b :: bs =>
      if a = b then a :: mergeSorted as bs
      else if a.1 < b.1 then a :: mergeSorted as (b :: bs)
      else b :: mergeSorted (a :: as) bs

lemma mem_mergeSorted {l₁ l₂ : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ mergeSorted l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [mergeSorted]
  | cons a as ih₁ =>
      induction l₂ with
      | nil => simp [mergeSorted]
      | cons b bs ih₂ =>
          simp only [mergeSorted]
          split_ifs with hab hlt
          · subst hab
            simp only [List.mem_cons, ih₁]
            tauto
          · simp only [List.mem_cons, ih₁]
            tauto
          · simp only [List.mem_cons, ih₂]
            tauto

lemma sublist_mergeSorted_left (l₁ l₂ : List (ℕ × ℕ)) : l₁.Sublist (mergeSorted l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp [mergeSorted]
  | cons a as ih₁ =>
      induction l₂ with
      | nil => simp [mergeSorted]
      | cons b bs ih₂ =>
          simp only [mergeSorted]
          split_ifs with hab hlt
          · exact List.Sublist.cons₂ a (ih₁ bs)
          · exact List.Sublist.cons₂ a (ih₁ (b :: bs))
          · exact List.Sublist.cons b ih₂

lemma sublist_mergeSorted_right (l₁ l₂ : List (ℕ × ℕ)) : l₂.Sublist (mergeSorted l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp [mergeSorted]
  | cons a as ih₁ =>
      induction l₂ with
      | nil => simp [mergeSorted]
      | cons b bs ih₂ =>
          simp only [mergeSorted]
          split_ifs with hab hlt
          · subst hab
            exact List.Sublist.cons₂ a (ih₁ bs)
          · exact List.Sublist.cons a (ih₁ (b :: bs))
          · exact List.Sublist.cons₂ b ih₂

lemma nodup_mergeSorted {l₁ l₂ : List (ℕ × ℕ)}
    (h₁ : l₁.Pairwise (fun a b => a.1 < b.1))
    (h₂ : l₂.Pairwise (fun a b => a.1 < b.1)) :
    (mergeSorted l₁ l₂).Nodup := by
  induction l₁ generalizing l₂ with
  | nil =>
      simp only [mergeSorted]
      exact h₂.imp (fun h => by intro heq; rw [heq] at h; exact lt_irrefl _ h)
  | cons a as ih₁ =>
      induction l₂ with
      | nil =>
          simp only [mergeSorted]
          exact h₁.imp (fun h => by intro heq; rw [heq] at h; exact lt_irrefl _ h)
      | cons b bs ih₂ =>
          rw [List.pairwise_cons] at h₁ h₂
          simp only [mergeSorted]
          split_ifs with hab hlt
          · subst hab
            rw [List.nodup_cons]
            refine ⟨?_, ih₁ h₁.2 h₂.2⟩
            rw [mem_mergeSorted]
            rintro (ha | ha)
            · exact lt_irrefl _ (h₁.1 a ha)
            · exact lt_irrefl _ (h₂.1 a ha)
          · rw [List.nodup_cons]
            refine ⟨?_, ih₁ h₁.2 (List.pairwise_cons.2 h₂)⟩
            rw [mem_mergeSorted]
            rintro (ha | ha)
            · exact lt_irrefl _ (h₁.1 a ha)
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact lt_irrefl _ hlt
              · exact lt_irrefl _ (lt_trans hlt (h₂.1 a ha))
          · rw [List.nodup_cons]
            refine ⟨?_, ih₂ h₂.2⟩
            rw [mem_mergeSorted]
            rintro (hb | hb)
            · simp only [List.mem_cons] at hb
              rcases hb with rfl | hb
              · exact hab rfl
              · have hle : b.1 ≤ a.1 := not_lt.mp hlt
                exact lt_irrefl _ (lt_of_le_of_lt hle (h₁.1 b hb))
            · exact lt_irrefl _ (h₂.1 b hb)

lemma criterion_imp_preserved {s t : BTerm ℕ} (hc : Criterion s t) : Preserved s t := by
  rcases hc with ⟨u, v, hu_rel, hv_rel, hu_pw, hv_pw, himp⟩
  intro op hop a
  have huv : Holds op u v := himp op hop
  rw [← hu_rel, ← hv_rel, eval_relabel, eval_relabel]
  have hu_rev : u.leaves.reverse.Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_reverse]
    exact hu_pw
  have hv_rev : v.leaves.reverse.Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_reverse]
    exact hv_pw
  have hu_nd : u.leaves.Nodup :=
    hu_pw.imp (fun h heq => by rw [heq] at h; exact lt_irrefl _ h)
  have hv_nd : v.leaves.Nodup :=
    hv_pw.imp (fun h heq => by rw [heq] at h; exact lt_irrefl _ h)
  let L := mergeSorted u.leaves.reverse v.leaves.reverse
  have hL_nd : L.Nodup := nodup_mergeSorted hu_rev hv_rev
  have hu_sub : u.leaves.reverse.Sublist L := sublist_mergeSorted_left _ _
  have hv_sub : v.leaves.reverse.Sublist L := sublist_mergeSorted_right _ _
  have hu_eq : BTerm.eval (beta op) (a ∘ Prod.snd) u =
      bindList (a ∘ Prod.snd) L (fun env => pure (BTerm.eval op env u)) (fun _ => 0) := by
    rw [eval_beta_eq_bindList op (a ∘ Prod.snd) u hu_nd (fun _ => 0)]
    symm
    apply bindList_sublist_eq (a ∘ Prod.snd) _ hu_sub hL_nd
    intro x _ hx env val
    congr 1
    apply eval_congr_leaves op u
    intro y hy
    have hyx : y ≠ x := fun h => hx (List.mem_reverse.2 (h ▸ hy))
    exact Function.update_of_ne hyx val env
  have hv_eq : BTerm.eval (beta op) (a ∘ Prod.snd) v =
      bindList (a ∘ Prod.snd) L (fun env => pure (BTerm.eval op env v)) (fun _ => 0) := by
    rw [eval_beta_eq_bindList op (a ∘ Prod.snd) v hv_nd (fun _ => 0)]
    symm
    apply bindList_sublist_eq (a ∘ Prod.snd) _ hv_sub hL_nd
    intro x _ hx env val
    congr 1
    apply eval_congr_leaves op v
    intro y hy
    have hyx : y ≠ x := fun h => hx (List.mem_reverse.2 (h ▸ hy))
    exact Function.update_of_ne hyx val env
  rw [hu_eq, hv_eq]
  apply bindList_congr
  intro env
  rw [huv env]

-- ============================================================
-- Part 1B: Preserved s t -> Criterion s t
-- ============================================================

def subst {α β : Type} (σ : α → BTerm β) : BTerm α → BTerm β
  | .var x => σ x
  | .mul l r => .mul (subst σ l) (subst σ r)

lemma eval_subst {α β γ : Type} (op : γ → γ → γ) (a : β → γ) (σ : α → BTerm β) :
    ∀ w : BTerm α, BTerm.eval op a (subst σ w) = BTerm.eval op (fun x => BTerm.eval op a (σ x)) w
  | .var _ => rfl
  | .mul l r => by simp [subst, BTerm.eval, eval_subst op a σ l, eval_subst op a σ r]

inductive Eqv (s t : BTerm ℕ) : BTerm (ℕ × ℕ) → BTerm (ℕ × ℕ) → Prop
  | refl (x) : Eqv s t x x
  | symm {x y} : Eqv s t x y → Eqv s t y x
  | trans {x y z} : Eqv s t x y → Eqv s t y z → Eqv s t x z
  | mul {x₁ x₂ y₁ y₂} : Eqv s t x₁ x₂ → Eqv s t y₁ y₂ → Eqv s t (.mul x₁ y₁) (.mul x₂ y₂)
  | rule (σ : ℕ → BTerm (ℕ × ℕ)) : Eqv s t (subst σ s) (subst σ t)

def eqvSetoid (s t : BTerm ℕ) : Setoid (BTerm (ℕ × ℕ)) where
  r := Eqv s t
  iseqv := ⟨Eqv.refl, Eqv.symm, Eqv.trans⟩

abbrev FreeMagma (s t : BTerm ℕ) : Type := Quotient (eqvSetoid s t)

def opF (s t : BTerm ℕ) : FreeMagma s t → FreeMagma s t → FreeMagma s t :=
  Quotient.lift₂ (fun x y => Quotient.mk (eqvSetoid s t) (.mul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (Eqv.mul hx hy))

lemma eqv_sound {s t : BTerm ℕ} {β : Type} (op : β → β → β) (h : Holds op s t)
    (a : ℕ × ℕ → β) {u v : BTerm (ℕ × ℕ)} (he : Eqv s t u v) :
    BTerm.eval op a u = BTerm.eval op a v := by
  induction he with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ => simp [BTerm.eval, ih₁, ih₂]
  | rule σ =>
      rw [eval_subst, eval_subst]
      exact h _

lemma eval_opF_mk (s t : BTerm ℕ) (σ : ℕ → BTerm (ℕ × ℕ)) :
    ∀ w : BTerm ℕ,
      BTerm.eval (opF s t) (fun x => Quotient.mk (eqvSetoid s t) (σ x)) w =
        Quotient.mk (eqvSetoid s t) (subst σ w)
  | .var _ => rfl
  | .mul l r => by
      simp only [BTerm.eval, subst]
      rw [eval_opF_mk s t σ l, eval_opF_mk s t σ r]
      rfl

lemma holds_opF (s t : BTerm ℕ) : Holds (opF s t) s t := by
  intro a
  choose σ hσ using fun x => Quotient.exists_rep (a x)
  have ha : a = fun x => Quotient.mk (eqvSetoid s t) (σ x) := by
    funext x
    exact (hσ x).symm
  rw [ha, eval_opF_mk, eval_opF_mk]
  exact Quotient.sound (Eqv.rule σ)

def numberLeaves : BTerm ℕ → ℕ → BTerm (ℕ × ℕ) × ℕ
  | .var x, n => (.var (n, x), n + 1)
  | .mul l r, n =>
      let (r', n₁) := numberLeaves r n
      let (l', n₂) := numberLeaves l n₁
      (.mul l' r', n₂)

lemma numberLeaves_spec (w : BTerm ℕ) (n : ℕ) :
    let res := numberLeaves w n
    res.1.relabel Prod.snd = w ∧
    res.1.leaves.Pairwise (fun a b => a.1 > b.1) ∧
    (∀ p ∈ res.1.leaves, n ≤ p.1 ∧ p.1 < res.2) ∧
    n ≤ res.2 := by
  induction w generalizing n with
  | var x =>
      simp [numberLeaves, BTerm.relabel, BTerm.leaves]
  | mul l r ihl ihr =>
      dsimp only [numberLeaves]
      have hr := ihr n
      have hl := ihl (numberLeaves r n).2
      dsimp only at hr hl
      refine ⟨?_, ?_, ?_, le_trans hr.2.2.2 hl.2.2.2⟩
      · simp [BTerm.relabel, hl.1, hr.1]
      · simp only [BTerm.leaves, List.pairwise_append]
        refine ⟨hl.2.1, hr.2.1, ?_⟩
        intro a ha b hb
        have h1 := (hl.2.2.1 a ha).1
        have h2 := (hr.2.2.1 b hb).2
        omega
      · intro p hp
        simp only [BTerm.leaves, List.mem_append] at hp
        rcases hp with hp | hp
        · have h := hl.2.2.1 p hp
          exact ⟨le_trans hr.2.2.2 h.1, h.2⟩
        · have h := hr.2.2.1 p hp
          exact ⟨h.1, lt_of_lt_of_le h.2 hl.2.2.2⟩

lemma beta_map_equiv {α β : Type} (e : α ≃ β) (op : α → α → α) (p q : Ultrafilter α) :
    (beta op p q).map e =
      beta (fun x y => e (op (e.symm x) (e.symm y))) (p.map e) (q.map e) := by
  ext s
  change {b | {a | e (op a b) ∈ s} ∈ p} ∈ q ↔
    {b | {a | e (op (e.symm (e a)) (e.symm (e b))) ∈ s} ∈ p} ∈ q
  simp

lemma eval_beta_map_equiv {α β : Type} (e : α ≃ β) (op : α → α → α) (a : ℕ → Ultrafilter α) :
    ∀ w : BTerm ℕ,
      (BTerm.eval (beta op) a w).map e =
        BTerm.eval (beta (fun x y => e (op (e.symm x) (e.symm y)))) (fun x => (a x).map e) w
  | .var _ => rfl
  | .mul l r => by
      simp only [BTerm.eval]
      rw [beta_map_equiv, eval_beta_map_equiv e op a l, eval_beta_map_equiv e op a r]

lemma eval_map_equiv {α β : Type} (e : α ≃ β) (op : α → α → α) (a : ℕ → α) :
    ∀ w : BTerm ℕ,
      e (BTerm.eval op a w) =
        BTerm.eval (fun x y => e (op (e.symm x) (e.symm y))) (fun x => e (a x)) w
  | .var _ => rfl
  | .mul l r => by
      simp only [BTerm.eval]
      rw [← eval_map_equiv e op a l, ← eval_map_equiv e op a r]
      simp

def goodSetAbove (s t : BTerm ℕ) (w : BTerm ℕ) (M : ℕ) : Set (FreeMagma s t) :=
  { q | ∃ u : BTerm (ℕ × ℕ),
      u.relabel Prod.snd = w ∧
      u.leaves.Pairwise (fun a b => a.1 > b.1) ∧
      (∀ p ∈ u.leaves, M < p.1) ∧
      Quotient.mk (eqvSetoid s t) u = q }

lemma le_list_sum_fst {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) :
    p.1 ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => cases hp
  | cons a as ih =>
      simp only [List.mem_cons] at hp
      simp only [List.map_cons, List.sum_cons]
      rcases hp with rfl | hp
      · omega
      · have := ih hp
        omega

lemma goodSetAbove_mem_eval_beta (s t : BTerm ℕ) :
    ∀ (w : BTerm ℕ) (M : ℕ),
      goodSetAbove s t w M ∈
        BTerm.eval (beta (opF s t))
          (fun x => (Filter.hyperfilter ℕ).map
            (fun n => Quotient.mk (eqvSetoid s t) (.var (n, x)))) w
  | .var x, M => by
      simp only [BTerm.eval, Ultrafilter.mem_map]
      have hsub : Set.Ioi M ⊆
          (fun n => Quotient.mk (eqvSetoid s t) (.var (n, x))) ⁻¹' goodSetAbove s t (.var x) M := by
        intro n hn
        exact ⟨.var (n, x), rfl, by simp [BTerm.leaves], by simpa [BTerm.leaves] using hn, rfl⟩
      have hIoi : Set.Ioi M ∈ Filter.hyperfilter ℕ :=
        Nat.hyperfilter_le_atTop (Filter.Ioi_mem_atTop M)
      exact Filter.mem_of_superset hIoi hsub
  | .mul l r, M => by
      simp only [BTerm.eval, beta]
      change { q_r | { q_l | opF s t q_l q_r ∈ goodSetAbove s t (.mul l r) M } ∈
        BTerm.eval (beta (opF s t)) _ l } ∈ BTerm.eval (beta (opF s t)) _ r
      apply Filter.mem_of_superset (goodSetAbove_mem_eval_beta s t r M)
      intro q_r hqr
      rcases hqr with ⟨u_r, hu_r_rel, hu_r_pw, hu_r_gt, hu_r_eq⟩
      let M' := M + (u_r.leaves.map Prod.fst).sum
      apply Filter.mem_of_superset (goodSetAbove_mem_eval_beta s t l M')
      intro q_l hql
      rcases hql with ⟨u_l, hu_l_rel, hu_l_pw, hu_l_gt, hu_l_eq⟩
      refine ⟨.mul u_l u_r, ?_, ?_, ?_, ?_⟩
      · simp [BTerm.relabel, hu_l_rel, hu_r_rel]
      · simp only [BTerm.leaves, List.pairwise_append]
        refine ⟨hu_l_pw, hu_r_pw, ?_⟩
        intro a ha b hb
        have h1 : M' < a.1 := hu_l_gt a ha
        have h2 : b.1 ≤ (u_r.leaves.map Prod.fst).sum := le_list_sum_fst hb
        omega
      · intro p hp
        simp only [BTerm.leaves, List.mem_append] at hp
        rcases hp with hp | hp
        · have h1 := hu_l_gt p hp
          omega
        · exact hu_r_gt p hp
      · rw [← hu_l_eq, ← hu_r_eq]
        rfl

lemma preserved_imp_criterion {s t : BTerm ℕ} (hp : Preserved s t) : Criterion s t := by
  by_cases hex : ∃ op₀ : ℕ → ℕ → ℕ, Holds op₀ s t
  · rcases hex with ⟨op₀, hop₀⟩
    have hcount : Countable (FreeMagma s t) := by
      haveI : Countable (BTerm (ℕ × ℕ)) := inferInstance
      exact Quotient.countable
    have hinf : Infinite (FreeMagma s t) := by
      let g : FreeMagma s t → ℕ :=
        Quotient.lift (BTerm.eval op₀ Prod.fst) (fun _ _ he => eqv_sound op₀ hop₀ Prod.fst he)
      have hgsurj : Function.Surjective g := fun n =>
        ⟨Quotient.mk (eqvSetoid s t) (.var (n, 0)), rfl⟩
      exact Infinite.of_surjective g hgsurj
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := FreeMagma s t) (β := ℕ)
    let opN : ℕ → ℕ → ℕ := fun x y => e (opF s t (e.symm x) (e.symm y))
    have hopN : Holds opN s t := by
      intro a
      have h1 := holds_opF s t (fun x => e.symm (a x))
      have h2 := congrArg e h1
      rw [eval_map_equiv e (opF s t), eval_map_equiv e (opF s t)] at h2
      simpa only [Equiv.apply_symm_apply] using h2
    have hbetaN : Holds (beta opN) s t := hp opN hopN
    let a : ℕ → Ultrafilter (FreeMagma s t) :=
      fun x => (Filter.hyperfilter ℕ).map
        (fun n => Quotient.mk (eqvSetoid s t) (.var (n, x)))
    have heq_map : (BTerm.eval (beta (opF s t)) a s).map e =
        (BTerm.eval (beta (opF s t)) a t).map e := by
      rw [eval_beta_map_equiv e (opF s t) a s, eval_beta_map_equiv e (opF s t) a t]
      exact hbetaN (fun x => (a x).map e)
    have heq : BTerm.eval (beta (opF s t)) a s = BTerm.eval (beta (opF s t)) a t := by
      have h := congrArg (Ultrafilter.map e.symm) heq_map
      simpa [Ultrafilter.map_map] using h
    have hs_mem : goodSetAbove s t s 0 ∈ BTerm.eval (beta (opF s t)) a s :=
      goodSetAbove_mem_eval_beta s t s 0
    have ht_mem : goodSetAbove s t t 0 ∈ BTerm.eval (beta (opF s t)) a s := by
      rw [heq]
      exact goodSetAbove_mem_eval_beta s t t 0
    have hinter : (goodSetAbove s t s 0 ∩ goodSetAbove s t t 0).Nonempty :=
      (BTerm.eval (beta (opF s t)) a s).nonempty_of_mem (Filter.inter_mem hs_mem ht_mem)
    rcases hinter with ⟨q, ⟨u, hu_rel, hu_pw, _, hu_eq⟩, ⟨v, hv_rel, hv_pw, _, hv_eq⟩⟩
    have huv_eqv : Eqv s t u v := Quotient.exact (hu_eq.trans hv_eq.symm)
    refine ⟨u, v, hu_rel, hv_rel, hu_pw, hv_pw, ?_⟩
    intro op hop b
    exact eqv_sound op hop b huv_eqv
  · have hs := numberLeaves_spec s 0
    have ht := numberLeaves_spec t 0
    refine ⟨(numberLeaves s 0).1, (numberLeaves t 0).1, hs.1, ht.1, hs.2.1, ht.2.1, ?_⟩
    intro op hop
    exact False.elim (hex ⟨op, hop⟩)

-- ============================================================
-- Part 2 & 3: Non-modularity of Con (Ultrafilter N) and Con (Ultrafilter Z)
-- ============================================================

lemma pow3_ge_linear (k : ℕ) : k + 1 ≤ 2 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      omega

lemma pow3_diff_bound {m n : ℕ} {d : ℤ} (hmn : m ≠ n) (h : (3 : ℤ) ^ m - (3 : ℤ) ^ n = d) :
    m ≤ d.natAbs := by
  have h1 : ∀ a b : ℕ, b < a → a ≤ 3 ^ a - 3 ^ b := by
    intro a b hba
    have hle : 3 ^ b ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3a : 3 ^ a = 3 * 3 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      omega
    have hlin := pow3_ge_linear (a - 1)
    omega
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hb := h1 n m hlt
    have hle : (3 : ℤ) ^ m ≤ (3 : ℤ) ^ n := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlt.le
    have hdiff : (n : ℤ) ≤ (3 : ℤ) ^ n - (3 : ℤ) ^ m := by
      have : (n : ℤ) ≤ ((3 ^ n - 3 ^ m : ℕ) : ℤ) := by exact_mod_cast hb
      rwa [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hlt.le), Nat.cast_pow, Nat.cast_pow] at this
    have hd : d = -((3 : ℤ) ^ n - (3 : ℤ) ^ m) := by linarith
    have habs : (d.natAbs : ℤ) = (3 : ℤ) ^ n - (3 : ℤ) ^ m := by
      rw [hd, Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith)]
    omega
  · have ha := h1 m n hgt
    have hle : (3 : ℤ) ^ n ≤ (3 : ℤ) ^ m := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hgt.le
    have hdiff : (m : ℤ) ≤ (3 : ℤ) ^ m - (3 : ℤ) ^ n := by
      have : (m : ℤ) ≤ ((3 ^ m - 3 ^ n : ℕ) : ℤ) := by exact_mod_cast ha
      rwa [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hgt.le), Nat.cast_pow, Nat.cast_pow] at this
    have habs : (d.natAbs : ℤ) = (3 : ℤ) ^ m - (3 : ℤ) ^ n := by
      rw [← h, Int.natAbs_of_nonneg (by linarith)]
    omega

inductive Five : Type
  | prin
  | e0
  | e1
  | e2
  | e3
  deriving DecidableEq

def fiveMul : Five → Five → Five
  | .prin, y => y
  | x, .prin => x
  | _, _ => .e3

instance : Mul Five := ⟨fiveMul⟩

def conFromClass (cls : Five → ℕ) (hprin : ∀ x, cls x = cls .prin ↔ x = .prin) : Con Five where
  r x y := cls x = cls y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  mul' := by
    intro w x y z hwx hyz
    change cls (fiveMul w y) = cls (fiveMul x z)
    by_cases hw : w = .prin
    · subst hw
      have hx : x = .prin := (hprin x).1 hwx.symm
      subst hx
      exact hyz
    · have hx : x ≠ .prin := fun h => hw ((hprin w).1 (hwx.trans (by rw [h])))
      by_cases hy : y = .prin
      · subst hy
        have hz : z = .prin := (hprin z).1 hyz.symm
        subst hz
        cases w <;> cases x <;> simp_all [fiveMul]
      · have hz : z ≠ .prin := fun h => hy ((hprin y).1 (hyz.trans (by rw [h])))
        have h1 : fiveMul w y = .e3 := by cases w <;> cases y <;> simp_all [fiveMul]
        have h2 : fiveMul x z = .e3 := by cases x <;> cases z <;> simp_all [fiveMul]
        rw [h1, h2]

def clsA : Five → ℕ
  | .prin => 0
  | .e0 => 1
  | .e1 => 1
  | .e2 => 2
  | .e3 => 3

def clsB : Five → ℕ
  | .prin => 0
  | .e0 => 1
  | .e2 => 1
  | .e1 => 2
  | .e3 => 2

def clsC : Five → ℕ
  | .prin => 0
  | .e0 => 1
  | .e1 => 1
  | .e2 => 2
  | .e3 => 2

def conA : Con Five := conFromClass clsA (by intro x; cases x <;> simp [clsA])
def conB : Con Five := conFromClass clsB (by intro x; cases x <;> simp [clsB])
def conC : Con Five := conFromClass clsC (by intro x; cases x <;> simp [clsC])

def IsPrincipal {α : Type} (p : Ultrafilter α) : Prop :=
  ∃ a : α, p = pure a

lemma infinite_of_not_isPrincipal {α : Type} {p : Ultrafilter α} (hp : ¬ IsPrincipal p)
    {s : Set α} (hs : s ∈ p) : s.Infinite := by
  intro hfin
  rcases Ultrafilter.eq_pure_of_finite_mem hfin hs with ⟨x, _, rfl⟩
  exact hp ⟨x, rfl⟩

def InBand {α : Type} (f : α → ℤ) (i : ℕ) (p : Ultrafilter α) : Prop :=
  ¬ IsPrincipal p ∧ ∃ c : ℤ, { a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + i) + c } ∈ p

lemma not_modular_of_embed {α : Type} [Add α] (f : α → ℤ)
    (hf_inj : Function.Injective f)
    (hf_add : ∀ x y : α, f (x + y) = f x + f y)
    (hf_pow3 : ∀ k : ℕ, ∃ x : α, f x = (3 : ℤ) ^ k) :
    letI : Mul (Ultrafilter α) := ⟨beta (· + ·)⟩
    ¬ IsModularLattice (Con (Ultrafilter α)) := by
  letI : Mul (Ultrafilter α) := ⟨beta (· + ·)⟩
  have h_add_inj_left : ∀ a : α, Function.Injective (a + ·) := fun a x y h =>
    hf_inj (by have := congrArg f h; rw [hf_add, hf_add] at this; linarith)
  have h_add_inj_right : ∀ b : α, Function.Injective (· + b) := fun b x y h =>
    hf_inj (by have := congrArg f h; rw [hf_add, hf_add] at this; linarith)
  have h_pure_add : ∀ a b : α, beta (· + ·) (pure a) (pure b) = pure (a + b) := by
    intro a b
    simp only [beta]
    change (pure b : Ultrafilter α) >>= (fun y => (pure a : Ultrafilter α).map (fun x => x + y)) =
      pure (a + b)
    rw [pure_bind, Ultrafilter.map_pure]
  have h_pure_left : ∀ (a : α) (q : Ultrafilter α), beta (· + ·) (pure a) q = q.map (a + ·) := by
    intro a q
    ext s
    change {b | {x | x + b ∈ s} ∈ (pure a : Ultrafilter α)} ∈ q ↔ {b | a + b ∈ s} ∈ q
    simp [Ultrafilter.mem_pure]
  have h_pure_right : ∀ (p : Ultrafilter α) (b : α), beta (· + ·) p (pure b) = p.map (· + b) := by
    intro p b
    simp only [beta]
    change (pure b : Ultrafilter α) >>= (fun y => p.map (fun x => x + y)) = p.map (· + b)
    rw [pure_bind]
  have h_nonprin_map_inj : ∀ {p : Ultrafilter α} {g : α → α},
      ¬ IsPrincipal p → Function.Injective g → ¬ IsPrincipal (p.map g) := by
    intro p g hp hg ⟨c, hc⟩
    have hmem : g ⁻¹' {c} ∈ p := by
      rw [← Ultrafilter.mem_map, hc]
      exact Ultrafilter.mem_pure.2 rfl
    have hsub : (g ⁻¹' {c}).Subsingleton := fun x hx y hy => hg (hx.trans hy.symm)
    exact infinite_of_not_isPrincipal hp hmem hsub.finite
  have h_nonprin_mul_left : ∀ {p q : Ultrafilter α}, ¬ IsPrincipal p → ¬ IsPrincipal (beta (· + ·) p q) := by
    intro p q hp ⟨c, hc⟩
    have hmem : {c} ∈ beta (· + ·) p q := by rw [hc]; exact Ultrafilter.mem_pure.2 rfl
    change {b | {a | a + b ∈ ({c} : Set α)} ∈ p} ∈ q at hmem
    rcases q.nonempty_of_mem hmem with ⟨b, hb⟩
    have hsub : {a : α | a + b ∈ ({c} : Set α)}.Subsingleton :=
      fun x hx y hy => h_add_inj_right b (hx.trans hy.symm)
    exact infinite_of_not_isPrincipal hp hb hsub.finite
  have h_nonprin_mul_right : ∀ {p q : Ultrafilter α}, ¬ IsPrincipal q → ¬ IsPrincipal (beta (· + ·) p q) := by
    intro p q hq
    by_cases hp : IsPrincipal p
    · rcases hp with ⟨a, rfl⟩
      rw [h_pure_left]
      exact h_nonprin_map_inj hq (h_add_inj_left a)
    · exact h_nonprin_mul_left hp
  have h_band_trans_right : ∀ {i : ℕ} {p : Ultrafilter α} (b : α),
      InBand f i (p.map (· + b)) ↔ InBand f i p := by
    intro i p b
    constructor
    · rintro ⟨hnp, c, hc⟩
      have hp : ¬ IsPrincipal p := fun ⟨a, ha⟩ => hnp ⟨a + b, by rw [ha, Ultrafilter.map_pure]⟩
      refine ⟨hp, c - f b, ?_⟩
      rw [Ultrafilter.mem_map] at hc
      convert hc using 1
      ext a
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hf_add]
      constructor <;> (rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩)
    · rintro ⟨hp, c, hc⟩
      refine ⟨h_nonprin_map_inj hp (h_add_inj_right b), c + f b, ?_⟩
      rw [Ultrafilter.mem_map]
      convert hc using 1
      ext a
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hf_add]
      constructor <;> (rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩)
  have h_band_trans_left : ∀ {i : ℕ} (a : α) {q : Ultrafilter α},
      InBand f i (q.map (a + ·)) ↔ InBand f i q := by
    intro i a q
    have heq : (a + ·) = (· + a) := by
      funext x
      exact hf_inj (by rw [hf_add, hf_add, add_comm])
    rw [heq]
    exact h_band_trans_right a
  have h_band_disj : ∀ {i j : ℕ}, i < 3 → j < 3 → i ≠ j →
      ∀ p : Ultrafilter α, ¬ (InBand f i p ∧ InBand f j p) := by
    intro i j hi hj hij p ⟨⟨hp, c₁, hc₁⟩, ⟨_, c₂, hc₂⟩⟩
    have hinter : ({ a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + i) + c₁ } ∩
        { a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + j) + c₂ }) ∈ p :=
      Filter.inter_mem hc₁ hc₂
    have hinf := infinite_of_not_isPrincipal hp hinter
    let B := (c₂ - c₁).natAbs
    have hfin : ({ a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + i) + c₁ } ∩
        { a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + j) + c₂ }).Finite := by
      have hsub : ({ a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + i) + c₁ } ∩
          { a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + j) + c₂ }) ⊆
          f ⁻¹' ((fun m : ℕ => (3 : ℤ) ^ m + c₁) '' ((Finset.range (B + 1) : Finset ℕ) : Set ℕ)) := by
        intro a ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
        have hne : 3 * k₁ + i ≠ 3 * k₂ + j := by omega
        have hdiff : (3 : ℤ) ^ (3 * k₁ + i) - (3 : ℤ) ^ (3 * k₂ + j) = c₂ - c₁ := by linarith
        have hle : 3 * k₁ + i ≤ B := pow3_diff_bound hne hdiff
        exact ⟨3 * k₁ + i, by simp [Finset.mem_range]; omega, hk₁.symm⟩
      exact (((Finset.range (B + 1)).finite_toSet.image _).preimage hf_inj.injOn).subset hsub
    exact hinf hfin
  have h_nonprin_mul_not_band : ∀ {i : ℕ} {p q : Ultrafilter α},
      ¬ IsPrincipal p → ¬ IsPrincipal q → ¬ InBand f i (beta (· + ·) p q) := by
    intro i p q hp hq ⟨_, c, hc⟩
    change {b | {a | ∃ k : ℕ, f (a + b) = (3 : ℤ) ^ (3 * k + i) + c} ∈ p} ∈ q at hc
    have hqinf := infinite_of_not_isPrincipal hq hc
    rcases hqinf.nonempty with ⟨b₁, hb₁⟩
    rcases (hqinf.diff (Set.finite_singleton b₁)).nonempty with ⟨b₂, hb₂, hbne⟩
    have hb12 : b₁ ≠ b₂ := fun h => hbne (by simp [h])
    have hinter : ({a | ∃ k : ℕ, f (a + b₁) = (3 : ℤ) ^ (3 * k + i) + c} ∩
        {a | ∃ k : ℕ, f (a + b₂) = (3 : ℤ) ^ (3 * k + i) + c}) ∈ p :=
      Filter.inter_mem hb₁ hb₂
    have hpinf := infinite_of_not_isPrincipal hp hinter
    let B := (f b₁ - f b₂).natAbs
    have hfin : ({a | ∃ k : ℕ, f (a + b₁) = (3 : ℤ) ^ (3 * k + i) + c} ∩
        {a | ∃ k : ℕ, f (a + b₂) = (3 : ℤ) ^ (3 * k + i) + c}).Finite := by
      have hsub : ({a | ∃ k : ℕ, f (a + b₁) = (3 : ℤ) ^ (3 * k + i) + c} ∩
          {a | ∃ k : ℕ, f (a + b₂) = (3 : ℤ) ^ (3 * k + i) + c}) ⊆
          f ⁻¹' ((fun m : ℕ => (3 : ℤ) ^ m + (c - f b₁)) '' ((Finset.range (B + 1) : Finset ℕ) : Set ℕ)) := by
        intro a ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
        rw [hf_add] at hk₁ hk₂
        have hne_fb : f b₁ ≠ f b₂ := fun h => hb12 (hf_inj h)
        have hdiff : (3 : ℤ) ^ (3 * k₁ + i) - (3 : ℤ) ^ (3 * k₂ + i) = f b₁ - f b₂ := by linarith
        have hne_exp : 3 * k₁ + i ≠ 3 * k₂ + i := by
          intro h
          rw [h, sub_self] at hdiff
          exact hne_fb (by linarith)
        have hle : 3 * k₁ + i ≤ B := pow3_diff_bound hne_exp hdiff
        exact ⟨3 * k₁ + i, by simp [Finset.mem_range]; omega, by linarith⟩
      exact (((Finset.range (B + 1)).finite_toSet.image _).preimage hf_inj.injOn).subset hsub
    exact hpinf hfin
  classical
  let φ : Ultrafilter α → Five := fun p =>
    if IsPrincipal p then .prin
    else if InBand f 0 p then .e0
    else if InBand f 1 p then .e1
    else if InBand f 2 p then .e2
    else .e3
  have hφ_mul : ∀ p q : Ultrafilter α, φ (p * q) = φ p * φ q := by
    intro p q
    change φ (beta (· + ·) p q) = fiveMul (φ p) (φ q)
    by_cases hp : IsPrincipal p
    · rcases hp with ⟨a, rfl⟩
      by_cases hq : IsPrincipal q
      · rcases hq with ⟨b, rfl⟩
        rw [h_pure_add]
        simp [φ, IsPrincipal, fiveMul]
      · rw [h_pure_left]
        have hnp : ¬ IsPrincipal (q.map (a + ·)) := h_nonprin_map_inj hq (h_add_inj_left a)
        have hp_prin : IsPrincipal (pure a : Ultrafilter α) := ⟨a, rfl⟩
        simp only [φ, if_pos hp_prin, fiveMul]
        rw [if_neg hnp, if_neg hq]
        simp only [h_band_trans_left]
    · by_cases hq : IsPrincipal q
      · rcases hq with ⟨b, rfl⟩
        rw [h_pure_right]
        have hnp : ¬ IsPrincipal (p.map (· + b)) := h_nonprin_map_inj hp (h_add_inj_right b)
        have hq_prin : IsPrincipal (pure b : Ultrafilter α) := ⟨b, rfl⟩
        simp only [φ, if_neg hp, if_neg hnp, if_pos hq_prin, h_band_trans_right]
        split_ifs <;> rfl
      · have hnp : ¬ IsPrincipal (beta (· + ·) p q) := h_nonprin_mul_left hp
        have h0 : ¬ InBand f 0 (beta (· + ·) p q) := h_nonprin_mul_not_band hp hq
        have h1 : ¬ InBand f 1 (beta (· + ·) p q) := h_nonprin_mul_not_band hp hq
        have h2 : ¬ InBand f 2 (beta (· + ·) p q) := h_nonprin_mul_not_band hp hq
        simp only [φ, if_neg hp, if_neg hq, if_neg hnp, if_neg h0, if_neg h1, if_neg h2]
        split_ifs <;> rfl
  have hex_band : ∀ i : ℕ, ∃ p : Ultrafilter α, InBand f i p := by
    intro i
    let g : ℕ → α := fun k => Classical.choose (hf_pow3 (3 * k + i))
    have hg_spec : ∀ k, f (g k) = (3 : ℤ) ^ (3 * k + i) :=
      fun k => Classical.choose_spec (hf_pow3 (3 * k + i))
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ h
      have h1 : (3 : ℤ) ^ (3 * k₁ + i) = (3 : ℤ) ^ (3 * k₂ + i) := by
        rw [← hg_spec k₁, ← hg_spec k₂, h]
      have h2 : (3 : ℕ) ^ (3 * k₁ + i) = (3 : ℕ) ^ (3 * k₂ + i) := by exact_mod_cast h1
      have h3 : 3 * k₁ + i = 3 * k₂ + i := Nat.pow_right_injective (by norm_num) h2
      omega
    refine ⟨(Filter.hyperfilter ℕ).map g, ?_, 0, ?_⟩
    · intro ⟨c, hc⟩
      have hmem : g ⁻¹' {c} ∈ Filter.hyperfilter ℕ := by
        rw [← Ultrafilter.mem_map, hc]
        exact Ultrafilter.mem_pure.2 rfl
      have hsub : (g ⁻¹' {c}).Subsingleton := fun x hx y hy => hg_inj (hx.trans hy.symm)
      exact hsub.finite.notMem_hyperfilter hmem
    · rw [Ultrafilter.mem_map]
      have huniv : g ⁻¹' {a : α | ∃ k : ℕ, f a = (3 : ℤ) ^ (3 * k + i) + 0} = Set.univ := by
        ext k
        simp [hg_spec k]
      rw [huniv]
      exact Filter.univ_mem
  rcases hex_band 0 with ⟨p0, hp0⟩
  rcases hex_band 1 with ⟨p1, hp1⟩
  rcases hex_band 2 with ⟨p2, hp2⟩
  let p3 := beta (· + ·) p0 p0
  have hφ0 : φ p0 = .e0 := by
    simp only [φ, if_neg hp0.1, if_pos hp0]
  have hφ1 : φ p1 = .e1 := by
    have h0 : ¬ InBand f 0 p1 := fun h => h_band_disj (by omega) (by omega) (by omega) p1 ⟨h, hp1⟩
    simp only [φ, if_neg hp1.1, if_neg h0, if_pos hp1]
  have hφ2 : φ p2 = .e2 := by
    have h0 : ¬ InBand f 0 p2 := fun h => h_band_disj (by omega) (by omega) (by omega) p2 ⟨h, hp2⟩
    have h1 : ¬ InBand f 1 p2 := fun h => h_band_disj (by omega) (by omega) (by omega) p2 ⟨h, hp2⟩
    simp only [φ, if_neg hp2.1, if_neg h0, if_neg h1, if_pos hp2]
  have hφ3 : φ p3 = .e3 := by
    change φ (p0 * p0) = .e3
    rw [hφ_mul, hφ0]
    rfl
  intro hmod
  let a := conA.comap φ hφ_mul
  let b := conB.comap φ hφ_mul
  let c := conC.comap φ hφ_mul
  have hac : a ≤ c := by
    rw [Con.le_def]
    intro x y hxy
    simp only [a, c, Con.comap_rel, conA, conC, conFromClass] at hxy ⊢
    generalize hfx : φ x = fx at hxy ⊢
    generalize hfy : φ y = fy at hxy ⊢
    cases fx <;> cases fy <;> simp_all [clsA, clsC]
  have hbc_le_a : b ⊓ c ≤ a := by
    rw [Con.le_def]
    intro x y hxy
    rw [Con.inf_iff_and] at hxy
    rcases hxy with ⟨hbxy, hcxy⟩
    simp only [a, b, c, Con.comap_rel, conA, conB, conC, conFromClass] at hbxy hcxy ⊢
    generalize hfx : φ x = fx at hbxy hcxy ⊢
    generalize hfy : φ y = fy at hbxy hcxy ⊢
    cases fx <;> cases fy <;> simp_all [clsA, clsB, clsC]
  have h_sup_inf : (a ⊔ b) ⊓ c ≤ a := by
    have h1 := hmod.sup_inf_le_assoc_of_le b hac
    have h2 : a ⊔ b ⊓ c = a := sup_eq_left.2 hbc_le_a
    rwa [h2] at h1
  have hp23_c : c p2 p3 := by
    simp [c, Con.comap_rel, hφ2, hφ3, conC, conFromClass, clsC]
  have hp20_b : b p2 p0 := by
    simp [b, Con.comap_rel, hφ2, hφ0, conB, conFromClass, clsB]
  have hp01_a : a p0 p1 := by
    simp [a, Con.comap_rel, hφ0, hφ1, conA, conFromClass, clsA]
  have hp13_b : b p1 p3 := by
    simp [b, Con.comap_rel, hφ1, hφ3, conB, conFromClass, clsB]
  have hp23_ab : (a ⊔ b) p2 p3 := by
    have h1 : (a ⊔ b) p2 p0 := Con.le_def.1 le_sup_right hp20_b
    have h2 : (a ⊔ b) p0 p1 := Con.le_def.1 le_sup_left hp01_a
    have h3 : (a ⊔ b) p1 p3 := Con.le_def.1 le_sup_right hp13_b
    exact (a ⊔ b).trans ((a ⊔ b).trans h1 h2) h3
  have hp23_a : a p2 p3 := Con.le_def.1 h_sup_inf (Con.inf_iff_and.2 ⟨hp23_ab, hp23_c⟩)
  simp [a, Con.comap_rel, hφ2, hφ3, conA, conFromClass, clsA] at hp23_a

end OMA.P_mo_427135

theorem OMA.solution : type_of% @OMA.S_mo_427135.main := by
  refine ⟨fun s t => ⟨OMA.P_mo_427135.preserved_imp_criterion, OMA.P_mo_427135.criterion_imp_preserved⟩, ?_, ?_⟩
  · exact OMA.P_mo_427135.not_modular_of_embed (fun n : ℕ => (n : ℤ))
      Nat.cast_injective (fun x y => by simp) (fun k => ⟨3 ^ k, by simp⟩)
  · exact OMA.P_mo_427135.not_modular_of_embed (fun z : ℤ => z)
      Function.injective_id (fun _ _ => rfl) (fun k => ⟨(3 : ℤ) ^ k, rfl⟩)
