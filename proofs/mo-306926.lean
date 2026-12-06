import OMAStatements.S_mo_306926

open OMA.S_mo_306926

namespace OMA.P_mo_306926

lemma cost_charge_reads {n : ℕ} (r : Run n) (a b c : ℕ) :
    (r.charge a b c).cost.reads = a + r.cost.reads := rfl

lemma cost_charge_writes {n : ℕ} (r : Run n) (a b c : ℕ) :
    (r.charge a b c).cost.writes = b + r.cost.writes := rfl

lemma cost_charge_scalar {n : ℕ} (r : Run n) (a b c : ℕ) :
    (r.charge a b c).cost.scalar = c + r.cost.scalar := rfl

lemma output_charge {n : ℕ} (r : Run n) (a b c : ℕ) :
    (r.charge a b c).output = r.output := rfl

lemma arrayFinish_cost {n : ℕ} (i p q j : Cell n) (d turn : Bool) (w : Arrays n) :
    let c := ((arrayFinish i p q j d turn).run w).cost
    c.reads ≤ 1 ∧ c.writes ≤ 8 ∧ c.scalar ≤ 4 := by
  cases turn <;>
    simp [arrayFinish, Code.run, Run.charge]

lemma arrayRun_cost (n : ℕ) (w : Arrays n) :
    let c := (arrayRun w).cost
    c.reads ≤ 6 ∧ c.writes ≤ 8 ∧ c.scalar ≤ 15 ∧ c.total ≤ 29 := by
  have h :
      let c := (arrayRun w).cost
      c.reads ≤ 6 ∧ c.writes ≤ 8 ∧ c.scalar ≤ 15 := by
    simp only [arrayRun, arrayCode, Code.move, arrayFinish, Code.run, Run.charge]
    split_ifs <;> simp only [Nat.add_zero, Nat.zero_add] <;> omega
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  simp only [Cost.total]
  omega

lemma setCell_ofFn {n : ℕ} {α : Type} (f : Cell n → α) (i : Cell n) (x : α) :
    setCell (Vector.ofFn f) i x = Vector.ofFn (Function.update f i x) := by
  ext m hm
  simp only [setCell, Vector.getElem_set, Vector.getElem_ofFn, Function.update]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 (Fin.ext h1.symm)
  · exfalso; exact h1 (congrArg Fin.val h2).symm
  · rfl

lemma readCell_encode_perm {n : ℕ} (s : State n) (i : Cell n) :
    readCell (encode s) .perm i = s.a i := by
  simp [readCell, encode]

lemma readCell_encode_pos {n : ℕ} (s : State n) (i : Cell n) :
    readCell (encode s) .pos i = s.a.symm i := by
  simp [readCell, encode]

lemma readCell_encode_right {n : ℕ} (s : State n) (i : Cell n) :
    readCell (encode s) .right i = s.right i := by
  simp [readCell, encode]

lemma readCell_encode_focus {n : ℕ} (s : State n) (i : Cell n) :
    readCell (encode s) .focus i = s.focus i := by
  simp [readCell, encode]

lemma exchange_eq_update {n : ℕ} (a : Equiv.Perm (Cell n)) (p q : Cell n) :
    (⇑(exchange a p q)) = Function.update (Function.update (⇑a) p (a q)) q (a p) := by
  funext x
  simp only [exchange, Equiv.trans_apply, Function.update]
  by_cases hq : x = q
  · subst hq; simp [Equiv.swap_apply_right]
  · by_cases hp : x = p
    · subst hp; simp [hq, Equiv.swap_apply_left]
    · simp [hq, hp, Equiv.swap_apply_of_ne_of_ne hp hq]

lemma exchange_symm_eq_update {n : ℕ} (a : Equiv.Perm (Cell n)) (p q : Cell n) :
    (⇑(exchange a p q).symm) =
      Function.update (Function.update (⇑a.symm) (a p) q) (a q) p := by
  funext y
  simp only [exchange, Equiv.symm_trans_apply, Equiv.symm_swap, Function.update]
  by_cases hq : y = a q
  · subst hq; simp [Equiv.swap_apply_right]
  · by_cases hp : y = a p
    · subst hp; simp [hq, Equiv.swap_apply_left]
    · have h1 : a.symm y ≠ p := fun h => hp (by rw [← h, a.apply_symm_apply])
      have h2 : a.symm y ≠ q := fun h => hq (by rw [← h, a.apply_symm_apply])
      simp [hq, hp, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma run_move_output {n : ℕ} (d : Bool) (p : Cell n)
    (inside : Cell n → Code n) (outside : Code n) (w : Arrays n) :
    ((Code.move d p inside outside).run w).output =
      match neighbor d p with
      | none => (outside.run w).output
      | some q => ((inside q).run w).output := by
  cases d
  · simp only [Code.move, neighbor, Bool.false_eq_true, ↓reduceIte, Code.run,
      output_charge, WordOp.eval, prev]
    by_cases h0 : (0 : Cell n) < p
    · have hne : p.val ≠ 0 := Nat.ne_of_gt h0
      simp [h0, hne, output_charge]
    · have heq : p.val = 0 := by
        have : ¬ (0 < p.val) := h0
        omega
      simp [h0, heq]
  · simp only [Code.move, neighbor, ↓reduceIte, Code.run, output_charge, WordOp.eval, top]
    by_cases hlt : p < (⟨n, by omega⟩ : Cell n)
    · have hlt' : p.val + 1 < n + 1 := by
        have : p.val < n := hlt
        omega
      simp [hlt, hlt', output_charge]
    · have hge : ¬ (p.val + 1 < n + 1) := by
        have : ¬ (p.val < n) := hlt
        omega
      simp [hlt, hge]

lemma arrayFinish_encode {n : ℕ} (s : State n) (i p q : Cell n) (turn : Bool)
    (hp : p = s.a.symm i) :
    ((arrayFinish i p q (s.a q) (s.right i) turn).run (encode s)).output =
      some (encode (finish s i p q turn)) := by
  have hi : s.a p = i := by rw [hp, s.a.apply_symm_apply]
  cases turn
  · simp only [arrayFinish, finish, encode, Code.run, Run.charge, Run.output,
      writeCell, setCell_ofFn, Bool.false_eq_true, ↓reduceIte]
    rw [exchange_eq_update, exchange_symm_eq_update, hi]
  · simp only [arrayFinish, finish, encode, Code.run, Run.charge, Run.output,
      writeCell, WordOp.eval, ↓reduceIte]
    simp only [readCell, Vector.getElem_ofFn, setCell_ofFn, Fin.eta]
    rw [exchange_eq_update, exchange_symm_eq_update, hi]

lemma arrayStep_encode {n : ℕ} (s : State n) :
    arrayStep (encode s) = (step s).map encode := by
  unfold arrayStep arrayRun arrayCode step
  simp only [Code.run, output_charge, readCell_encode_focus, WordOp.eval]
  by_cases hi : s.focus (top n) = 0
  · simp [hi, Code.run, Run.output]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Code.run, output_charge,
      readCell_encode_pos, readCell_encode_right, run_move_output, Option.bind_eq_bind]
    cases hq : neighbor (s.right (s.focus (top n))) (s.a.symm (s.focus (top n))) with
    | none =>
      simp [Code.run, Run.output]
    | some q =>
      simp only [Option.bind_some, Code.run, output_charge, readCell_encode_perm, run_move_output]
      cases hr : neighbor (s.right (s.focus (top n))) q with
      | none =>
        simpa [lookAhead, hr] using arrayFinish_encode s (s.focus (top n))
          (s.a.symm (s.focus (top n))) q true rfl
      | some r =>
        simp only [Code.run, output_charge, readCell_encode_perm, WordOp.eval]
        simpa [lookAhead, hr] using arrayFinish_encode s (s.focus (top n))
          (s.a.symm (s.focus (top n))) q (decide (s.focus (top n) < s.a r)) rfl

lemma atStep_arrayStep_encode {n : ℕ} (s : State n) (k : ℕ) :
    atStep arrayStep (encode s) k = (atStep step s k).map encode := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [atStep, ih]
    cases atStep step s k with
    | none => rfl
    | some t => simp [arrayStep_encode]

structure Inv {n : ℕ} (s : CountedState n) : Prop where
  count_eq : ∀ j : Cell n, s.count j = inversions s.state.a j
  dir_ok : ∀ j : Cell n, 0 < j →
    if s.state.right j then 0 < s.count j else s.count j < j.val
  focus_le : ∀ k : Cell n, s.state.focus k ≤ k
  focus_idem : ∀ k : Cell n, s.state.focus (s.state.focus k) = s.state.focus k
  focus_disj : ∀ k m : Cell n, s.state.focus k < m → m < k → s.state.focus m = m
  focus_end : ∀ k m : Cell n, s.state.focus k < m → m ≤ k →
    s.count m = 0 ∨ s.count m = m.val

lemma inversions_refl {n : ℕ} (j : Cell n) :
    inversions (Equiv.refl (Cell n)) j = 0 := by
  unfold inversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  simp only [Equiv.refl_symm, Equiv.refl_apply, not_and]
  intro h1 h2
  exact lt_asymm h1 h2

lemma inv_start (n : ℕ) : Inv (countedStart n) where
  count_eq j := by simp [countedStart, start, inversions_refl]
  dir_ok j hj := by simpa [countedStart, start] using hj
  focus_le k := le_refl k
  focus_idem k := rfl
  focus_disj k m h1 h2 := (lt_asymm h1 h2).elim
  focus_end k m h1 h2 := (not_lt.mpr h2 h1).elim

lemma card_lt_fin {n : ℕ} (m : Cell n) :
    (Finset.univ.filter fun j : Cell n => j < m).card = m.val := by
  have h : (Finset.univ.filter fun j : Cell n => j < m) =
      (Finset.range m.val).attach.map
        ⟨fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) m.isLt⟩,
         fun x y hxy => Subtype.ext (by simpa using congrArg Fin.val hxy)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists]
    constructor
    · intro hj
      exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact Finset.mem_range.mp hx
  rw [h, Finset.card_map, Finset.card_attach, Finset.card_range]

lemma inversions_le {n : ℕ} (a : Equiv.Perm (Cell n)) (m : Cell n) :
    inversions a m ≤ m.val := by
  unfold inversions
  rw [← card_lt_fin m]
  apply Finset.card_le_card
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact And.left

lemma inversions_eq_zero_iff {n : ℕ} (a : Equiv.Perm (Cell n)) (m : Cell n) :
    inversions a m = 0 ↔ ∀ j < m, a.symm j < a.symm m := by
  unfold inversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h j hj
    have hnot := h (Finset.mem_univ j)
    have hle : a.symm j ≤ a.symm m := not_lt.mp (fun hlt => hnot ⟨hj, hlt⟩)
    exact lt_of_le_of_ne hle (fun heq => ne_of_lt hj (a.symm.injective heq))
  · intro h j _ ⟨hj, hlt⟩
    exact lt_asymm (h j hj) hlt

lemma inversions_eq_val_iff {n : ℕ} (a : Equiv.Perm (Cell n)) (m : Cell n) :
    inversions a m = m.val ↔ ∀ j < m, a.symm m < a.symm j := by
  unfold inversions
  rw [← card_lt_fin m]
  have hsub : (Finset.univ.filter fun j : Cell n => j < m ∧ a.symm m < a.symm j) ⊆
      (Finset.univ.filter fun j : Cell n => j < m) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.left
  constructor
  · intro hcard j hj
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : j ∈ Finset.univ.filter fun j : Cell n => j < m := by simp [hj]
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2.2
  · intro hall
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun hj => ⟨hj, hall j hj⟩⟩

lemma contiguous_le_i {n : ℕ} (a : Equiv.Perm (Cell n)) (i : Cell n)
    (hend : ∀ m : Cell n, i < m → inversions a m = 0 ∨ inversions a m = m.val)
    {x y z : Cell n} (hxy : x < y) (hyz : y < z) (hx : a x ≤ i) (hz : a z ≤ i) :
    a y ≤ i := by
  by_contra hgt
  push Not at hgt
  have hxm : a x < a y := lt_of_le_of_lt hx hgt
  have hzm : a z < a y := lt_of_le_of_lt hz hgt
  rcases hend (a y) hgt with h0 | hval
  · have h := (inversions_eq_zero_iff a (a y)).mp h0 (a z) hzm
    rw [a.symm_apply_apply, a.symm_apply_apply] at h
    exact lt_asymm hyz h
  · have h := (inversions_eq_val_iff a (a y)).mp hval (a x) hxm
    rw [a.symm_apply_apply, a.symm_apply_apply] at h
    exact lt_asymm hxy h

lemma neighbor_exists_and_lt {n : ℕ} (a : Equiv.Perm (Cell n)) (i : Cell n) (d : Bool)
    (hdir : if d then 0 < inversions a i else inversions a i < i.val)
    (hend : ∀ m : Cell n, i < m → inversions a m = 0 ∨ inversions a m = m.val) :
    ∃ q : Cell n, neighbor d (a.symm i) = some q ∧ a q < i := by
  set p := a.symm i
  have hap : a p = i := a.apply_symm_apply i
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdir
    have hex : ∃ j < i, a.symm j < p := by
      by_contra hall
      push Not at hall
      have hall' : ∀ j < i, p < a.symm j := fun j hj =>
        lt_of_le_of_ne (hall j hj) (fun heq => ne_of_lt hj (a.symm.injective heq.symm))
      have := (inversions_eq_val_iff a i).mpr hall'
      omega
    rcases hex with ⟨j, hji, hjp⟩
    have hp0 : p.val ≠ 0 := by
      have : (a.symm j).val < p.val := hjp
      omega
    refine ⟨⟨p.val - 1, by omega⟩, ?_, ?_⟩
    · simp [neighbor, hp0]
    · set q : Cell n := ⟨p.val - 1, by omega⟩
      have hqp : q < p := by
        show p.val - 1 < p.val
        omega
      have hjq : a.symm j ≤ q := by
        show (a.symm j).val ≤ p.val - 1
        have : (a.symm j).val < p.val := hjp
        omega
      rcases eq_or_lt_of_le hjq with heq | hlt
      · rw [← heq]; simpa using hji
      · have hle : a q ≤ i := contiguous_le_i a i hend hlt hqp
          (by rw [a.apply_symm_apply]; exact le_of_lt hji) (le_of_eq hap)
        exact lt_of_le_of_ne hle (fun heq => ne_of_lt hqp (a.injective (heq.trans hap.symm)))
  · simp only [↓reduceIte] at hdir
    have hex : ∃ j < i, p < a.symm j := by
      by_contra hall
      push Not at hall
      have hall' : ∀ j < i, a.symm j < p := fun j hj =>
        lt_of_le_of_ne (hall j hj) (fun heq => ne_of_lt hj (a.symm.injective heq))
      have := (inversions_eq_zero_iff a i).mpr hall'
      omega
    rcases hex with ⟨j, hji, hpj⟩
    have hpn : p.val + 1 < n + 1 := by
      have : p.val < (a.symm j).val := hpj
      have : (a.symm j).val < n + 1 := (a.symm j).isLt
      omega
    refine ⟨⟨p.val + 1, hpn⟩, ?_, ?_⟩
    · simp [neighbor, hpn]
    · set q : Cell n := ⟨p.val + 1, hpn⟩
      have hpq : p < q := by
        show p.val < p.val + 1
        omega
      have hqj : q ≤ a.symm j := by
        show p.val + 1 ≤ (a.symm j).val
        have : p.val < (a.symm j).val := hpj
        omega
      rcases eq_or_lt_of_le hqj with heq | hlt
      · rw [heq]; simpa using hji
      · have hle : a q ≤ i := contiguous_le_i a i hend hpq hlt
          (le_of_eq hap) (by rw [a.apply_symm_apply]; exact le_of_lt hji)
        exact lt_of_le_of_ne hle (fun heq => ne_of_gt hpq (a.injective (heq.trans hap.symm)))

lemma swap_adj_lt_iff {n : ℕ} {p q x y : Cell n} (hadj : p.val + 1 = q.val ∨ q.val + 1 = p.val)
    (hnot : ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) :
    Equiv.swap p q x < Equiv.swap p q y ↔ x < y := by
  by_cases hxp : x = p
  · subst hxp
    have hyq : y ≠ q := fun h => hnot (Or.inl ⟨rfl, h⟩)
    by_cases hyp : y = x
    · subst hyp; simp
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyp hyq]
      show q.val < y.val ↔ x.val < y.val
      have : y.val ≠ x.val := fun h => hyp (Fin.ext h)
      have : y.val ≠ q.val := fun h => hyq (Fin.ext h)
      omega
  · by_cases hxq : x = q
    · subst hxq
      have hyp : y ≠ p := fun h => hnot (Or.inr ⟨rfl, h⟩)
      by_cases hyq : y = x
      · subst hyq; simp
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyp hyq]
        show p.val < y.val ↔ x.val < y.val
        have : y.val ≠ p.val := fun h => hyp (Fin.ext h)
        have : y.val ≠ x.val := fun h => hyq (Fin.ext h)
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
      by_cases hyp : y = p
      · subst hyp
        rw [Equiv.swap_apply_left]
        show x.val < q.val ↔ x.val < y.val
        have : x.val ≠ y.val := fun h => hxp (Fin.ext h)
        have : x.val ≠ q.val := fun h => hxq (Fin.ext h)
        omega
      · by_cases hyq : y = q
        · subst hyq
          rw [Equiv.swap_apply_right]
          show x.val < p.val ↔ x.val < y.val
          have : x.val ≠ p.val := fun h => hxp (Fin.ext h)
          have : x.val ≠ y.val := fun h => hxq (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq]

lemma neighbor_adj {n : ℕ} {d : Bool} {p q : Cell n} (h : neighbor d p = some q) :
    p.val + 1 = q.val ∨ q.val + 1 = p.val := by
  cases d
  · simp only [neighbor, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with h0
    cases h
    right
    dsimp only
    omega
  · simp only [neighbor, ↓reduceIte] at h
    split_ifs at h with hlt
    cases h
    left
    rfl

lemma inversions_exchange_ne {n : ℕ} (a : Equiv.Perm (Cell n)) (i p q k : Cell n)
    (hp : p = a.symm i) (hadj : p.val + 1 = q.val ∨ q.val + 1 = p.val)
    (hqi : a q < i) (hki : k ≠ i) :
    inversions (exchange a p q) k = inversions a k := by
  unfold inversions
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro hjk
  simp only [exchange, Equiv.symm_trans_apply, Equiv.symm_swap]
  apply swap_adj_lt_iff hadj
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hki (a.symm.injective (h1.trans hp))
  · have hkj : k = a q := by rw [← h1, a.apply_symm_apply]
    have hji : j = i := a.symm.injective (h2.trans hp)
    rw [hkj, hji] at hjk
    exact lt_asymm hqi hjk

lemma inversions_exchange_self {n : ℕ} (a : Equiv.Perm (Cell n)) (i p q : Cell n) (d : Bool)
    (hp : p = a.symm i) (hq : neighbor d p = some q) (hqi : a q < i) :
    inversions (exchange a p q) i =
      if d then inversions a i - 1 else inversions a i + 1 := by
  have hadj := neighbor_adj hq
  set j := a q
  have hqj : q = a.symm j := (a.symm_apply_apply q).symm
  have hji : j < i := hqi
  set S1 := Finset.univ.filter fun x : Cell n => x < i ∧ a.symm i < a.symm x
  set S2 := Finset.univ.filter fun x : Cell n => x < i ∧ (exchange a p q).symm i < (exchange a p q).symm x
  have hmem_ne : ∀ x : Cell n, x ≠ j → (x ∈ S2 ↔ x ∈ S1) := by
    intro x hxj
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro hxi
    simp only [exchange, Equiv.symm_trans_apply, Equiv.symm_swap]
    apply swap_adj_lt_iff hadj
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hxj (a.symm.injective (h2.trans hqj))
    · have : i = j := a.symm.injective (h1.trans hqj)
      exact ne_of_lt hji this.symm
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hqp : q < p := by
      simp only [neighbor, Bool.false_eq_true, ↓reduceIte] at hq
      split_ifs at hq with h0
      cases hq
      show p.val - 1 < p.val
      omega
    have hj1 : j ∉ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, ← hp, ← hqj]
      intro h; exact lt_asymm hqp h.2
    have hj2 : j ∈ S2 := by
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, exchange,
        Equiv.symm_trans_apply, Equiv.symm_swap, ← hp, ← hqj,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨hji, hqp⟩
    have hS2 : S2 = insert j S1 := by
      ext x
      by_cases hxj : x = j
      · subst hxj; simp [hj2]
      · simp [hxj, hmem_ne x hxj]
    show S2.card = S1.card + 1
    rw [hS2, Finset.card_insert_of_notMem hj1]
  · simp only [↓reduceIte]
    have hpq : p < q := by
      simp only [neighbor, ↓reduceIte] at hq
      split_ifs at hq with hlt
      cases hq
      show p.val < p.val + 1
      omega
    have hj1 : j ∈ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, ← hp, ← hqj]
      exact ⟨hji, hpq⟩
    have hj2 : j ∉ S2 := by
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, exchange,
        Equiv.symm_trans_apply, Equiv.symm_swap, ← hp, ← hqj,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      intro h; exact lt_asymm hpq h.2
    have hS1 : S1 = insert j S2 := by
      ext x
      by_cases hxj : x = j
      · subst hxj; simp [hj1]
      · simp [hxj, hmem_ne x hxj]
    show S2.card = S1.card - 1
    rw [hS1, Finset.card_insert_of_notMem hj2]
    omega

lemma lookAhead_eq_turn {n : ℕ} (s : CountedState n) (hs : Inv s)
    (i p q : Cell n) (hi : i = s.state.focus (top n)) (hi0 : i ≠ 0)
    (hp : p = s.state.a.symm i) (hq : neighbor (s.state.right i) p = some q)
    (hqi : s.state.a q < i) :
    let c := if s.state.right i then s.count i - 1 else s.count i + 1
    lookAhead s.state i q = decide (c = 0 ∨ c = i.val) := by
  intro c
  set a := s.state.a
  set d := s.state.right i
  have hap : a p = i := by rw [hp, a.apply_symm_apply]
  have hend : ∀ m : Cell n, i < m → inversions a m = 0 ∨ inversions a m = m.val := by
    intro m hm
    rw [← hs.count_eq m]
    exact hs.focus_end (top n) m (hi ▸ hm) (Fin.le_last m)
  have hc_inv : c = inversions (exchange a p q) i := by
    rw [inversions_exchange_self a i p q d hp hq hqi, ← hs.count_eq i]
  have ha'_eq : ∀ r : Cell n, r ≠ p → r ≠ q → exchange a p q r = a r := by
    intro r hrp hrq
    simp [exchange, Equiv.swap_apply_of_ne_of_ne hrp hrq]
  have ha'q : (exchange a p q).symm i = q := by
    simp [exchange, ← hp, Equiv.swap_apply_left]
  have ha'q_fwd : exchange a p q q = i := by
    simp [exchange, hap]
  cases hd : d
  · have hc_pos : 0 < c := by
      simp only [c, d, hd, Bool.false_eq_true, ↓reduceIte]
      omega
    have hqp : q < p := by
      simp only [d, hd, neighbor, Bool.false_eq_true, ↓reduceIte] at hq
      split_ifs at hq with h0
      cases hq
      show p.val - 1 < p.val
      omega
    have hiff : (c = 0 ∨ c = i.val) ↔ ∀ r : Cell n, r < q → i < a r := by
      rw [or_iff_right (Nat.ne_of_gt hc_pos), hc_inv, inversions_eq_val_iff]
      constructor
      · intro hall r hrq
        have hrp : r ≠ p := ne_of_lt (lt_trans hrq hqp)
        have hne : r ≠ q := ne_of_lt hrq
        by_contra hle
        push Not at hle
        have hlt : a r < i := lt_of_le_of_ne hle (fun heq => hrp (a.injective (heq.trans hap.symm)))
        have h1 := hall (a r) hlt
        rw [ha'q] at h1
        have h2 : (exchange a p q).symm (a r) = r := by
          rw [← ha'_eq r hrp hne, (exchange a p q).symm_apply_apply]
        rw [h2] at h1
        exact lt_asymm hrq h1
      · intro hall j hji
        rw [ha'q]
        set r := (exchange a p q).symm j
        have hrq : r ≠ q := fun heq => by
          have : j = i := by
            have := congrArg (exchange a p q) heq
            simpa [r, ha'q_fwd] using this
          exact ne_of_lt hji this
        by_contra hle
        push Not at hle
        have hlt : r < q := lt_of_le_of_ne hle hrq
        have hrp : r ≠ p := ne_of_lt (lt_trans hlt hqp)
        have har : a r = j := by
          rw [← ha'_eq r hrp hrq]
          exact (exchange a p q).apply_symm_apply j
        have := hall r hlt
        rw [har] at this
        exact lt_asymm hji this
    have hrt : s.state.right i = false := hd
    simp only [lookAhead, hrt, neighbor, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hq0
    · symm
      rw [decide_eq_true_iff, hiff]
      intro r hr
      have : r.val < q.val := hr
      omega
    · set r : Cell n := ⟨q.val - 1, by omega⟩
      have hrq : r < q := by show q.val - 1 < q.val; omega
      have hiff2 : i < a r ↔ ∀ r' : Cell n, r' < q → i < a r' := by
        constructor
        · intro har r' hr'
          have hr'r : r' ≤ r := by
            show r'.val ≤ q.val - 1
            have : r'.val < q.val := hr'
            omega
          rcases eq_or_lt_of_le hr'r with rfl | hlt
          · exact har
          · by_contra hle
            push Not at hle
            have := contiguous_le_i a i hend hlt (lt_trans hrq hqp) hle (le_of_eq hap)
            exact not_lt.mpr this har
        · intro hall; exact hall r hrq
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, hiff]
      exact hiff2
  · have hdir := hs.dir_ok i (Fin.pos_of_ne_zero hi0)
    simp only [d, hd, ↓reduceIte] at hdir
    have hc_lt : c < i.val := by
      simp only [c, d, hd, ↓reduceIte]
      have hle : s.count i ≤ i.val := by rw [hs.count_eq]; exact inversions_le a i
      omega
    have hpq : p < q := by
      simp only [d, hd, neighbor, ↓reduceIte] at hq
      split_ifs at hq with hlt
      cases hq
      show p.val < p.val + 1
      omega
    have hiff : (c = 0 ∨ c = i.val) ↔ ∀ r : Cell n, q < r → i < a r := by
      rw [or_iff_left (Nat.ne_of_lt hc_lt), hc_inv, inversions_eq_zero_iff]
      constructor
      · intro hall r hqr
        have hrp : r ≠ p := ne_of_gt (lt_trans hpq hqr)
        have hne : r ≠ q := ne_of_gt hqr
        by_contra hle
        push Not at hle
        have hlt : a r < i := lt_of_le_of_ne hle (fun heq => hrp (a.injective (heq.trans hap.symm)))
        have h1 := hall (a r) hlt
        rw [ha'q] at h1
        have h2 : (exchange a p q).symm (a r) = r := by
          rw [← ha'_eq r hrp hne, (exchange a p q).symm_apply_apply]
        rw [h2] at h1
        exact lt_asymm hqr h1
      · intro hall j hji
        rw [ha'q]
        set r := (exchange a p q).symm j
        have hrq : r ≠ q := fun heq => by
          have : j = i := by
            have := congrArg (exchange a p q) heq
            simpa [r, ha'q_fwd] using this
          exact ne_of_lt hji this
        by_contra hle
        push Not at hle
        have hlt : q < r := lt_of_le_of_ne hle hrq.symm
        have hrp : r ≠ p := ne_of_gt (lt_trans hpq hlt)
        have har : a r = j := by
          rw [← ha'_eq r hrp hrq]
          exact (exchange a p q).apply_symm_apply j
        have := hall r hlt
        rw [har] at this
        exact lt_asymm hji this
    have hrt : s.state.right i = true := hd
    simp only [lookAhead, hrt, neighbor, ↓reduceIte]
    split_ifs with hqn
    · set r : Cell n := ⟨q.val + 1, hqn⟩
      have hqr : q < r := by show q.val < q.val + 1; omega
      have hiff2 : i < a r ↔ ∀ r' : Cell n, q < r' → i < a r' := by
        constructor
        · intro har r' hr'
          have hrr' : r ≤ r' := by
            show q.val + 1 ≤ r'.val
            have : q.val < r'.val := hr'
            omega
          rcases eq_or_lt_of_le hrr' with rfl | hlt
          · exact har
          · by_contra hle
            push Not at hle
            have := contiguous_le_i a i hend (lt_trans hpq hqr) hlt (le_of_eq hap) hle
            exact not_lt.mpr this har
        · intro hall; exact hall r hqr
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, hiff]
      exact hiff2
    · symm
      rw [decide_eq_true_iff, hiff]
      intro r hr
      have : q.val < r.val := hr
      have : r.val < n + 1 := r.isLt
      omega

lemma inv_step {n : ℕ} (s : CountedState n) (hs : Inv s) :
    step s.state = (referenceStep s).map (fun t => t.state) ∧
    ∀ t, referenceStep s = some t → Inv t := by
  set i := s.state.focus (top n)
  by_cases hi0 : i = 0
  · refine ⟨by simp [step, referenceStep, i, hi0], fun t ht => ?_⟩
    simp [referenceStep, i, hi0] at ht
  · have hi_pos : 0 < i := Fin.pos_of_ne_zero hi0
    have hend : ∀ m : Cell n, i < m → inversions s.state.a m = 0 ∨ inversions s.state.a m = m.val := by
      intro m hm
      rw [← hs.count_eq m]
      exact hs.focus_end (top n) m hm (Fin.le_last m)
    have hdir_i : if s.state.right i then 0 < inversions s.state.a i
        else inversions s.state.a i < i.val := by
      rw [← hs.count_eq i]
      exact hs.dir_ok i hi_pos
    rcases neighbor_exists_and_lt s.state.a i (s.state.right i) hdir_i hend with ⟨q, hq, hqi⟩
    set p := s.state.a.symm i
    set c := if s.state.right i then s.count i - 1 else s.count i + 1
    set turn := decide (c = 0 ∨ c = i.val)
    have hlook : lookAhead s.state i q = turn :=
      lookAhead_eq_turn s hs i p q rfl hi0 rfl hq hqi
    have hstep_eq : step s.state = some (finish s.state i p q turn) := by
      simp [step, i, hi0, p, hq, hlook]
    have href_eq : referenceStep s =
        some ⟨finish s.state i p q turn, Function.update s.count i c⟩ := by
      simp [referenceStep, i, hi0, p, hq, c, turn]
    refine ⟨by rw [hstep_eq, href_eq]; rfl, fun t ht => ?_⟩
    rw [href_eq, Option.some.injEq] at ht
    subst ht
    have hadj := neighbor_adj hq
    have hcount' : ∀ j : Cell n, Function.update s.count i c j = inversions (exchange s.state.a p q) j := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        rw [inversions_exchange_self s.state.a i p q (s.state.right i) rfl hq hqi, ← hs.count_eq i]
      · simp only [Function.update_of_ne hji]
        rw [inversions_exchange_ne s.state.a i p q j rfl hadj hqi hji, hs.count_eq j]
    have hdir' : ∀ j : Cell n, 0 < j →
        if (if turn then Function.update s.state.right i (!s.state.right i) else s.state.right) j
        then 0 < Function.update s.count i c j
        else Function.update s.count i c j < j.val := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        have hle : s.count i ≤ i.val := by rw [hs.count_eq]; exact inversions_le s.state.a i
        have hdj := hs.dir_ok i hj
        have hjv : 0 < i.val := hj
        cases hturn : turn <;> cases hrt : s.state.right i
        · simp only [hrt, Bool.false_eq_true, ↓reduceIte] at hdj ⊢
          have hnot : ¬ (c = 0 ∨ c = i.val) := by
            intro h; have h' : turn = true := decide_eq_true h; rw [hturn] at h'; cases h'
          simp only [c, hrt, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
          omega
        · simp only [hrt, Bool.false_eq_true, ↓reduceIte] at hdj ⊢
          have hnot : ¬ (c = 0 ∨ c = i.val) := by
            intro h; have h' : turn = true := decide_eq_true h; rw [hturn] at h'; cases h'
          simp only [c, hrt, ↓reduceIte] at hnot ⊢
          omega
        · simp only [↓reduceIte, Function.update_self, Bool.not_false]
          have htc : c = 0 ∨ c = i.val := of_decide_eq_true hturn
          simp only [c, hrt, Bool.false_eq_true, ↓reduceIte] at htc ⊢
          omega
        · simp only [↓reduceIte, Function.update_self, Bool.not_true,
            Bool.false_eq_true]
          have htc : c = 0 ∨ c = i.val := of_decide_eq_true hturn
          simp only [c, hrt, ↓reduceIte] at htc hdj ⊢
          omega
      · have hrt_eq : (if turn then Function.update s.state.right i (!s.state.right i) else s.state.right) j =
            s.state.right j := by
          split_ifs <;> simp [hji]
        rw [hrt_eq, Function.update_of_ne hji]
        exact hs.dir_ok j hj
    set reset := Function.update s.state.focus (top n) (top n)
    have hreset_le : ∀ k, reset k ≤ k := by
      intro k
      by_cases hk : k = top n
      · subst hk; simp [reset]
      · simp [reset, hk, hs.focus_le k]
    have hreset_idem : ∀ k, reset (reset k) = reset k := by
      intro k
      by_cases hk : k = top n
      · subst hk; simp [reset]
      · have hfk : s.state.focus k ≠ top n := fun heq =>
          hk (le_antisymm (Fin.le_last k) (heq ▸ hs.focus_le k))
        simp [reset, hk, hfk, hs.focus_idem k]
    have hreset_disj : ∀ k m, reset k < m → m < k → reset m = m := by
      intro k m h1 h2
      have hk : k ≠ top n := by
        intro heq; subst heq; simp [reset] at h1; exact not_lt.mpr (Fin.le_last m) h1
      have hm : m ≠ top n := ne_of_lt (lt_of_lt_of_le h2 (Fin.le_last k))
      simp only [reset, Function.update_of_ne hk, Function.update_of_ne hm] at h1 ⊢
      exact hs.focus_disj k m h1 h2
    have hnot_in_other : ∀ k, k ≠ top n → ¬ (s.state.focus k < i ∧ i ≤ k) := by
      intro k hk ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · have hfi : s.state.focus i = i := hs.focus_idem (top n)
        rw [hfi] at h1
        exact lt_irrefl i h1
      · have hfk : s.state.focus k = k := hs.focus_disj (top n) k hlt (lt_of_le_of_ne (Fin.le_last k) hk)
        rw [hfk] at h1
        exact not_lt.mpr (le_of_lt hlt) h1
    have hprev_lt : prev i < i := by
      show i.val - 1 < i.val
      have : 0 < i.val := hi_pos
      omega
    have hprev_ne_top : prev i ≠ top n := ne_of_lt (lt_of_lt_of_le hprev_lt (Fin.le_last i))
    have hlt_i_iff : ∀ m : Cell n, m < i ↔ m ≤ prev i := by
      intro m
      show m.val < i.val ↔ m.val ≤ i.val - 1
      have : 0 < i.val := hi_pos
      omega
    refine ⟨hcount', hdir', ?_, ?_, ?_, ?_⟩
    · intro k
      simp only [finish]
      split_ifs with ht
      · by_cases hkp : k = prev i
        · subst hkp; simp
        · by_cases hki : k = i
          · subst hki
            simp only [Function.update_of_ne hkp, Function.update_self]
            exact le_of_lt (lt_of_le_of_lt (hs.focus_le (prev i)) hprev_lt)
          · simp only [Function.update_of_ne hkp, Function.update_of_ne hki]
            exact hreset_le k
      · exact hreset_le k
    · intro k
      simp only [finish]
      split_ifs with ht
      · set f' := Function.update (Function.update reset i (s.state.focus (prev i))) (prev i) (prev i)
        have hf'p : f' (prev i) = prev i := by simp [f']
        have hf'i : f' i = s.state.focus (prev i) := by
          simp [f', ne_of_gt hprev_lt]
        have hf0_fix : f' (s.state.focus (prev i)) = s.state.focus (prev i) := by
          set f0 := s.state.focus (prev i)
          by_cases h0p : f0 = prev i
          · rw [h0p, hf'p]
          · have h0lt : f0 < prev i := lt_of_le_of_ne (hs.focus_le (prev i)) h0p
            have h0i : f0 ≠ i := ne_of_lt (lt_trans h0lt hprev_lt)
            have h0top : f0 ≠ top n := ne_of_lt (lt_of_lt_of_le (lt_trans h0lt hprev_lt) (Fin.le_last i))
            simp only [f', Function.update_of_ne h0p, Function.update_of_ne h0i, reset,
              Function.update_of_ne h0top]
            exact hs.focus_idem (prev i)
        by_cases hkp : k = prev i
        · rw [hkp, hf'p, hf'p]
        · by_cases hki : k = i
          · rw [hki, hf'i, hf0_fix]
          · have hfk : f' k = reset k := by simp [f', hkp, hki]
            rw [hfk]
            by_cases hkt : k = top n
            · subst hkt
              have : reset (top n) = top n := by simp [reset]
              rw [this]
              simp [f', hkp, hki, reset]
            · have hfk_eq : reset k = s.state.focus k := by simp [reset, hkt]
              rw [hfk_eq]
              by_cases hfkp : s.state.focus k = prev i
              · rw [hfkp, hf'p]
              · have hfki : s.state.focus k ≠ i := by
                  intro heq
                  have hk_ge : i ≤ k := heq ▸ hs.focus_le k
                  have hlt : i < k := lt_of_le_of_ne hk_ge (Ne.symm hki)
                  have := hs.focus_disj (top n) k hlt (lt_of_le_of_ne (Fin.le_last k) hkt)
                  exact ne_of_lt hlt (heq.symm.trans this)
                simp only [f', Function.update_of_ne hfkp, Function.update_of_ne hfki]
                rw [← hfk_eq, hreset_idem k, hfk_eq]
      · exact hreset_idem k
    · intro k m h1 h2
      simp only [finish] at h1 ⊢
      split_ifs with ht
      · simp only [ht, ↓reduceIte] at h1
        set f' := Function.update (Function.update reset i (s.state.focus (prev i))) (prev i) (prev i)
        by_cases hkp : k = prev i
        · subst hkp
          simp only [f', Function.update_self] at h1
          exact (lt_asymm h1 h2).elim
        · by_cases hki : k = i
          · subst hki
            simp only [f', Function.update_of_ne hkp, Function.update_self] at h1
            have hmp : m ≤ prev i := (hlt_i_iff m).mp h2
            rcases eq_or_lt_of_le hmp with rfl | hmlt
            · simp [f']
            · have hmp' : m ≠ prev i := ne_of_lt hmlt
              have hmi : m ≠ i := ne_of_lt h2
              have hmt : m ≠ top n := ne_of_lt (lt_of_lt_of_le h2 (Fin.le_last i))
              simp only [f', Function.update_of_ne hmp', Function.update_of_ne hmi, reset,
                Function.update_of_ne hmt]
              exact hs.focus_disj (prev i) m h1 hmlt
          · simp only [f', Function.update_of_ne hkp, Function.update_of_ne hki] at h1
            have hkt : k ≠ top n := by
              intro heq; subst heq; simp [reset] at h1; exact not_lt.mpr (Fin.le_last m) h1
            simp only [reset, Function.update_of_ne hkt] at h1
            have hmi : m ≠ i := fun heq => hnot_in_other k hkt ⟨heq ▸ h1, heq ▸ le_of_lt h2⟩
            by_cases hmp : m = prev i
            · subst hmp; simp [f']
            · have hmt : m ≠ top n := ne_of_lt (lt_of_lt_of_le h2 (Fin.le_last k))
              simp only [f', Function.update_of_ne hmp, Function.update_of_ne hmi, reset,
                Function.update_of_ne hmt]
              exact hs.focus_disj k m h1 h2
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1
        exact hreset_disj k m h1 h2
    · intro k m h1 h2
      dsimp only at h1 ⊢
      simp only [finish] at h1
      split_ifs at h1 with ht
      · by_cases hmi : m = i
        · subst hmi
          simp only [Function.update_self]
          exact of_decide_eq_true ht
        · rw [Function.update_of_ne hmi]
          by_cases hkp : k = prev i
          · subst hkp
            simp only [Function.update_self] at h1
            exact (not_lt.mpr h2 h1).elim
          · by_cases hki : k = i
            · subst hki
              simp only [Function.update_of_ne hkp, Function.update_self] at h1
              have hmp : m ≤ prev i := (hlt_i_iff m).mp (lt_of_le_of_ne h2 hmi)
              exact hs.focus_end (prev i) m h1 hmp
            · simp only [Function.update_of_ne hkp, Function.update_of_ne hki] at h1
              have hkt : k ≠ top n := by
                intro heq; subst heq; simp at h1; exact not_lt.mpr (Fin.le_last m) h1
              simp only [Function.update_of_ne hkt] at h1
              exact hs.focus_end k m h1 h2
      · have hkt : k ≠ top n := by
          intro heq; subst heq; simp at h1; exact not_lt.mpr (Fin.le_last m) h1
        simp only [Function.update_of_ne hkt] at h1
        have hmi : m ≠ i := fun heq => hnot_in_other k hkt ⟨heq ▸ h1, heq ▸ h2⟩
        rw [Function.update_of_ne hmi]
        exact hs.focus_end k m h1 h2

lemma inv_atStep (n : ℕ) (k : ℕ) :
    ∀ s, atStep referenceStep (countedStart n) k = some s → Inv s := by
  induction k with
  | zero =>
    intro s hs
    simp only [atStep, Option.some.injEq] at hs
    subst hs
    exact inv_start n
  | succ k ih =>
    intro s hs
    simp only [atStep] at hs
    cases hprev : atStep referenceStep (countedStart n) k with
    | none => simp [hprev] at hs
    | some t =>
      simp only [hprev, Option.bind_some] at hs
      exact (inv_step t (ih t hprev)).2 s hs

lemma atStep_step_eq (n : ℕ) (k : ℕ) :
    atStep step (start n) k = (atStep referenceStep (countedStart n) k).map (fun s => s.state) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [atStep, ih]
    cases hprev : atStep referenceStep (countedStart n) k with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.bind_some]
      exact (inv_step t (inv_atStep n k t hprev)).1

end OMA.P_mo_306926

theorem OMA.solution : type_of% @OMA.S_mo_306926.main := by
  refine ⟨fun n _ k => ?_, OMA.P_mo_306926.arrayRun_cost⟩
  rw [OMA.P_mo_306926.atStep_arrayStep_encode, OMA.P_mo_306926.atStep_step_eq, Option.map_map]
  rfl
