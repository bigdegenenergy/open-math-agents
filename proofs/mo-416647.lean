import OMAStatements.S_mo_416647

open OMA.S_mo_416647

namespace OMA.P_mo_416647

open Classical

lemma card_word (t : ℕ) : Fintype.card (Word t) = (2 * t) ^ t := by
  simp [Word]

lemma card_vertex (t : ℕ) : Fintype.card (Vertex t) = 2 ^ t := by
  simp [Vertex]

lemma card_box (t : ℕ) : Fintype.card (Box t) = 2 ^ (2 * t ^ 2) := by
  simp [Box, Fintype.card_finset, ← pow_mul]
  ring_nf

lemma card_wordBox {t : ℕ} (B : Box t) :
    (wordBox B).card = ∏ i : Fin t, (B i).card := by
  classical
  have h : wordBox B = Fintype.piFinset B := by
    ext w
    simp [wordBox, InBox]
  rw [h, Fintype.card_piFinset]

lemma bernoulli_word (t : ℕ) (ht : 2 ≤ t) :
    ((2 * t : ℕ) : ℝ) ^ t ≤ 2 * ((2 * t - 1 : ℕ) : ℝ) ^ t := by
  have ht0 : (0 : ℝ) < (2 * t : ℕ) := by positivity
  have h1 : (-2 : ℝ) ≤ -(1 / ((2 * t : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ (2 * t : ℕ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * t)
    have : (1 : ℝ) / ((2 * t : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ this ht0.le
    linarith
  have hbern := one_add_mul_le_pow h1 t
  have hcast : ((2 * t - 1 : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)]
    simp
  have hdiv : (1 : ℝ) + -(1 / ((2 * t : ℕ) : ℝ)) =
      ((2 * t - 1 : ℕ) : ℝ) / ((2 * t : ℕ) : ℝ) := by
    rw [hcast]
    field_simp
    ring
  have hmul : (1 : ℝ) + (t : ℝ) * -(1 / ((2 * t : ℕ) : ℝ)) = 1 / 2 := by
    have htne : (t : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hmul, hdiv, div_pow] at hbern
  have hpow : (0 : ℝ) < ((2 * t : ℕ) : ℝ) ^ t := pow_pos ht0 t
  rw [le_div_iff₀ hpow] at hbern
  linarith

lemma card_adj_pair {t : ℕ} (ht : 2 ≤ t) {v w : Vertex t} (hvw : v ≠ w) :
    (Finset.univ.filter (fun a : Vertex t → Word t => adj a v w)).card * Fintype.card (Word t) =
      Fintype.card (Vertex t → Word t) * (2 * t - 1) ^ t := by
  classical
  have hsplit :
      (Finset.univ.filter (fun a : Vertex t → Word t => adj a v w)).card =
        ∑ x : Word t,
          (Finset.univ.filter (fun a : Vertex t → Word t => a v = x ∧ adj a v w)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hxy (ha.1.symm.trans hb.1)
  have hterm : ∀ x : Word t,
      (Finset.univ.filter (fun a : Vertex t → Word t => a v = x ∧ adj a v w)).card *
          Fintype.card (Word t) ^ 2 =
        Fintype.card (Vertex t → Word t) * (2 * t - 1) ^ t := by
    intro x
    let S : Vertex t → Finset (Word t) := fun u =>
      if u = v then {x}
      else if u = w then Fintype.piFinset (fun i => Finset.univ.erase (x i))
      else Finset.univ
    have heq : Finset.univ.filter (fun a : Vertex t → Word t => a v = x ∧ adj a v w) =
        Fintype.piFinset S := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
      constructor
      · rintro ⟨hav, hadj⟩ u
        split_ifs with huv huw
        · subst huv; simp [hav]
        · subst huw
          rw [Fintype.mem_piFinset]
          intro i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rw [← hav]
          exact (hadj i).symm
        · exact Finset.mem_univ _
      · intro h
        have hv := h v
        simp only [ite_true, Finset.mem_singleton] at hv
        have hw := h w
        simp only [hvw.symm, ite_false, ite_true, Fintype.mem_piFinset] at hw
        refine ⟨hv, fun i => ?_⟩
        have hwi := hw i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hwi
        rw [hv]
        exact hwi.symm
    rw [heq, Fintype.card_piFinset]
    have hprod_split :
        (∏ u : Vertex t, (S u).card) * Fintype.card (Word t) ^ 2 =
          ∏ u : Vertex t, (if u = v then Fintype.card (Word t)
            else if u = w then Fintype.card (Word t) * (2 * t - 1) ^ t
            else Fintype.card (Word t)) := by
      have hcard_w : (S w).card = (2 * t - 1) ^ t := by
        simp only [S, hvw.symm, ite_false, ite_true, Fintype.card_piFinset]
        have : ∀ i : Fin t, (Finset.univ.erase (x i)).card = 2 * t - 1 := by
          intro i
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp [this]
      have hcard_v : (S v).card = 1 := by simp [S]
      have h1 : ∏ u : Vertex t, (S u).card =
          (S v).card * ((S w).card * ∏ u ∈ (Finset.univ.erase v).erase w, (S u).card) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ.erase v) _ (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)]
      have h2 : ∏ u : Vertex t, (if u = v then Fintype.card (Word t)
            else if u = w then Fintype.card (Word t) * (2 * t - 1) ^ t
            else Fintype.card (Word t)) =
          Fintype.card (Word t) * ((Fintype.card (Word t) * (2 * t - 1) ^ t) *
            ∏ u ∈ (Finset.univ.erase v).erase w, Fintype.card (Word t)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        simp only [ite_true]
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ.erase v) _ (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩)]
        simp only [hvw.symm, ite_false, ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro u hu
        have huw : u ≠ w := (Finset.mem_erase.mp hu).1
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp [huv, huw]
      have h3 : ∏ u ∈ (Finset.univ.erase v).erase w, (S u).card =
          ∏ u ∈ (Finset.univ.erase v).erase w, Fintype.card (Word t) := by
        apply Finset.prod_congr rfl
        intro u hu
        have huw : u ≠ w := (Finset.mem_erase.mp hu).1
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp [S, huv, huw]
      rw [h1, h2, h3, hcard_v, hcard_w]
      ring
    have hprod_rhs :
        ∏ u : Vertex t, (if u = v then Fintype.card (Word t)
            else if u = w then Fintype.card (Word t) * (2 * t - 1) ^ t
            else Fintype.card (Word t)) =
          Fintype.card (Vertex t → Word t) * (2 * t - 1) ^ t := by
      have hfactor : ∀ u : Vertex t,
          (if u = v then Fintype.card (Word t)
            else if u = w then Fintype.card (Word t) * (2 * t - 1) ^ t
            else Fintype.card (Word t)) =
          Fintype.card (Word t) * (if u = w then (2 * t - 1) ^ t else 1) := by
        intro u
        split_ifs with huv huw <;> simp_all
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
      simp
    rw [hprod_split, hprod_rhs]
  have hsum :
      (Finset.univ.filter (fun a : Vertex t → Word t => adj a v w)).card *
          Fintype.card (Word t) ^ 2 =
        Fintype.card (Word t) * (Fintype.card (Vertex t → Word t) * (2 * t - 1) ^ t) := by
    rw [hsplit, Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hWpos : 0 < Fintype.card (Word t) := by
    rw [card_word]
    positivity
  have hsum' :
      (Finset.univ.filter (fun a : Vertex t → Word t => adj a v w)).card *
          Fintype.card (Word t) * Fintype.card (Word t) =
        (Fintype.card (Vertex t → Word t) * (2 * t - 1) ^ t) * Fintype.card (Word t) := by
    linarith [sq (Fintype.card (Word t))]
  exact Nat.eq_of_mul_eq_mul_right hWpos hsum'

lemma sum_edges_ge {t : ℕ} (ht : 2 ≤ t) :
    (3 / 8 : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ 2 * (Fintype.card (Vertex t → Word t) : ℝ) ≤
      ∑ a : Vertex t → Word t, (edges (adj a) Finset.univ Finset.univ : ℝ) := by
  classical
  have hswap :
      ∑ a : Vertex t → Word t, edges (adj a) Finset.univ Finset.univ =
        ∑ vw : Vertex t × Vertex t,
          (Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card := by
    simp only [edges, Finset.card_filter, Finset.univ_product_univ]
    rw [Finset.sum_comm]
  have hcast :
      (∑ a : Vertex t → Word t, (edges (adj a) Finset.univ Finset.univ : ℝ)) =
        ∑ vw : Vertex t × Vertex t,
          ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) := by
    exact_mod_cast hswap
  rw [hcast]
  have hpair : ∀ vw : Vertex t × Vertex t, vw.1 ≠ vw.2 →
      (Fintype.card (Vertex t → Word t) : ℝ) / 2 ≤
        ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) := by
    intro vw hne
    have hcard := card_adj_pair ht hne
    have hcardR :
        ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) *
            ((2 * t : ℕ) : ℝ) ^ t =
          (Fintype.card (Vertex t → Word t) : ℝ) * ((2 * t - 1 : ℕ) : ℝ) ^ t := by
      have hW : (Fintype.card (Word t) : ℝ) = ((2 * t : ℕ) : ℝ) ^ t := by
        exact_mod_cast card_word t
      rw [← hW]
      exact_mod_cast hcard
    have hbern := bernoulli_word t ht
    have hWpos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) ^ t := by positivity
    nlinarith
  let offDiag : Finset (Vertex t × Vertex t) := Finset.univ.filter (fun vw => vw.1 ≠ vw.2)
  have hsub :
      ∑ vw ∈ offDiag, ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) ≤
        ∑ vw : Vertex t × Vertex t,
          ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro vw
    positivity
  have hoff_ge :
      (offDiag.card : ℝ) * ((Fintype.card (Vertex t → Word t) : ℝ) / 2) ≤
        ∑ vw ∈ offDiag,
          ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) := by
    calc (offDiag.card : ℝ) * ((Fintype.card (Vertex t → Word t) : ℝ) / 2)
        = ∑ _vw ∈ offDiag, (Fintype.card (Vertex t → Word t) : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ vw ∈ offDiag,
            ((Finset.univ.filter (fun a : Vertex t → Word t => adj a vw.1 vw.2)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro vw hvw
          exact hpair vw (Finset.mem_filter.mp hvw).2
  have hoff_card : offDiag.card = 2 ^ t * (2 ^ t - 1) := by
    have hcompl : (Finset.univ.filter (fun vw : Vertex t × Vertex t => vw.1 = vw.2)).card = 2 ^ t := by
      have : Finset.univ.filter (fun vw : Vertex t × Vertex t => vw.1 = vw.2) =
          Finset.univ.image (fun v : Vertex t => (v, v)) := by
        ext ⟨v, w⟩
        simp [eq_comm]
      rw [this, Finset.card_image_of_injective]
      · simp [card_vertex]
      · intro x y hxy
        exact (Prod.mk.inj hxy).1
    have htot : (Finset.univ.filter (fun vw : Vertex t × Vertex t => vw.1 = vw.2)).card +
        (Finset.univ.filter (fun vw : Vertex t × Vertex t => ¬ vw.1 = vw.2)).card =
        (Finset.univ : Finset (Vertex t × Vertex t)).card := by
      simpa using Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Vertex t × Vertex t)) (fun vw => vw.1 = vw.2) (fun _ => (1 : ℕ))
    have huniv : (Finset.univ : Finset (Vertex t × Vertex t)).card = 2 ^ t * 2 ^ t := by
      simp [card_vertex]
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    have hmul : 2 ^ t * (2 ^ t - 1) + 2 ^ t = 2 ^ t * 2 ^ t := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_self (2 ^ t))
    change (Finset.univ.filter (fun vw : Vertex t × Vertex t => ¬ vw.1 = vw.2)).card = _
    omega
  have hN4 : (4 : ℝ) ≤ (2 ^ t : ℕ) := by
    have : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    exact_mod_cast this
  have hoff_ge_R : (3 / 4 : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ 2 ≤ (offDiag.card : ℝ) := by
    rw [hoff_card, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow t 2 (by norm_num))]
    push_cast at hN4 ⊢
    nlinarith
  have hOm0 : (0 : ℝ) ≤ (Fintype.card (Vertex t → Word t) : ℝ) := by positivity
  nlinarith

lemma card_not_dense_le {t : ℕ} (ht : 2 ≤ t) :
    ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ OMA.S_mo_416647.Dense a)).card : ℝ) ≤
      (5 / 7 : ℝ) * (Fintype.card (Vertex t → Word t) : ℝ) := by
  classical
  let bad := Finset.univ.filter (fun a : Vertex t → Word t => ¬ OMA.S_mo_416647.Dense a)
  let good := Finset.univ.filter (fun a : Vertex t → Word t => OMA.S_mo_416647.Dense a)
  have hsplit :
      ∑ a : Vertex t → Word t, (edges (adj a) Finset.univ Finset.univ : ℝ) =
        (∑ a ∈ bad, (edges (adj a) Finset.univ Finset.univ : ℝ)) +
          ∑ a ∈ good, (edges (adj a) Finset.univ Finset.univ : ℝ) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => OMA.S_mo_416647.Dense a) _).symm
  have hbad :
      ∑ a ∈ bad, (edges (adj a) Finset.univ Finset.univ : ℝ) ≤
        (bad.card : ℝ) * (((2 ^ t : ℕ) : ℝ) ^ 2 / 8) := by
    calc ∑ a ∈ bad, (edges (adj a) Finset.univ Finset.univ : ℝ)
        ≤ ∑ _a ∈ bad, (((2 ^ t : ℕ) : ℝ) ^ 2 / 8) := by
          apply Finset.sum_le_sum
          intro a ha
          have hnd : ¬ OMA.S_mo_416647.Dense a := (Finset.mem_filter.mp ha).2
          simp only [OMA.S_mo_416647.Dense, not_le] at hnd
          have hndR : (8 : ℝ) * (edges (adj a) Finset.univ Finset.univ : ℝ) <
              ((2 ^ t : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hnd
          linarith
      _ = (bad.card : ℝ) * (((2 ^ t : ℕ) : ℝ) ^ 2 / 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hgood :
      ∑ a ∈ good, (edges (adj a) Finset.univ Finset.univ : ℝ) ≤
        (good.card : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ 2 := by
    calc ∑ a ∈ good, (edges (adj a) Finset.univ Finset.univ : ℝ)
        ≤ ∑ _a ∈ good, ((2 ^ t : ℕ) : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          have hle : edges (adj a) Finset.univ Finset.univ ≤ (2 ^ t) ^ 2 := by
            calc edges (adj a) Finset.univ Finset.univ
                ≤ ((Finset.univ : Finset (Vertex t)) ×ˢ (Finset.univ : Finset (Vertex t))).card :=
                  Finset.card_filter_le _ _
              _ = (2 ^ t) ^ 2 := by simp [card_vertex, sq]
          exact_mod_cast hle
      _ = (good.card : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcards : (bad.card : ℝ) + (good.card : ℝ) = (Fintype.card (Vertex t → Word t) : ℝ) := by
    have hthis0 : good.card + bad.card = Fintype.card (Vertex t → Word t) := by
      have h := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Vertex t → Word t)) (fun a => OMA.S_mo_416647.Dense a) (fun _ => (1 : ℕ))
      simpa [good, bad] using h
    have hthis : (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card (Vertex t → Word t) : ℝ) := by
      exact_mod_cast hthis0
    linarith
  have hge := sum_edges_ge ht
  have hN2pos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

lemma sum_two_pow_occupied {t : ℕ} (B : Box t) :
    ∑ a : Vertex t → Word t, (2 : ℕ) ^ (occupied a B).card =
      (Fintype.card (Word t) + (wordBox B).card) ^ (2 ^ t) := by
  classical
  have hterm : ∀ a : Vertex t → Word t,
      (2 : ℕ) ^ (occupied a B).card =
        ∏ v : Vertex t, (if InBox B (a v) then (2 : ℕ) else 1) := by
    intro a
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_v : Vertex t) (w : Word t) => if InBox B w then (2 : ℕ) else 1)]
  have hinner :
      ∑ w : Word t, (if InBox B w then (2 : ℕ) else 1) =
        Fintype.card (Word t) + (wordBox B).card := by
    have : ∀ w : Word t, (if InBox B w then (2 : ℕ) else 1) =
        1 + (if InBox B w then (1 : ℕ) else 0) := by
      intro w
      split_ifs <;> omega
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    congr 1
    rw [wordBox, Finset.card_filter]
  rw [Finset.prod_const, hinner, Finset.card_univ, card_vertex]

lemma card_bad_box_le {t : ℕ} (ht : 2 ≤ t) (B : Box t)
    (hB : (wordBox B).card * 2 ^ t ≤ Fintype.card (Word t)) :
    ((Finset.univ.filter (fun a : Vertex t → Word t => cutoff t ≤ (occupied a B).card)).card : ℝ) *
        (2 : ℝ) ^ (cutoff t) ≤
      3 * (Fintype.card (Vertex t → Word t) : ℝ) := by
  classical
  let S := Finset.univ.filter (fun a : Vertex t → Word t => cutoff t ≤ (occupied a B).card)
  have hmarkov : S.card * 2 ^ cutoff t ≤ ∑ a : Vertex t → Word t, (2 : ℕ) ^ (occupied a B).card := by
    calc S.card * 2 ^ cutoff t
        = ∑ _a ∈ S, 2 ^ cutoff t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S, 2 ^ (occupied a B).card := by
          apply Finset.sum_le_sum
          intro a ha
          exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : Vertex t → Word t, 2 ^ (occupied a B).card := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro a
          exact Nat.zero_le _
  rw [sum_two_pow_occupied] at hmarkov
  have hmarkovR :
      (S.card : ℝ) * (2 : ℝ) ^ (cutoff t) ≤
        ((Fintype.card (Word t) : ℝ) + ((wordBox B).card : ℝ)) ^ (2 ^ t) := by
    exact_mod_cast hmarkov
  have hWpos : (0 : ℝ) < (Fintype.card (Word t) : ℝ) := by
    rw [card_word]
    positivity
  have hNpos : (0 : ℝ) < (2 ^ t : ℕ) := by positivity
  have hq : ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ) ≤ 1 / ((2 ^ t : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hWpos hNpos]
    have hBR : ((wordBox B).card : ℝ) * ((2 ^ t : ℕ) : ℝ) ≤ (Fintype.card (Word t) : ℝ) := by
      exact_mod_cast hB
    linarith
  have hexp :
      ((Fintype.card (Word t) : ℝ) + ((wordBox B).card : ℝ)) ^ (2 ^ t) ≤
        3 * (Fintype.card (Vertex t → Word t) : ℝ) := by
    have hrew : (Fintype.card (Word t) : ℝ) + ((wordBox B).card : ℝ) =
        (Fintype.card (Word t) : ℝ) * (1 + ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ)) := by
      field_simp
    rw [hrew, mul_pow]
    have hpow_le : (1 + ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ)) ^ (2 ^ t) ≤
        Real.exp 1 := by
      have h1 : 1 + ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ) ≤
          Real.exp (1 / ((2 ^ t : ℕ) : ℝ)) := by
        calc 1 + ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ)
            ≤ 1 + 1 / ((2 ^ t : ℕ) : ℝ) := by linarith
          _ = 1 / ((2 ^ t : ℕ) : ℝ) + 1 := by ring
          _ ≤ Real.exp (1 / ((2 ^ t : ℕ) : ℝ)) := Real.add_one_le_exp _
      have h0 : 0 ≤ 1 + ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ) := by positivity
      calc (1 + ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ)) ^ (2 ^ t)
          ≤ (Real.exp (1 / ((2 ^ t : ℕ) : ℝ))) ^ (2 ^ t) := pow_le_pow_left₀ h0 h1 _
        _ = Real.exp (((2 ^ t : ℕ) : ℝ) * (1 / ((2 ^ t : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by
            congr 1
            field_simp
    have hlt3 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_one_lt_d9]
    have hOm : (Fintype.card (Word t) : ℝ) ^ (2 ^ t) =
        (Fintype.card (Vertex t → Word t) : ℝ) := by
      have hnat : Fintype.card (Word t) ^ (2 ^ t) = Fintype.card (Vertex t → Word t) := by
        symm
        rw [Fintype.card_fun, card_vertex]
      exact_mod_cast hnat
    rw [hOm]
    have hOm0 : (0 : ℝ) ≤ (Fintype.card (Vertex t → Word t) : ℝ) := by positivity
    nlinarith
  linarith

lemma card_not_sparse_le {t : ℕ} (ht : 2 ≤ t) :
    ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card : ℝ) ≤
      (3 / 64 : ℝ) * (Fintype.card (Vertex t → Word t) : ℝ) := by
  classical
  let smallBoxes : Finset (Box t) :=
    Finset.univ.filter (fun B : Box t => (wordBox B).card * 2 ^ t ≤ Fintype.card (Word t))
  have hsub :
      Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a) ⊆
        smallBoxes.biUnion
          (fun B => Finset.univ.filter (fun a : Vertex t → Word t => cutoff t ≤ (occupied a B).card)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sparse, not_forall, not_lt] at ha
    rcases ha with ⟨B, hB, hocc⟩
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hocc⟩⟩
  have hcard_le :
      (Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card ≤
        ∑ B ∈ smallBoxes,
          (Finset.univ.filter (fun a : Vertex t → Word t => cutoff t ≤ (occupied a B).card)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard_leR :
      ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card : ℝ) *
          (2 : ℝ) ^ (cutoff t) ≤
        ∑ B ∈ smallBoxes,
          ((Finset.univ.filter (fun a : Vertex t → Word t => cutoff t ≤ (occupied a B).card)).card : ℝ) *
            (2 : ℝ) ^ (cutoff t) := by
    rw [← Finset.sum_mul]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (cutoff t) := by positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hpos
  have hsum_le :
      ∑ B ∈ smallBoxes,
          ((Finset.univ.filter (fun a : Vertex t → Word t => cutoff t ≤ (occupied a B).card)).card : ℝ) *
            (2 : ℝ) ^ (cutoff t) ≤
        (smallBoxes.card : ℝ) * (3 * (Fintype.card (Vertex t → Word t) : ℝ)) := by
    calc _ ≤ ∑ _B ∈ smallBoxes, (3 * (Fintype.card (Vertex t → Word t) : ℝ)) := by
            apply Finset.sum_le_sum
            intro B hB
            exact card_bad_box_le ht B (Finset.mem_filter.mp hB).2
      _ = (smallBoxes.card : ℝ) * (3 * (Fintype.card (Vertex t → Word t) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hsmall_le : (smallBoxes.card : ℝ) ≤ (2 : ℝ) ^ (2 * t ^ 2) := by
    have : smallBoxes.card ≤ Fintype.card (Box t) := Finset.card_le_univ _
    rw [card_box] at this
    exact_mod_cast this
  have hpow_split : (2 : ℝ) ^ (cutoff t) = (2 : ℝ) ^ (2 * t ^ 2) * (2 : ℝ) ^ (2 * t ^ 2) * 64 := by
    have : cutoff t = 2 * t ^ 2 + 2 * t ^ 2 + 6 := by
      simp [cutoff]
      ring
    rw [this, pow_add, pow_add]
    norm_num
  have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t ^ 2) := one_le_pow₀ (by norm_num)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * t ^ 2) := by positivity
  have hOm0 : (0 : ℝ) ≤ (Fintype.card (Vertex t → Word t) : ℝ) := by positivity
  have h1 :
      ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card : ℝ) *
          ((2 : ℝ) ^ (2 * t ^ 2) * (2 : ℝ) ^ (2 * t ^ 2) * 64) ≤
        (2 : ℝ) ^ (2 * t ^ 2) * (3 * (Fintype.card (Vertex t → Word t) : ℝ)) := by
    rw [← hpow_split]
    exact hcard_leR.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hsmall_le (by positivity)))
  have h2 :
      ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card : ℝ) *
          ((2 : ℝ) ^ (2 * t ^ 2) * 64) ≤
        3 * (Fintype.card (Vertex t → Word t) : ℝ) := by
    nlinarith
  have h3 :
      ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card : ℝ) * 64 ≤
        3 * (Fintype.card (Vertex t → Word t) : ℝ) := by
    have hcard0 : (0 : ℝ) ≤
        ((Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)).card : ℝ) := by positivity
    nlinarith
  linarith

lemma exists_dense_sparse {t : ℕ} (ht : 2 ≤ t) :
    ∃ a : Vertex t → Word t, OMA.S_mo_416647.Dense a ∧ Sparse a := by
  classical
  let badD := Finset.univ.filter (fun a : Vertex t → Word t => ¬ OMA.S_mo_416647.Dense a)
  let badS := Finset.univ.filter (fun a : Vertex t → Word t => ¬ Sparse a)
  have hOm_pos : (0 : ℝ) < (Fintype.card (Vertex t → Word t) : ℝ) := by
    rw [Fintype.card_fun, card_word, card_vertex]
    positivity
  have hltR : ((badD ∪ badS).card : ℝ) < (Fintype.card (Vertex t → Word t) : ℝ) := by
    have hunion : ((badD ∪ badS).card : ℝ) ≤ (badD.card : ℝ) + (badS.card : ℝ) := by
      exact_mod_cast Finset.card_union_le badD badS
    have hD := card_not_dense_le ht
    have hS := card_not_sparse_le ht
    linarith
  have hlt : (badD ∪ badS).card < (Finset.univ : Finset (Vertex t → Word t)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hltR
  have hne : (Finset.univ \ (badD ∪ badS)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Vertex t → Word t)) ⊆ badD ∪ badS :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
  rcases hne with ⟨a, ha⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_filter, not_or, not_not, badD, badS] at ha
  exact ⟨a, ha⟩

lemma heavy_box_prod_gt {t : ℕ} (ht : 2 ≤ t) {a : Vertex t → Word t} (hS : Sparse a)
    (A : Finset (Vertex t)) (hA : 2 * cutoff t ≤ A.card) :
    t ^ t <
      ∏ i : Fin t,
        (Finset.univ.filter (fun c : Fin (2 * t) =>
          A.card ≤ 4 * t ^ 2 * (A.filter (fun v => a v i = c)).card)).card := by
  classical
  let B : Box t := fun i =>
    Finset.univ.filter (fun c : Fin (2 * t) =>
      A.card ≤ 4 * t ^ 2 * (A.filter (fun v => a v i = c)).card)
  have hmiss :
      4 * t ^ 2 * (A.filter (fun v => ¬ InBox B (a v))).card ≤ 2 * t ^ 2 * A.card := by
    have hsub :
        A.filter (fun v => ¬ InBox B (a v)) ⊆
          Finset.univ.biUnion (fun i : Fin t =>
            (Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i)).biUnion
              (fun c => A.filter (fun v => a v i = c))) := by
      intro v hv
      simp only [Finset.mem_filter, InBox, not_forall] at hv
      rcases hv with ⟨hvA, i, hi⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨a v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hvA, rfl⟩
    have hle1 :
        (A.filter (fun v => ¬ InBox B (a v))).card ≤
          ∑ i : Fin t, ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i),
            (A.filter (fun v => a v i = c)).card := by
      calc (A.filter (fun v => ¬ InBox B (a v))).card
          ≤ (Finset.univ.biUnion (fun i : Fin t =>
              (Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i)).biUnion
                (fun c => A.filter (fun v => a v i = c)))).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin t, ((Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i)).biUnion
              (fun c => A.filter (fun v => a v i = c))).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin t, ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i),
              (A.filter (fun v => a v i = c)).card := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.card_biUnion_le
    calc 4 * t ^ 2 * (A.filter (fun v => ¬ InBox B (a v))).card
        ≤ 4 * t ^ 2 * ∑ i : Fin t, ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i),
            (A.filter (fun v => a v i = c)).card := Nat.mul_le_mul_left _ hle1
      _ = ∑ i : Fin t, ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i),
            4 * t ^ 2 * (A.filter (fun v => a v i = c)).card := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin t, ∑ _c ∈ Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i), A.card := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro c hc
          have hc' : c ∉ B i := (Finset.mem_filter.mp hc).2
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc'
          exact le_of_lt hc'
      _ ≤ ∑ _i : Fin t, (2 * t) * A.card := by
          apply Finset.sum_le_sum
          intro i _
          rw [Finset.sum_const, smul_eq_mul]
          apply Nat.mul_le_mul_right
          calc (Finset.univ.filter (fun c : Fin (2 * t) => c ∉ B i)).card
              ≤ (Finset.univ : Finset (Fin (2 * t))).card := Finset.card_filter_le _ _
            _ = 2 * t := by simp
      _ = 2 * t ^ 2 * A.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hmiss2 : 2 * (A.filter (fun v => ¬ InBox B (a v))).card ≤ A.card := by
    have ht2 : 0 < 2 * t ^ 2 := by positivity
    have hmul : (2 * t ^ 2) * (2 * (A.filter (fun v => ¬ InBox B (a v))).card) ≤
        (2 * t ^ 2) * A.card := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul ht2
  have hhit : A.card ≤ 2 * (A.filter (fun v => InBox B (a v))).card := by
    have hsum : (A.filter (fun v => InBox B (a v))).card +
        (A.filter (fun v => ¬ InBox B (a v))).card = A.card := by
      simpa using Finset.sum_filter_add_sum_filter_not A (fun v => InBox B (a v)) (fun _ => (1 : ℕ))
    omega
  have hocc_ge : cutoff t ≤ (occupied a B).card := by
    have hsub : A.filter (fun v => InBox B (a v)) ⊆ occupied a B := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩
    have hle := Finset.card_le_card hsub
    omega
  have hbig : Fintype.card (Word t) < (wordBox B).card * 2 ^ t := by
    by_contra hle
    push_neg at hle
    exact absurd (hS B hle) (not_lt.mpr hocc_ge)
  rw [card_word, card_wordBox] at hbig
  have hrew : (2 * t) ^ t = t ^ t * 2 ^ t := by
    rw [mul_comm, mul_pow]
  rw [hrew] at hbig
  exact Nat.lt_of_mul_lt_mul_right hbig

lemma jumbled_lower_bound {t : ℕ} (ht : 2 ≤ t) {a : Vertex t → Word t} (hS : Sparse a)
    {E : Vertex t → Vertex t → Prop} (hE : ∀ v w, E v w → adj a v w)
    {A B : Finset (Vertex t)} (hAB : A.card = B.card) (hA : 2 * cutoff t ≤ A.card)
    {p β : ℝ} (hp : 0 < p) (hJ : Jumbled E A B p β) :
    p * (A.card : ℝ) / (4 * (t : ℝ) ^ 2) ≤ β := by
  classical
  let SA : Box t := fun i =>
    Finset.univ.filter (fun c : Fin (2 * t) =>
      A.card ≤ 4 * t ^ 2 * (A.filter (fun v => a v i = c)).card)
  let SB : Box t := fun i =>
    Finset.univ.filter (fun c : Fin (2 * t) =>
      B.card ≤ 4 * t ^ 2 * (B.filter (fun v => a v i = c)).card)
  have hprodA : t ^ t < ∏ i : Fin t, (SA i).card := heavy_box_prod_gt ht hS A hA
  have hprodB : t ^ t < ∏ i : Fin t, (SB i).card := heavy_box_prod_gt ht hS B (hAB ▸ hA)
  have hprodAB : (t ^ 2) ^ t < ∏ i : Fin t, ((SA i).card * (SB i).card) := by
    rw [Finset.prod_mul_distrib]
    have : (t ^ 2) ^ t = t ^ t * t ^ t := by
      rw [← pow_mul, mul_comm, pow_mul, sq]
    rw [this]
    exact Nat.mul_lt_mul'' hprodA hprodB
  have hex_i : ∃ i : Fin t, t ^ 2 < (SA i).card * (SB i).card := by
    by_contra hall
    push_neg at hall
    have hle : ∏ i : Fin t, ((SA i).card * (SB i).card) ≤ (t ^ 2) ^ t := by
      calc ∏ i : Fin t, ((SA i).card * (SB i).card)
          ≤ ∏ _i : Fin t, t ^ 2 := Finset.prod_le_prod' (fun i _ => hall i)
        _ = (t ^ 2) ^ t := by simp
    exact absurd hprodAB (not_lt.mpr hle)
  rcases hex_i with ⟨i, hi⟩
  have hsum_gt : 2 * t < (SA i).card + (SB i).card := by
    by_contra hle
    push_neg at hle
    have hsq : 4 * ((SA i).card * (SB i).card) ≤ ((SA i).card + (SB i).card) ^ 2 := by
      have : ((SA i).card : ℤ) ^ 2 + ((SB i).card : ℤ) ^ 2 ≥
          2 * ((SA i).card : ℤ) * ((SB i).card : ℤ) := by
        nlinarith [sq_nonneg (((SA i).card : ℤ) - ((SB i).card : ℤ))]
      zify
      nlinarith
    have hle2 : ((SA i).card + (SB i).card) ^ 2 ≤ (2 * t) ^ 2 :=
      Nat.pow_le_pow_left hle 2
    have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    omega
  have hinter_ne : (SA i ∩ SB i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_union_add_card_inter (SA i) (SB i)
    rw [hemp, Finset.card_empty, add_zero] at hcard
    have hunion : (SA i ∪ SB i).card ≤ 2 * t := by
      calc (SA i ∪ SB i).card ≤ (Finset.univ : Finset (Fin (2 * t))).card := Finset.card_le_univ _
        _ = 2 * t := by simp
    omega
  rcases hinter_ne with ⟨c, hc⟩
  rw [Finset.mem_inter] at hc
  rcases hc with ⟨hcA, hcB⟩
  let U := A.filter (fun v => a v i = c)
  let V := B.filter (fun w => a w i = c)
  have hU_sub : U ⊆ A := Finset.filter_subset _ _
  have hV_sub : V ⊆ B := Finset.filter_subset _ _
  have hU_card : A.card ≤ 4 * t ^ 2 * U.card := by
    simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hcA
    exact hcA
  have hV_card : A.card ≤ 4 * t ^ 2 * V.card := by
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hcB
    rw [hAB]
    exact hcB
  have hedges0 : edges E U V = 0 := by
    simp only [edges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro vw hvw hEvw
    rw [Finset.mem_product] at hvw
    have hv := (Finset.mem_filter.mp hvw.1).2
    have hw := (Finset.mem_filter.mp hvw.2).2
    exact hE vw.1 vw.2 hEvw i (hv.trans hw.symm)
  have hJUV := hJ U hU_sub V hV_sub
  rw [hedges0] at hJUV
  simp only [Nat.cast_zero, zero_sub, abs_neg] at hJUV
  have hApos : (0 : ℝ) < (A.card : ℝ) := by
    have : 0 < A.card := by
      have : 0 < cutoff t := by simp [cutoff]
      omega
    exact_mod_cast this
  have h4t2 : (0 : ℝ) < 4 * (t : ℝ) ^ 2 := by positivity
  have hU_R : (A.card : ℝ) / (4 * (t : ℝ) ^ 2) ≤ (U.card : ℝ) := by
    rw [div_le_iff₀ h4t2]
    have : (A.card : ℝ) ≤ 4 * (t : ℝ) ^ 2 * (U.card : ℝ) := by exact_mod_cast hU_card
    linarith
  have hV_R : (A.card : ℝ) / (4 * (t : ℝ) ^ 2) ≤ (V.card : ℝ) := by
    rw [div_le_iff₀ h4t2]
    have : (A.card : ℝ) ≤ 4 * (t : ℝ) ^ 2 * (V.card : ℝ) := by exact_mod_cast hV_card
    linarith
  have hUpos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (div_pos hApos h4t2) hU_R
  have hVpos : (0 : ℝ) < (V.card : ℝ) := lt_of_lt_of_le (div_pos hApos h4t2) hV_R
  have hUVpos : (0 : ℝ) < (U.card : ℝ) * (V.card : ℝ) := mul_pos hUpos hVpos
  have habs : |p * (U.card : ℝ) * (V.card : ℝ)| = p * ((U.card : ℝ) * (V.card : ℝ)) := by
    rw [mul_assoc, abs_of_pos (mul_pos hp hUVpos)]
  rw [habs] at hJUV
  have hsq : Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) =
      (U.card : ℝ) * (V.card : ℝ) := Real.mul_self_sqrt hUVpos.le
  have hsqrt_pos : 0 < Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := Real.sqrt_pos.mpr hUVpos
  have hbeta1 : p * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) ≤ β := by
    have : p * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) ≤
        β * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := by
      calc p * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) * Real.sqrt ((U.card : ℝ) * (V.card : ℝ))
          = p * (Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) * Real.sqrt ((U.card : ℝ) * (V.card : ℝ))) := by
            ring
        _ = p * ((U.card : ℝ) * (V.card : ℝ)) := by rw [hsq]
        _ ≤ β * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := hJUV
    exact le_of_mul_le_mul_right this hsqrt_pos
  have hsqrt_ge : (A.card : ℝ) / (4 * (t : ℝ) ^ 2) ≤ Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := by
    rw [← Real.sqrt_sq (div_pos hApos h4t2).le]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact mul_le_mul hU_R hV_R (div_pos hApos h4t2).le hUpos.le
  have hbeta2 : p * ((A.card : ℝ) / (4 * (t : ℝ) ^ 2)) ≤ p * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hsqrt_ge hp.le
  rw [mul_div_assoc]
  linarith

lemma exists_exp_beats_quad (r : ℝ) (hr : 1 < r) (K : ℝ) :
    ∃ T : ℕ, ∀ t ≥ T, K * ((t : ℝ) ^ 2 + 1) < r ^ t := by
  let δ : ℝ := r - 1
  have hδ : 0 < δ := by linarith
  let M : ℝ := max K 0 + 1
  have hM : 0 < M := by positivity
  refine ⟨max 6 (Nat.ceil (48 * M / δ ^ 3) + 1), ?_⟩
  intro t ht
  have ht6 : 6 ≤ t := le_trans (le_max_left _ _) ht
  have htM : (Nat.ceil (48 * M / δ ^ 3) + 1 : ℕ) ≤ t := le_trans (le_max_right _ _) ht
  have ht_gt : 48 * M / δ ^ 3 < (t : ℝ) := by
    have h1 : 48 * M / δ ^ 3 ≤ (Nat.ceil (48 * M / δ ^ 3) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (48 * M / δ ^ 3) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast htM
    linarith
  have hpow_ge : ((t.choose 3 : ℕ) : ℝ) * δ ^ 3 ≤ r ^ t := by
    have hr_eq : r = δ + 1 := by ring
    rw [hr_eq, add_pow]
    have hmem : 3 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => δ ^ k * 1 ^ (t - k) * (t.choose k : ℝ))
      (fun k _ => by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have hchoose : ((t : ℝ) ^ 3) / 24 ≤ ((t.choose 3 : ℕ) : ℝ) := by
    have hnat : 6 * t.choose 3 = t * (t - 1) * (t - 2) := by
      have hcmf := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ t)
      have hfac : t * (t - 1) * (t - 2) * (t - 3).factorial = t.factorial := by
        have h1 : (t - 3) + 1 = t - 2 := by omega
        have h2 : (t - 2) + 1 = t - 1 := by omega
        have h3 : (t - 1) + 1 = t := by omega
        calc t * (t - 1) * (t - 2) * (t - 3).factorial
            = t * (t - 1) * (((t - 3) + 1) * (t - 3).factorial) := by rw [h1]; ring
          _ = t * (t - 1) * (t - 2).factorial := by rw [← Nat.factorial_succ, h1]
          _ = t * (((t - 2) + 1) * (t - 2).factorial) := by rw [h2]; ring
          _ = t * (t - 1).factorial := by rw [← Nat.factorial_succ, h2]
          _ = ((t - 1) + 1) * (t - 1).factorial := by rw [h3]
          _ = t.factorial := by rw [← Nat.factorial_succ, h3]
      have hfac_pos : 0 < (t - 3).factorial := Nat.factorial_pos _
      have h6 : Nat.factorial 3 = 6 := by decide
      rw [h6] at hcmf
      have hmul : 6 * t.choose 3 * (t - 3).factorial = t * (t - 1) * (t - 2) * (t - 3).factorial := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
    have hnatR : (6 : ℝ) * ((t.choose 3 : ℕ) : ℝ) =
        (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
      have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t)]; simp
      have h2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ t)]; simp
      rw [← h1, ← h2]
      exact_mod_cast hnat
    have ht6R : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6
    nlinarith
  have h1 : (t : ℝ) ^ 2 + 1 ≤ 2 * (t : ℝ) ^ 2 := by
    have ht6R : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6
    nlinarith
  have h2 : K * ((t : ℝ) ^ 2 + 1) ≤ 2 * M * (t : ℝ) ^ 2 := by
    have hKM : K ≤ M := by
      have : K ≤ max K 0 := le_max_left _ _
      linarith
    nlinarith
  have h3 : 2 * M * (t : ℝ) ^ 2 < ((t : ℝ) ^ 3 / 24) * δ ^ 3 := by
    have hδ3 : 0 < δ ^ 3 := pow_pos hδ 3
    have h48 : 48 * M < (t : ℝ) * δ ^ 3 := (div_lt_iff₀ hδ3).mp ht_gt
    have ht2pos : (0 : ℝ) < (t : ℝ) ^ 2 := by
      have ht6R : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6
      positivity
    nlinarith
  have h4 : ((t : ℝ) ^ 3 / 24) * δ ^ 3 ≤ ((t.choose 3 : ℕ) : ℝ) * δ ^ 3 :=
    mul_le_mul_of_nonneg_right hchoose (by positivity)
  linarith

end OMA.P_mo_416647

theorem OMA.solution : type_of% @OMA.S_mo_416647.main := by
  intro p₀ d α ε γ C hp₀ hd hα hε hγ hC n₀
  have h2ε : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have h2α : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2αγ : (1 : ℝ) < (2 : ℝ) ^ (α * γ) := Real.one_lt_rpow (by norm_num) (mul_pos hα hγ)
  rcases OMA.P_mo_416647.exists_exp_beats_quad 2 (by norm_num) (12 / d) with ⟨T₁, hT₁⟩
  rcases OMA.P_mo_416647.exists_exp_beats_quad ((2 : ℝ) ^ ε) h2ε (4 * C / (p₀ * d)) with ⟨T₂, hT₂⟩
  rcases OMA.P_mo_416647.exists_exp_beats_quad ((2 : ℝ) ^ α) h2α 12 with ⟨T₃, hT₃⟩
  rcases OMA.P_mo_416647.exists_exp_beats_quad ((2 : ℝ) ^ (α * γ)) h2αγ (4 * C / p₀) with ⟨T₄, hT₄⟩
  let t : ℕ := max (max 2 n₀) (max (max T₁ T₂) (max T₃ T₄))
  have ht2 : 2 ≤ t := le_trans (le_max_left 2 n₀) (le_max_left _ _)
  have htn₀ : n₀ ≤ t := le_trans (le_max_right 2 n₀) (le_max_left _ _)
  have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left _ _)) (le_max_right _ _)
  have htT₂ : T₂ ≤ t := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left _ _)) (le_max_right _ _)
  have htT₃ : T₃ ≤ t := le_trans (le_trans (le_max_left T₃ T₄) (le_max_right _ _)) (le_max_right _ _)
  have htT₄ : T₄ ≤ t := le_trans (le_trans (le_max_right T₃ T₄) (le_max_right _ _)) (le_max_right _ _)
  rcases OMA.P_mo_416647.exists_dense_sparse ht2 with ⟨a, hDense, hSparse⟩
  refine ⟨t, a, ht2, ?_, hDense, ?_, ?_⟩
  · exact le_trans htn₀ (Nat.lt_two_pow_self.le)
  · intro E A B p β hE _hdisj hAB hp hA hJ
    have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hp
    have hcut_R : (2 * cutoff t : ℝ) ≤ (A.card : ℝ) := by
      have h1 := hT₁ t htT₁
      have h2 : 12 * ((t : ℝ) ^ 2 + 1) < d * (2 : ℝ) ^ t := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at h1
        linarith
      have h3 : (2 * cutoff t : ℝ) = 8 * (t : ℝ) ^ 2 + 12 := by
        simp [cutoff]
        ring
      nlinarith
    have hcut : 2 * cutoff t ≤ A.card := by exact_mod_cast hcut_R
    have hbeta := OMA.P_mo_416647.jumbled_lower_bound ht2 hSparse hE hAB hcut hp_pos hJ
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h4t2_pos : (0 : ℝ) < 4 * (t : ℝ) ^ 2 := by positivity
    have h2_ge : 4 * C * (t : ℝ) ^ 2 < p₀ * d * ((2 : ℝ) ^ ε) ^ t := by
      have h1 := hT₂ t htT₂
      have hpd : 0 < p₀ * d := mul_pos hp₀ hd
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpd] at h1
      nlinarith
    have hrpow_eq : ((2 : ℝ) ^ t) ^ (1 - ε) * ((2 : ℝ) ^ ε) ^ t = (2 : ℝ) ^ t := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hC_lt : C * ((2 : ℝ) ^ t) ^ (1 - ε) < p₀ * (d * (2 : ℝ) ^ t) / (4 * (t : ℝ) ^ 2) := by
      rw [lt_div_iff₀ h4t2_pos]
      have h2εt_pos : (0 : ℝ) < ((2 : ℝ) ^ ε) ^ t := by positivity
      have hmul : C * ((2 : ℝ) ^ t) ^ (1 - ε) * (4 * (t : ℝ) ^ 2) * ((2 : ℝ) ^ ε) ^ t <
          p₀ * (d * (2 : ℝ) ^ t) * ((2 : ℝ) ^ ε) ^ t := by
        calc C * ((2 : ℝ) ^ t) ^ (1 - ε) * (4 * (t : ℝ) ^ 2) * ((2 : ℝ) ^ ε) ^ t
            = (4 * C * (t : ℝ) ^ 2) * (((2 : ℝ) ^ t) ^ (1 - ε) * ((2 : ℝ) ^ ε) ^ t) := by ring
          _ = (4 * C * (t : ℝ) ^ 2) * (2 : ℝ) ^ t := by rw [hrpow_eq]
          _ < (p₀ * d * ((2 : ℝ) ^ ε) ^ t) * (2 : ℝ) ^ t :=
              mul_lt_mul_of_pos_right h2_ge h2t_pos
          _ = p₀ * (d * (2 : ℝ) ^ t) * ((2 : ℝ) ^ ε) ^ t := by ring
      exact lt_of_mul_lt_mul_right hmul h2εt_pos.le
    have hmono : p₀ * (d * (2 : ℝ) ^ t) / (4 * (t : ℝ) ^ 2) ≤
        p * (A.card : ℝ) / (4 * (t : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ h4t2_pos.le
      exact mul_le_mul hp hA (by positivity) hp_pos.le
    linarith
  · intro E A B p β hE _hdisj hAB hp hA hJ
    have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hp
    have hpowα : ((2 : ℝ) ^ t) ^ α = ((2 : ℝ) ^ α) ^ t := by
      rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ α) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
    have hcut_R : (2 * cutoff t : ℝ) ≤ (A.card : ℝ) := by
      have h1 := hT₃ t htT₃
      have h3 : (2 * cutoff t : ℝ) = 8 * (t : ℝ) ^ 2 + 12 := by
        simp [cutoff]
        ring
      rw [hpowα] at hA
      nlinarith
    have hcut : 2 * cutoff t ≤ A.card := by exact_mod_cast hcut_R
    have hbeta := OMA.P_mo_416647.jumbled_lower_bound ht2 hSparse hE hAB hcut hp_pos hJ
    have hApos : (0 : ℝ) < (A.card : ℝ) := by
      have : 0 < (2 * cutoff t : ℝ) := by
        simp [cutoff]
        positivity
      linarith
    have h4t2_pos : (0 : ℝ) < 4 * (t : ℝ) ^ 2 := by positivity
    have h4_ge : 4 * C * (t : ℝ) ^ 2 < p₀ * ((2 : ℝ) ^ (α * γ)) ^ t := by
      have h1 := hT₄ t htT₄
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp₀] at h1
      nlinarith
    have hAγ : ((2 : ℝ) ^ (α * γ)) ^ t ≤ (A.card : ℝ) ^ γ := by
      have h1 : ((2 : ℝ) ^ (α * γ)) ^ t = (((2 : ℝ) ^ t) ^ α) ^ γ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (α * γ)) t,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) t,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hA hγ.le
    have hA_split : (A.card : ℝ) ^ (1 - γ) * (A.card : ℝ) ^ γ = (A.card : ℝ) := by
      rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
    have hC_lt : C * (A.card : ℝ) ^ (1 - γ) < p₀ * (A.card : ℝ) / (4 * (t : ℝ) ^ 2) := by
      rw [lt_div_iff₀ h4t2_pos]
      have hAγ_pos : (0 : ℝ) < (A.card : ℝ) ^ γ := Real.rpow_pos_of_pos hApos γ
      have hlt_Aγ : 4 * C * (t : ℝ) ^ 2 < p₀ * (A.card : ℝ) ^ γ :=
        lt_of_lt_of_le h4_ge (mul_le_mul_of_nonneg_left hAγ hp₀.le)
      have hmul : C * (A.card : ℝ) ^ (1 - γ) * (4 * (t : ℝ) ^ 2) * (A.card : ℝ) ^ γ <
          p₀ * (A.card : ℝ) * (A.card : ℝ) ^ γ := by
        calc C * (A.card : ℝ) ^ (1 - γ) * (4 * (t : ℝ) ^ 2) * (A.card : ℝ) ^ γ
            = (4 * C * (t : ℝ) ^ 2) * ((A.card : ℝ) ^ (1 - γ) * (A.card : ℝ) ^ γ) := by ring
          _ = (4 * C * (t : ℝ) ^ 2) * (A.card : ℝ) := by rw [hA_split]
          _ < (p₀ * (A.card : ℝ) ^ γ) * (A.card : ℝ) :=
              mul_lt_mul_of_pos_right hlt_Aγ hApos
          _ = p₀ * (A.card : ℝ) * (A.card : ℝ) ^ γ := by ring
      exact lt_of_mul_lt_mul_right hmul hAγ_pos.le
    have hmono : p₀ * (A.card : ℝ) / (4 * (t : ℝ) ^ 2) ≤
        p * (A.card : ℝ) / (4 * (t : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ h4t2_pos.le
      exact mul_le_mul_of_nonneg_right hp hApos.le
    linarith
