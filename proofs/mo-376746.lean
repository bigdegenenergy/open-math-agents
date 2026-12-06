import OMAStatements.S_mo_376746

open OMA.S_mo_376746
open Finset
open scoped BigOperators

namespace OMA.P_mo_376746

lemma sample_subset {a : ℕ} (rank : Equiv.Perm (Fin a)) (x : ℕ) (S : Finset (Fin a)) :
    sample rank x S ⊆ S := by
  intro y hy
  simp only [sample, mem_map, mem_univ, true_and, Equiv.toEmbedding_apply,
    RelEmbedding.coe_toEmbedding] at hy
  rcases hy with ⟨z, ⟨i, rfl⟩, rfl⟩
  have hz := Finset.orderEmbOfCardLe_mem (S.map rank.toEmbedding)
    (Nat.min_le_right x (S.map rank.toEmbedding).card) i
  simp only [mem_map, Equiv.toEmbedding_apply] at hz
  rcases hz with ⟨u, hu, hzu⟩
  rw [← hzu, Equiv.symm_apply_apply]
  exact hu

lemma card_sample {a : ℕ} (rank : Equiv.Perm (Fin a)) (x : ℕ) (S : Finset (Fin a)) :
    (sample rank x S).card = min x S.card := by
  simp only [sample, card_map, card_univ, Fintype.card_fin]

lemma sample_eq_self {a : ℕ} (rank : Equiv.Perm (Fin a)) (x : ℕ) (S : Finset (Fin a))
    (h : S.card ≤ x) : sample rank x S = S := by
  apply eq_of_subset_of_card_le (sample_subset rank x S)
  rw [card_sample, min_eq_right h]

lemma sample_aux {a : ℕ} (x : ℕ) {T₁ T₂ : Finset (Fin a)} (h : T₁ = T₂) :
    univ.map (T₁.orderEmbOfCardLe (Nat.min_le_right x T₁.card)).toEmbedding =
      univ.map (T₂.orderEmbOfCardLe (Nat.min_le_right x T₂.card)).toEmbedding := by
  subst h
  rfl

lemma sample_comp_equiv {a : ℕ} (rank σ : Equiv.Perm (Fin a)) (x : ℕ) (S : Finset (Fin a)) :
    sample (σ.trans rank) x S =
      (sample rank x (S.map σ.toEmbedding)).map σ.symm.toEmbedding := by
  have hmap : S.map (σ.trans rank).toEmbedding =
      (S.map σ.toEmbedding).map rank.toEmbedding := by
    rw [Finset.map_map]
    rfl
  unfold sample
  dsimp only
  rw [sample_aux x hmap]
  ext y
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rank.symm z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩

lemma mem_sample_comp_equiv {a : ℕ} (rank σ : Equiv.Perm (Fin a)) (x : ℕ)
    (S : Finset (Fin a)) (y : Fin a) :
    y ∈ sample (σ.trans rank) x S ↔ σ y ∈ sample rank x (S.map σ.toEmbedding) := by
  rw [sample_comp_equiv, mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨σ y, h, by simp⟩

lemma mem_sample_iff {a : ℕ} (rank : Equiv.Perm (Fin a)) (x : ℕ) (S : Finset (Fin a))
    (w : Fin a) :
    w ∈ sample rank x S ↔ w ∈ S ∧ (S.filter (fun u => rank u < rank w)).card < x := by
  set R := S.map rank.toEmbedding with hR_def
  have hR_card : R.card = S.card := card_map _
  have hmem_iff : w ∈ sample rank x S ↔
      ∃ i : Fin (min x R.card), R.orderEmbOfCardLe (Nat.min_le_right x R.card) i = rank w := by
    simp only [sample, ← hR_def, mem_map, mem_univ, true_and, Equiv.toEmbedding_apply,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩
      exact ⟨rank w, ⟨i, hi⟩, by simp⟩
  rw [hmem_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hwR : rank w ∈ R := hi ▸ Finset.orderEmbOfCardLe_mem R _ i
    have hwS : w ∈ S := by
      rw [hR_def, mem_map] at hwR
      rcases hwR with ⟨u, hu, huw⟩
      exact rank.injective huw ▸ hu
    refine ⟨hwS, ?_⟩
    have hfilt_eq : (S.filter (fun u => rank u < rank w)).card =
        (R.filter (fun z => z < rank w)).card := by
      have : R.filter (fun z => z < rank w) =
          (S.filter (fun u => rank u < rank w)).map rank.toEmbedding := by
        ext z
        simp only [hR_def, mem_filter, mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
          exact ⟨u, ⟨hu, hlt⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, hlt⟩
      rw [this, card_map]
    rw [hfilt_eq]
    have hsub : R.filter (fun z => z < rank w) =
        (univ.filter (fun j : Fin R.card => j < Fin.castLE (Nat.min_le_right x R.card) i)).map
          (R.orderEmbOfFin rfl).toEmbedding := by
      ext z
      simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hzR, hlt⟩
        have hrange := Finset.map_orderEmbOfFin_univ R rfl
        rw [← hrange, mem_map] at hzR
        rcases hzR with ⟨j, _, rfl⟩
        refine ⟨j, ?_, rfl⟩
        rw [← hi] at hlt
        simp only [Finset.orderEmbOfCardLe, RelEmbedding.coe_trans, Function.comp_apply,
          Fin.castLEOrderEmb_apply] at hlt
        exact (R.orderEmbOfFin rfl).lt_iff_lt.mp hlt
      · rintro ⟨j, hj, rfl⟩
        refine ⟨Finset.orderEmbOfFin_mem R rfl j, ?_⟩
        rw [← hi]
        simp only [Finset.orderEmbOfCardLe, RelEmbedding.coe_trans, Function.comp_apply,
          Fin.castLEOrderEmb_apply]
        exact (R.orderEmbOfFin rfl).lt_iff_lt.mpr hj
    rw [hsub, card_map]
    have hcard_lt : (univ.filter (fun j : Fin R.card =>
        j < Fin.castLE (Nat.min_le_right x R.card) i)).card = i.val := by
      have : (univ.filter (fun j : Fin R.card =>
          j < Fin.castLE (Nat.min_le_right x R.card) i)) =
          Finset.Iio (Fin.castLE (Nat.min_le_right x R.card) i) := by
        ext j; simp
      rw [this, Fin.card_Iio]
      rfl
    rw [hcard_lt]
    exact lt_of_lt_of_le i.isLt (Nat.min_le_left x R.card)
  · rintro ⟨hwS, hlt⟩
    have hwR : rank w ∈ R := by
      rw [hR_def, mem_map]
      exact ⟨w, hwS, rfl⟩
    have hrange := Finset.map_orderEmbOfFin_univ R rfl
    rw [← hrange, mem_map] at hwR
    rcases hwR with ⟨j, _, hj⟩
    have hfilt_eq : (S.filter (fun u => rank u < rank w)).card =
        (R.filter (fun z => z < rank w)).card := by
      have : R.filter (fun z => z < rank w) =
          (S.filter (fun u => rank u < rank w)).map rank.toEmbedding := by
        ext z
        simp only [hR_def, mem_filter, mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hlt'⟩
          exact ⟨u, ⟨hu, hlt'⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hlt'⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, hlt'⟩
      rw [this, card_map]
    have hsub : R.filter (fun z => z < rank w) =
        (Finset.Iio j).map (R.orderEmbOfFin rfl).toEmbedding := by
      ext z
      simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hzR, hlt'⟩
        rw [← hrange, mem_map] at hzR
        rcases hzR with ⟨j', _, rfl⟩
        refine ⟨j', ?_, rfl⟩
        rw [← hj] at hlt'
        exact (R.orderEmbOfFin rfl).lt_iff_lt.mp hlt'
      · rintro ⟨j', hj', rfl⟩
        refine ⟨Finset.orderEmbOfFin_mem R rfl j', ?_⟩
        rw [← hj]
        exact (R.orderEmbOfFin rfl).lt_iff_lt.mpr hj'
    rw [hfilt_eq, hsub, card_map, Fin.card_Iio] at hlt
    refine ⟨⟨j.val, lt_min hlt j.isLt⟩, ?_⟩
    simp only [Finset.orderEmbOfCardLe, RelEmbedding.coe_trans, Function.comp_apply,
      Fin.castLEOrderEmb_apply]
    exact hj

lemma mem_sample_of_subset {a : ℕ} (rank : Equiv.Perm (Fin a)) (x : ℕ)
    {S T : Finset (Fin a)} (hST : S ⊆ T) {w : Fin a} (hwS : w ∈ S)
    (hwT : w ∈ sample rank x T) : w ∈ sample rank x S := by
  rw [mem_sample_iff] at hwT ⊢
  refine ⟨hwS, lt_of_le_of_lt ?_ hwT.2⟩
  exact card_le_card (filter_subset_filter _ hST)

lemma map_swap_eq_self {a : ℕ} {S : Finset (Fin a)} {u v : Fin a}
    (hu : u ∈ S) (hv : v ∈ S) : S.map (Equiv.swap u v).toEmbedding = S := by
  ext y
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hzu : z = u
    · subst hzu; simpa using hv
    · by_cases hzv : z = v
      · subst hzv; simpa using hu
      · rwa [Equiv.swap_apply_of_ne_of_ne hzu hzv]
  · intro hy
    refine ⟨Equiv.swap u v y, ?_, by simp⟩
    by_cases hyu : y = u
    · subst hyu; simpa using hv
    · by_cases hyv : y = v
      · subst hyv; simpa using hu
      · rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]

lemma card_perm_mem_sample_eq {a : ℕ} (x : ℕ) (S : Finset (Fin a)) {u v : Fin a}
    (hu : u ∈ S) (hv : v ∈ S) :
    (univ.filter (fun p : Equiv.Perm (Fin a) => u ∈ sample p x S)).card =
      (univ.filter (fun p : Equiv.Perm (Fin a) => v ∈ sample p x S)).card := by
  let σ : Equiv.Perm (Fin a) := Equiv.swap u v
  let e : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a) :=
    { toFun := fun p => σ.trans p
      invFun := fun p => σ.symm.trans p
      left_inv := fun p => by ext y; simp
      right_inv := fun p => by ext y; simp }
  refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    change v ∈ sample (σ.trans p) x S
    rw [mem_sample_comp_equiv, map_swap_eq_self hu hv]
    simpa [σ] using hp
  · intro p₁ _ p₂ _ h
    exact e.injective h
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [mem_filter, mem_univ, true_and]
    change u ∈ sample (σ.symm.trans q) x S
    rw [mem_sample_comp_equiv]
    have hmap : S.map σ.symm.toEmbedding = S := by
      simpa [σ] using map_swap_eq_self hu hv
    rw [hmap]
    simpa [σ] using hq

lemma card_perm_mem_sample {a : ℕ} (x : ℕ) (S : Finset (Fin a)) {u : Fin a} (hu : u ∈ S) :
    S.card * (univ.filter (fun p : Equiv.Perm (Fin a) => u ∈ sample p x S)).card =
      Fintype.card (Equiv.Perm (Fin a)) * min x S.card := by
  have h1 : S.card * (univ.filter (fun p : Equiv.Perm (Fin a) => u ∈ sample p x S)).card =
      ∑ v ∈ S, (univ.filter (fun p : Equiv.Perm (Fin a) => v ∈ sample p x S)).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro v hv
    exact card_perm_mem_sample_eq x S hu hv
  rw [h1]
  have h2 : ∑ v ∈ S, (univ.filter (fun p : Equiv.Perm (Fin a) => v ∈ sample p x S)).card =
      ∑ p : Equiv.Perm (Fin a), (S.filter (fun v => v ∈ sample p x S)).card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
  rw [h2]
  have h3 : ∀ p : Equiv.Perm (Fin a),
      (S.filter (fun v => v ∈ sample p x S)).card = min x S.card := by
    intro p
    have : S.filter (fun v => v ∈ sample p x S) = sample p x S := by
      ext v
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hv => sample_subset p x S hv
    rw [this, card_sample]
  simp only [h3, sum_const, card_univ, smul_eq_mul]

lemma part1 (n : ℕ) (r : ℝ) : comparison n n r 1 1 := by
  intro a first L earlier _ _ hL _
  have hEq : ∀ p : Equiv.Perm (Fin a),
      estimated p n (current p n r first earlier) L =
        actual (current p n r first earlier) L := by
    intro p
    simp only [estimated, actual, sample_eq_self p n L (le_of_eq hL)]
  have hAvg : avg (fun p => estimated p n (current p n r first earlier) L) =
      avg (fun p => actual (current p n r first earlier) L) := by
    simp only [avg, hEq]
  rw [hAvg, one_mul]
  exact ⟨le_rfl, le_rfl⟩

lemma part2 (n x : ℕ) (r : ℝ) (hx0 : 0 < x) (hxn : x ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    comparison n x r 1 1 := by
  intro a first L earlier _ hearlier hL _
  have hupd : ∀ (p : Equiv.Perm (Fin a)) (C K : Finset (Fin a)),
      K.card = n → update p x r C K = C ∪ K := by
    intro p C K hK
    unfold update
    rw [if_pos]
    have hcard : (C ∩ sample p x K).card ≤ x := by
      calc (C ∩ sample p x K).card
          ≤ (sample p x K).card := card_le_card inter_subset_right
        _ = min x K.card := card_sample p x K
        _ = x := min_eq_left (hK.symm ▸ hxn)
    have hx_lt : (x : ℝ) < (x : ℝ) / r := by
      rw [lt_div_iff₀ hr0]
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx0
      nlinarith
    exact lt_of_le_of_lt (Nat.cast_le.mpr hcard) hx_lt
  have hcur : ∀ (p : Equiv.Perm (Fin a)) (C : Finset (Fin a)) (ks : List (Finset (Fin a))),
      (∀ K ∈ ks, K.card = n) → ks.foldl (update p x r) C = ks.foldl (· ∪ ·) C := by
    intro p C ks
    induction ks generalizing C with
    | nil => intro _; rfl
    | cons K ks ih =>
      intro hks
      simp only [List.foldl_cons]
      rw [hupd p C K (hks K (by simp))]
      exact ih (C ∪ K) (fun K' hK' => hks K' (by simp [hK']))
  set C := earlier.foldl (· ∪ ·) first with hC_def
  have hcur_eq : ∀ p : Equiv.Perm (Fin a), current p x r first earlier = C := fun p =>
    hcur p first earlier hearlier
  have hPcard_pos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin a)) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hPcard_ne : (Fintype.card (Equiv.Perm (Fin a)) : ℚ) ≠ 0 := ne_of_gt hPcard_pos
  have havg_act : avg (fun p => actual (current p x r first earlier) L) = actual C L := by
    simp only [avg, hcur_eq, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hPcard_ne
  have havg_est : avg (fun p => estimated p x (current p x r first earlier) L) = actual C L := by
    simp only [avg, hcur_eq, estimated, actual]
    have hscard : ∀ p : Equiv.Perm (Fin a), ((sample p x L).card : ℚ) = (x : ℚ) := by
      intro p
      rw [card_sample, min_eq_left (hL.symm ▸ hxn)]
    simp only [hscard]
    have hsum_inter : ∑ p : Equiv.Perm (Fin a), ((C ∩ sample p x L).card : ℚ) / (x : ℚ) =
        (∑ u ∈ C ∩ L, ((univ.filter (fun p : Equiv.Perm (Fin a) => u ∈ sample p x L)).card : ℚ)) /
          (x : ℚ) := by
      rw [← Finset.sum_div]
      congr 1
      have h1 : ∀ p : Equiv.Perm (Fin a),
          ((C ∩ sample p x L).card : ℚ) =
            ∑ u ∈ C ∩ L, if u ∈ sample p x L then (1 : ℚ) else 0 := by
        intro p
        have heq : C ∩ sample p x L = (C ∩ L).filter (fun u => u ∈ sample p x L) := by
          ext u
          simp only [mem_inter, mem_filter]
          exact ⟨fun ⟨hC, hs⟩ => ⟨⟨hC, sample_subset p x L hs⟩, hs⟩,
            fun ⟨⟨hC, _⟩, hs⟩ => ⟨hC, hs⟩⟩
        rw [heq, card_filter, Nat.cast_sum]
        simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro u _
      rw [card_filter, Nat.cast_sum]
      simp
    rw [hsum_inter]
    have hterm : ∀ u ∈ C ∩ L,
        ((univ.filter (fun p : Equiv.Perm (Fin a) => u ∈ sample p x L)).card : ℚ) =
          (Fintype.card (Equiv.Perm (Fin a)) : ℚ) * (x : ℚ) / (n : ℚ) := by
      intro u hu
      have huL : u ∈ L := (mem_inter.mp hu).2
      have hmul := card_perm_mem_sample x L huL
      rw [hL, min_eq_left hxn] at hmul
      have hmul_q : (n : ℚ) * ((univ.filter (fun p : Equiv.Perm (Fin a) =>
          u ∈ sample p x L)).card : ℚ) =
          (Fintype.card (Equiv.Perm (Fin a)) : ℚ) * (x : ℚ) := by
        exact_mod_cast hmul
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_ne]
      linarith
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hL]
    have hx_ne : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hx_ne, hn_ne, hPcard_ne]
  rw [havg_act, havg_est, one_mul]
  exact ⟨le_rfl, le_rfl⟩

lemma exists_perm_map_subset {a : ℕ} (Q B₁ B₂ : Finset (Fin a))
    (hB₁ : B₁ ⊆ Q) (hB₂ : B₂ ⊆ Q) (hcard : B₁.card = B₂.card) :
    ∃ σ : Equiv.Perm (Fin a), (∀ y, y ∉ Q → σ y = y) ∧ B₁.map σ.toEmbedding = B₂ := by
  classical
  have hcard1 : Fintype.card {x // x ∈ B₁} = Fintype.card {x // x ∈ B₂} := by
    simpa [Fintype.card_coe] using hcard
  have hcard2 : Fintype.card {x // x ∈ Q \ B₁} = Fintype.card {x // x ∈ Q \ B₂} := by
    simp only [Fintype.card_coe, card_sdiff, inter_eq_left.mpr hB₁, inter_eq_left.mpr hB₂, hcard]
  let e₁ : {x // x ∈ B₁} ≃ {x // x ∈ B₂} := Fintype.equivOfCardEq hcard1
  let e₂ : {x // x ∈ Q \ B₁} ≃ {x // x ∈ Q \ B₂} := Fintype.equivOfCardEq hcard2
  let f : Fin a → Fin a := fun y =>
    if h1 : y ∈ B₁ then (e₁ ⟨y, h1⟩).val
    else if h2 : y ∈ Q then (e₂ ⟨y, mem_sdiff.mpr ⟨h2, h1⟩⟩).val
    else y
  let g : Fin a → Fin a := fun y =>
    if h1 : y ∈ B₂ then (e₁.symm ⟨y, h1⟩).val
    else if h2 : y ∈ Q then (e₂.symm ⟨y, mem_sdiff.mpr ⟨h2, h1⟩⟩).val
    else y
  have hfg : ∀ y, g (f y) = y := by
    intro y
    dsimp only [f, g]
    by_cases h1 : y ∈ B₁
    · simp only [dif_pos h1]
      have hmem : (e₁ ⟨y, h1⟩).val ∈ B₂ := (e₁ ⟨y, h1⟩).property
      simp only [dif_pos hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [dif_neg h1]
      by_cases h2 : y ∈ Q
      · simp only [dif_pos h2]
        have hmem := (e₂ ⟨y, mem_sdiff.mpr ⟨h2, h1⟩⟩).property
        rw [mem_sdiff] at hmem
        simp only [dif_neg hmem.2, dif_pos hmem.1, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [dif_neg h2]
        have hnotB₂ : y ∉ B₂ := fun hy => h2 (hB₂ hy)
        simp only [dif_neg hnotB₂, dif_neg h2]
  have hgf : ∀ y, f (g y) = y := by
    intro y
    dsimp only [f, g]
    by_cases h1 : y ∈ B₂
    · simp only [dif_pos h1]
      have hmem : (e₁.symm ⟨y, h1⟩).val ∈ B₁ := (e₁.symm ⟨y, h1⟩).property
      simp only [dif_pos hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [dif_neg h1]
      by_cases h2 : y ∈ Q
      · simp only [dif_pos h2]
        have hmem := (e₂.symm ⟨y, mem_sdiff.mpr ⟨h2, h1⟩⟩).property
        rw [mem_sdiff] at hmem
        simp only [dif_neg hmem.2, dif_pos hmem.1, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [dif_neg h2]
        have hnotB₁ : y ∉ B₁ := fun hy => h2 (hB₁ hy)
        simp only [dif_neg hnotB₁, dif_neg h2]
  let σ : Equiv.Perm (Fin a) :=
    { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf }
  refine ⟨σ, ?_, ?_⟩
  · intro y hy
    have hnotB₁ : y ∉ B₁ := fun h => hy (hB₁ h)
    simp [σ, f, hnotB₁, hy]
  · ext y
    simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      change f z ∈ B₂
      simp only [f, dif_pos hz]
      exact (e₁ ⟨z, hz⟩).property
    · intro hy
      refine ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
      change f (e₁.symm ⟨y, hy⟩).val = y
      simp only [f, dif_pos (e₁.symm ⟨y, hy⟩).property, Subtype.coe_eta, Equiv.apply_symm_apply]

lemma map_eq_self_of_fix_compl {a : ℕ} {Q S : Finset (Fin a)} {σ : Equiv.Perm (Fin a)}
    (hQS : Q ⊆ S) (hfix : ∀ y, y ∉ Q → σ y = y) :
    S.map σ.toEmbedding = S := by
  have hQ : Q.map σ.toEmbedding = Q := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro y hy
    rw [mem_map] at hy
    simp only [Equiv.toEmbedding_apply] at hy
    rcases hy with ⟨z, hz, rfl⟩
    by_contra hnot
    have hσy : σ (σ z) = σ z := hfix (σ z) hnot
    have : σ z = z := σ.injective hσy
    rw [this] at hnot
    exact hnot hz
  ext y
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hzQ : z ∈ Q
    · have : σ z ∈ Q.map σ.toEmbedding := mem_map.mpr ⟨z, hzQ, rfl⟩
      rw [hQ] at this
      exact hQS this
    · rwa [hfix z hzQ]
  · intro hy
    by_cases hyQ : y ∈ Q
    · rw [← hQ, mem_map] at hyQ
      rcases hyQ with ⟨z, hz, rfl⟩
      exact ⟨z, hQS hz, rfl⟩
    · exact ⟨y, hy, hfix y hyQ⟩

lemma double_count_subset {a : ℕ} (x : ℕ) (P : Finset (Fin a)) (w : Fin a)
    (A' : Finset (Fin a)) (hA' : A' ⊆ P.erase w) (E : Equiv.Perm (Fin a) → Prop)
    [DecidablePred E]
    (hE_w : ∀ p, E p → w ∈ sample p x P)
    (hE_inv : ∀ σ : Equiv.Perm (Fin a), (∀ y, y ∉ P.erase w → σ y = y) →
      ∀ p, E (σ.trans p) ↔ E p) :
    (P.erase w).card.choose A'.card *
      (univ.filter (fun p : Equiv.Perm (Fin a) => E p ∧ A' ⊆ sample p x P)).card =
    (min x P.card - 1).choose A'.card *
      (univ.filter (fun p : Equiv.Perm (Fin a) => E p)).card := by
  classical
  set Q := P.erase w with hQ_def
  set m := A'.card with hm_def
  have hsymm : ∀ B ∈ Q.powersetCard m,
      (univ.filter (fun p : Equiv.Perm (Fin a) => E p ∧ B ⊆ sample p x P)).card =
        (univ.filter (fun p : Equiv.Perm (Fin a) => E p ∧ A' ⊆ sample p x P)).card := by
    intro B hB
    rw [mem_powersetCard] at hB
    obtain ⟨σ, hfix, hmap⟩ := exists_perm_map_subset Q A' B hA' hB.1 hB.2.symm
    have hPmap : P.map σ.toEmbedding = P :=
      map_eq_self_of_fix_compl (erase_subset w P) hfix
    let e : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a) :=
      { toFun := fun p => σ.trans p
        invFun := fun p => σ.symm.trans p
        left_inv := fun p => by ext y; simp
        right_inv := fun p => by ext y; simp }
    symm
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      have hE' : E (σ.symm.trans p) := by
        have h1 := hE_inv σ hfix (σ.symm.trans p)
        have h2 : σ.trans (σ.symm.trans p) = p := by ext y; simp
        rw [h2] at h1
        exact h1.mp hp.1
      refine ⟨hE', ?_⟩
      intro y hy
      rw [← hmap, mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      have h1 : z ∈ sample (σ.trans (σ.symm.trans p)) x P := by
        have h2 : σ.trans (σ.symm.trans p) = p := by ext u; simp
        rw [h2]
        exact hp.2 hz
      rw [mem_sample_comp_equiv, hPmap] at h1
      exact h1
    · intro p₁ _ p₂ _ h
      exact e.symm.injective h
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨e q, ?_, e.symm_apply_apply q⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨(hE_inv σ hfix q).mpr hq.1, ?_⟩
      intro z hz
      change z ∈ sample (σ.trans q) x P
      rw [mem_sample_comp_equiv, hPmap]
      apply hq.2
      rw [← hmap, mem_map]
      exact ⟨z, hz, rfl⟩
  have hLHS : Q.card.choose m *
      (univ.filter (fun p : Equiv.Perm (Fin a) => E p ∧ A' ⊆ sample p x P)).card =
      ∑ B ∈ Q.powersetCard m,
        (univ.filter (fun p : Equiv.Perm (Fin a) => E p ∧ B ⊆ sample p x P)).card := by
    rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro B hB
    exact (hsymm B hB).symm
  rw [hLHS]
  have hswap : ∑ B ∈ Q.powersetCard m,
      (univ.filter (fun p : Equiv.Perm (Fin a) => E p ∧ B ⊆ sample p x P)).card =
      ∑ p ∈ univ.filter E,
        ((Q.powersetCard m).filter (fun B => B ⊆ sample p x P)).card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine sum_congr rfl ?_
    intro p _
    by_cases hp : E p
    · simp [hp]
    · simp [hp]
  rw [hswap]
  have hinner : ∀ p ∈ univ.filter E,
      ((Q.powersetCard m).filter (fun B => B ⊆ sample p x P)).card =
        (min x P.card - 1).choose m := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hw : w ∈ sample p x P := hE_w p hp
    have heq : (Q.powersetCard m).filter (fun B => B ⊆ sample p x P) =
        ((sample p x P).erase w).powersetCard m := by
      ext B
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨hBQ, hBc⟩, hBs⟩
        refine ⟨?_, hBc⟩
        intro y hy
        rw [mem_erase]
        exact ⟨(mem_erase.mp (hBQ hy)).1, hBs hy⟩
      · rintro ⟨hBs, hBc⟩
        refine ⟨⟨?_, hBc⟩, ?_⟩
        · intro y hy
          have hy' := mem_erase.mp (hBs hy)
          exact mem_erase.mpr ⟨hy'.1, sample_subset p x P hy'.2⟩
        · exact Subset.trans hBs (erase_subset w _)
    rw [heq, card_powersetCard, card_erase_of_mem hw, card_sample]
  rw [sum_congr rfl hinner, sum_const, smul_eq_mul, mul_comm]

lemma card_filter_fin_lt {a m : ℕ} (hm : m ≤ a) :
    (univ.filter (fun i : Fin a => i.val < m)).card = m := by
  have heq : univ.filter (fun i : Fin a => i.val < m) =
      univ.map (Fin.castLEOrderEmb hm).toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castLEOrderEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, card_map, card_univ, Fintype.card_fin]

lemma card_filter_fin_interval {a l u : ℕ} (hlu : l ≤ u) (hua : u ≤ a) :
    (univ.filter (fun i : Fin a => l ≤ i.val ∧ i.val < u)).card = u - l := by
  have hdisj : Disjoint (univ.filter (fun i : Fin a => i.val < l))
      (univ.filter (fun i : Fin a => l ≤ i.val ∧ i.val < u)) := by
    rw [disjoint_left]
    intro i hi1 hi2
    simp only [mem_filter, mem_univ, true_and] at hi1 hi2
    omega
  have hunion : univ.filter (fun i : Fin a => i.val < l) ∪
      univ.filter (fun i : Fin a => l ≤ i.val ∧ i.val < u) =
      univ.filter (fun i : Fin a => i.val < u) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, card_filter_fin_lt (le_trans hlu hua), card_filter_fin_lt hua] at hcard
  omega

lemma part3 (n x : ℕ) (r : ℝ) (c₁ c₂ : ℚ) (hn : 2 ≤ n) (hx0 : 0 < x) (hxn : x ≤ n)
    (hr : 1 ≤ r) (hc₁ : 0 < c₁) (hcomp : comparison n x r c₁ c₂) :
    c₁ * (n : ℚ) ^ 2 ≤ x * (2 * (n : ℚ) - 1) := by
  classical
  set t : ℕ := Nat.ceil ((x : ℝ) / r) with ht_def
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have ht1 : 1 ≤ t := by
    have hpos : (0 : ℝ) < (x : ℝ) / r := div_pos (Nat.cast_pos.mpr hx0) hr0
    have : 0 < t := Nat.lt_ceil.mpr (by simpa using hpos)
    omega
  have htx : t ≤ x := by
    rw [ht_def, Nat.ceil_le]
    exact div_le_self (Nat.cast_nonneg x) hr
  set k : ℕ := x + 1 - t with hk_def
  have hk1 : 1 ≤ k := by omega
  have hkx : k ≤ x := by omega
  have hkn : k ≤ n := le_trans hkx hxn
  set a : ℕ := n + k + (n - 1) with ha_def
  let first : Finset (Fin a) := univ.filter (fun i : Fin a => i.val < n)
  let P : Finset (Fin a) := univ.filter (fun i : Fin a => k ≤ i.val ∧ i.val < n + k)
  let w : Fin a := ⟨n, by omega⟩
  let L : Finset (Fin a) := univ.filter (fun i : Fin a => i.val = n ∨ n + k ≤ i.val)
  have hfirst_card : first.card = n := card_filter_fin_lt (by omega)
  have hP_card : P.card = n := by
    have := card_filter_fin_interval (a := a) (l := k) (u := n + k) (by omega) (by omega)
    simpa [P] using this
  have hL_card : L.card = n := by
    have hdisj : Disjoint ({w} : Finset (Fin a))
        (univ.filter (fun i : Fin a => n + k ≤ i.val ∧ i.val < a)) := by
      rw [disjoint_left]
      intro i hi1 hi2
      simp only [mem_singleton, mem_filter, mem_univ, true_and] at hi1 hi2
      subst hi1
      dsimp only [w] at hi2
      omega
    have hunion : ({w} : Finset (Fin a)) ∪
        univ.filter (fun i : Fin a => n + k ≤ i.val ∧ i.val < a) = L := by
      ext i
      simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, L]
      constructor
      · rintro (rfl | ⟨h1, _⟩)
        · left; rfl
        · right; exact h1
      · rintro (h1 | h2)
        · left; exact Fin.ext h1
        · right; exact ⟨h2, i.isLt⟩
    rw [← hunion, card_union_of_disjoint hdisj, card_singleton,
      card_filter_fin_interval (by omega) le_rfl]
    omega
  have hwP : w ∈ P := by
    simp only [P, mem_filter, mem_univ, true_and, w]
    omega
  have hwL : w ∈ L := by
    simp [L, w]
  have hfirstL : first ∩ L = ∅ := by
    ext i
    simp only [mem_inter, first, L, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    omega
  have hPL : P ∩ L = {w} := by
    ext i
    simp only [mem_inter, P, L, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, w]
    omega
  have hfirstPL : (first ∪ P) ∩ L = {w} := by
    rw [union_inter_distrib_right, hfirstL, empty_union, hPL]
  have hPU_card : (P ∪ L).card = 2 * n - 1 := by
    have h := card_union_add_card_inter P L
    rw [hP_card, hL_card, hPL, card_singleton] at h
    omega
  let A : Finset (Fin a) := P \ first
  let A' : Finset (Fin a) := A.erase w
  have hwA : w ∈ A := by
    simp only [A, mem_sdiff, P, first, mem_filter, mem_univ, true_and, w]
    omega
  have hA_card : A.card = k := by
    have heq : A = univ.filter (fun i : Fin a => n ≤ i.val ∧ i.val < n + k) := by
      ext i
      simp only [A, mem_sdiff, P, first, mem_filter, mem_univ, true_and]
      omega
    rw [heq, card_filter_fin_interval (by omega) (by omega)]
    omega
  have hA'_card : A'.card = k - 1 := by
    rw [card_erase_of_mem hwA, hA_card]
  have hA'_sub : A' ⊆ P.erase w := by
    intro y hy
    rw [mem_erase] at hy ⊢
    exact ⟨hy.1, (mem_sdiff.mp hy.2).1⟩
  have hupd_first : ∀ p : Equiv.Perm (Fin a), update p x r first first = first := by
    intro p
    unfold update
    split_ifs <;> simp
  have hcur_eq : ∀ p : Equiv.Perm (Fin a),
      current p x r first [first, P] = update p x r first P := by
    intro p
    simp only [current, List.foldl_cons, List.foldl_nil, hupd_first]
  have htrig_iff : ∀ p : Equiv.Perm (Fin a),
      ((first ∩ sample p x P).card : ℝ) < (x : ℝ) / r ↔ A ⊆ sample p x P := by
    intro p
    rw [← Nat.lt_ceil, ← ht_def]
    have hpart : (first ∩ sample p x P).card + (A ∩ sample p x P).card = x := by
      have hdisj : Disjoint (first ∩ sample p x P) (A ∩ sample p x P) := by
        rw [disjoint_left]
        intro y hy1 hy2
        have h1 := (mem_inter.mp hy1).1
        have h2 := (mem_sdiff.mp (mem_inter.mp hy2).1).2
        exact h2 h1
      have hunion : (first ∩ sample p x P) ∪ (A ∩ sample p x P) = sample p x P := by
        ext y
        simp only [mem_union, mem_inter, A, mem_sdiff]
        constructor
        · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
        · intro hy
          by_cases hfy : y ∈ first
          · left; exact ⟨hfy, hy⟩
          · right; exact ⟨⟨sample_subset p x P hy, hfy⟩, hy⟩
      rw [← card_union_of_disjoint hdisj, hunion, card_sample, hP_card, min_eq_left hxn]
    have hAle : (A ∩ sample p x P).card ≤ A.card := card_le_card inter_subset_left
    constructor
    · intro hlt
      have hge : A.card ≤ (A ∩ sample p x P).card := by omega
      have heq : A ∩ sample p x P = A := eq_of_subset_of_card_le inter_subset_left hge
      rw [← heq]
      exact inter_subset_right
    · intro hsub
      have heq : A ∩ sample p x P = A := inter_eq_left.mpr hsub
      rw [heq, hA_card] at hpart
      omega
  have hcomp_inst := hcomp a first L [first, P] hfirst_card
    (by intro K hK; simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
        rcases hK with rfl | rfl; exact hfirst_card; exact hP_card)
    hL_card (Or.inl rfl)
  have hle := hcomp_inst.1
  set N_E : ℕ := (univ.filter (fun p : Equiv.Perm (Fin a) => A ⊆ sample p x P)).card
  set N_EW : ℕ := (univ.filter (fun p : Equiv.Perm (Fin a) =>
    A ⊆ sample p x P ∧ w ∈ sample p x L)).card
  have hact_sum : ∑ p : Equiv.Perm (Fin a),
      actual (current p x r first [first, P]) L = (N_E : ℚ) / (n : ℚ) := by
    have hterm : ∀ p : Equiv.Perm (Fin a),
        actual (current p x r first [first, P]) L =
          if A ⊆ sample p x P then (1 : ℚ) / (n : ℚ) else 0 := by
      intro p
      rw [hcur_eq, update, actual, hL_card]
      by_cases hA : A ⊆ sample p x P
      · rw [if_pos ((htrig_iff p).mpr hA), if_pos hA, hfirstPL, card_singleton]
        simp
      · rw [if_neg (mt (htrig_iff p).mp hA), if_neg hA, hfirstL, card_empty]
        simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one_div]
  have hest_sum : ∑ p : Equiv.Perm (Fin a),
      estimated p x (current p x r first [first, P]) L = (N_EW : ℚ) / (x : ℚ) := by
    have hterm : ∀ p : Equiv.Perm (Fin a),
        estimated p x (current p x r first [first, P]) L =
          if A ⊆ sample p x P ∧ w ∈ sample p x L then (1 : ℚ) / (x : ℚ) else 0 := by
      intro p
      rw [hcur_eq, update, estimated, card_sample, hL_card, min_eq_left hxn]
      by_cases hA : A ⊆ sample p x P
      · rw [if_pos ((htrig_iff p).mpr hA)]
        have hinter : (first ∪ P) ∩ sample p x L = ({w} : Finset (Fin a)) ∩ sample p x L := by
          have : (first ∪ P) ∩ sample p x L = ((first ∪ P) ∩ L) ∩ sample p x L := by
            ext y
            simp only [mem_inter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, sample_subset p x L h2⟩, h2⟩,
              fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
          rw [this, hfirstPL]
        rw [hinter]
        by_cases hw : w ∈ sample p x L
        · rw [if_pos ⟨hA, hw⟩]
          have : ({w} : Finset (Fin a)) ∩ sample p x L = {w} := by
            ext y; simp [hw]
          rw [this, card_singleton]; simp
        · rw [if_neg (by tauto)]
          have : ({w} : Finset (Fin a)) ∩ sample p x L = ∅ := by
            ext y; simp [hw]
          rw [this, card_empty]; simp
      · rw [if_neg (mt (htrig_iff p).mp hA), if_neg (by tauto)]
        have hinter : first ∩ sample p x L = ∅ := by
          ext y
          simp only [mem_inter, notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          have : y ∈ first ∩ L := mem_inter.mpr ⟨h1, sample_subset p x L h2⟩
          rw [hfirstL] at this
          exact notMem_empty y this
        rw [hinter, card_empty]; simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one_div]
  have hPcard_pos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin a)) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, avg, hact_sum, hest_sum] at hle
  have hle' : c₁ * ((N_EW : ℚ) / (x : ℚ)) ≤ (N_E : ℚ) / (n : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hPcard_pos)
    have hne : (Fintype.card (Equiv.Perm (Fin a)) : ℚ) ≠ 0 := ne_of_gt hPcard_pos
    rw [mul_assoc, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
    exact hmul
  have hA_iff : ∀ p : Equiv.Perm (Fin a),
      A ⊆ sample p x P ↔ w ∈ sample p x P ∧ A' ⊆ sample p x P := by
    intro p
    have hins : insert w A' = A := insert_erase hwA
    rw [← hins, insert_subset_iff]
  set N_F : ℕ := (univ.filter (fun p : Equiv.Perm (Fin a) =>
    w ∈ sample p x (P ∪ L) ∧ A' ⊆ sample p x P)).card
  have hNF_le_NEW : N_F ≤ N_EW := by
    apply card_le_card
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have hw_in_P : w ∈ sample p x P :=
      mem_sample_of_subset p x subset_union_left hwP hp.1
    have hw_in_L : w ∈ sample p x L :=
      mem_sample_of_subset p x subset_union_right hwL hp.1
    exact ⟨(hA_iff p).mpr ⟨hw_in_P, hp.2⟩, hw_in_L⟩
  have hNE_eq : N_E = (univ.filter (fun p : Equiv.Perm (Fin a) =>
      w ∈ sample p x P ∧ A' ⊆ sample p x P)).card := by
    dsimp only [N_E]
    congr 1; ext p; simp [hA_iff]
  have hdc_E := double_count_subset x P w A' hA'_sub
    (fun p => w ∈ sample p x P) (fun _ h => h)
    (fun σ hfix p => by
      have hPmap : P.map σ.toEmbedding = P :=
        map_eq_self_of_fix_compl (erase_subset w P) hfix
      have hσw : σ w = w := hfix w (notMem_erase w P)
      rw [mem_sample_comp_equiv, hPmap, hσw])
  have hdc_F := double_count_subset x P w A' hA'_sub
    (fun p => w ∈ sample p x (P ∪ L))
    (fun p h => mem_sample_of_subset p x subset_union_left hwP h)
    (fun σ hfix p => by
      have hPUmap : (P ∪ L).map σ.toEmbedding = P ∪ L :=
        map_eq_self_of_fix_compl (Subset.trans (erase_subset w P) subset_union_left) hfix
      have hσw : σ w = w := hfix w (notMem_erase w P)
      rw [mem_sample_comp_equiv, hPUmap, hσw])
  rw [← hNE_eq] at hdc_E
  have hwp := card_perm_mem_sample x P hwP
  rw [hP_card, min_eq_left hxn] at hwp
  have hwpu := card_perm_mem_sample x (P ∪ L) (mem_union_left L hwP)
  rw [hPU_card, min_eq_left (by omega)] at hwpu
  have hrel_w : n * (univ.filter (fun p : Equiv.Perm (Fin a) => w ∈ sample p x P)).card =
      (2 * n - 1) * (univ.filter (fun p : Equiv.Perm (Fin a) =>
        w ∈ sample p x (P ∪ L))).card := by
    rw [hwp, hwpu]
  have hchoose_pos : 0 < (P.erase w).card.choose A'.card := by
    apply Nat.choose_pos
    rw [card_erase_of_mem hwP, hP_card, hA'_card]
    omega
  have hchoose_x_pos : 0 < (min x P.card - 1).choose A'.card := by
    apply Nat.choose_pos
    rw [hP_card, min_eq_left hxn, hA'_card]
    omega
  have hrel_N : n * N_E = (2 * n - 1) * N_F := by
    have hmul : (P.erase w).card.choose A'.card * (n * N_E) =
        (P.erase w).card.choose A'.card * ((2 * n - 1) * N_F) := by
      calc (P.erase w).card.choose A'.card * (n * N_E)
          = n * ((P.erase w).card.choose A'.card * N_E) := by ring
        _ = n * ((min x P.card - 1).choose A'.card *
              (univ.filter (fun p : Equiv.Perm (Fin a) => w ∈ sample p x P)).card) := by
              rw [hdc_E]
        _ = (min x P.card - 1).choose A'.card *
              (n * (univ.filter (fun p : Equiv.Perm (Fin a) => w ∈ sample p x P)).card) := by
              ring
        _ = (min x P.card - 1).choose A'.card *
              ((2 * n - 1) * (univ.filter (fun p : Equiv.Perm (Fin a) =>
                w ∈ sample p x (P ∪ L))).card) := by
              rw [hrel_w]
        _ = (2 * n - 1) * ((min x P.card - 1).choose A'.card *
              (univ.filter (fun p : Equiv.Perm (Fin a) =>
                w ∈ sample p x (P ∪ L))).card) := by
              ring
        _ = (2 * n - 1) * ((P.erase w).card.choose A'.card * N_F) := by
              rw [← hdc_F]
        _ = (P.erase w).card.choose A'.card * ((2 * n - 1) * N_F) := by ring
    exact Nat.eq_of_mul_eq_mul_left hchoose_pos hmul
  have hNF_pos : 0 < N_F := by
    have hwpu_pos : 0 < (univ.filter (fun p : Equiv.Perm (Fin a) =>
        w ∈ sample p x (P ∪ L))).card := by
      by_contra h0
      push_neg at h0
      have h0' : (univ.filter (fun p : Equiv.Perm (Fin a) =>
          w ∈ sample p x (P ∪ L))).card = 0 := Nat.le_zero.mp h0
      rw [h0', mul_zero] at hwpu
      have hpos : 0 < Fintype.card (Equiv.Perm (Fin a)) * x :=
        Nat.mul_pos Fintype.card_pos hx0
      omega
    have hprod_pos : 0 < (P.erase w).card.choose A'.card * N_F := by
      rw [hdc_F]
      exact Nat.mul_pos hchoose_x_pos hwpu_pos
    exact Nat.pos_of_mul_pos_left hprod_pos
  have hNEW_pos : (0 : ℚ) < (N_EW : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hNF_pos hNF_le_NEW)
  have hNE_le_NEW : (n : ℚ) * (N_E : ℚ) ≤ (2 * (n : ℚ) - 1) * (N_EW : ℚ) := by
    have h1 : n * N_E ≤ (2 * n - 1) * N_EW := by
      rw [hrel_N]
      exact Nat.mul_le_mul_left _ hNF_le_NEW
    have h1q : ((n * N_E : ℕ) : ℚ) ≤ (((2 * n - 1) * N_EW : ℕ) : ℚ) := Nat.cast_le.mpr h1
    have h2n1 : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simpa [Nat.cast_mul, h2n1] using h1q
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx0
  have hstep1 : c₁ * (n : ℚ) * (N_EW : ℚ) ≤ (x : ℚ) * (N_E : ℚ) := by
    have hle'' : (c₁ * (N_EW : ℚ)) / (x : ℚ) ≤ (N_E : ℚ) / (n : ℚ) := by
      rwa [mul_div_assoc]
    have := (div_le_div_iff₀ hx_pos hn_pos).mp hle''
    linarith
  have hstep2 : c₁ * (n : ℚ) ^ 2 * (N_EW : ℚ) ≤
      (x : ℚ) * (2 * (n : ℚ) - 1) * (N_EW : ℚ) := by
    calc c₁ * (n : ℚ) ^ 2 * (N_EW : ℚ)
        = (n : ℚ) * (c₁ * (n : ℚ) * (N_EW : ℚ)) := by ring
      _ ≤ (n : ℚ) * ((x : ℚ) * (N_E : ℚ)) :=
          mul_le_mul_of_nonneg_left hstep1 (le_of_lt hn_pos)
      _ = (x : ℚ) * ((n : ℚ) * (N_E : ℚ)) := by ring
      _ ≤ (x : ℚ) * ((2 * (n : ℚ) - 1) * (N_EW : ℚ)) :=
          mul_le_mul_of_nonneg_left hNE_le_NEW (le_of_lt hx_pos)
      _ = (x : ℚ) * (2 * (n : ℚ) - 1) * (N_EW : ℚ) := by ring
  exact le_of_mul_le_mul_right hstep2 hNEW_pos

lemma part4 (a q : ℕ) (raw : Fin a → Fin q) (p : Equiv.Perm (Fin a)) (u v : Fin a)
    (h : (p.trans (sortedRank raw)) u < (p.trans (sortedRank raw)) v) :
    relabel p raw u ≤ relabel p raw v := by
  letI : LinearOrder (Slot a) := slotOrder raw
  let e := Fintype.orderIsoFinOfCardEq (Slot a) (k := a)
    (by rw [Fintype.card_congr slotEquiv, Fintype.card_fin])
  have hlt : e.symm (Slot.mk (p u)) < e.symm (Slot.mk (p v)) := h
  have hslot : Slot.mk (p u) < Slot.mk (p v) := e.symm.lt_iff_lt.mp hlt
  have hlex : toLex (raw (p u), p u) < toLex (raw (p v), p v) := hslot
  rw [Prod.Lex.lt_iff] at hlex
  rcases hlex with h1 | ⟨h1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq h1

lemma part5 (a q : ℕ) (p : Equiv.Perm (Fin a)) (f : (Fin a → Fin q) → ℚ) :
    (∑ raw, f (relabel p raw)) = ∑ hashes, f hashes :=
  Equiv.sum_comp (relabel p) f

lemma part6 (a q : ℕ) (raw : Fin a → Fin q) (f : Equiv.Perm (Fin a) → ℚ) :
    avg (fun p => f (p.trans (sortedRank raw))) = avg f := by
  unfold avg
  congr 1
  let e : Equiv.Perm (Fin a) ≃ Equiv.Perm (Fin a) :=
    { toFun := fun p => p.trans (sortedRank raw)
      invFun := fun p => p.trans (sortedRank raw).symm
      left_inv := fun p => by ext i; simp
      right_inv := fun p => by ext i; simp }
  exact Equiv.sum_comp e f

end OMA.P_mo_376746

theorem OMA.solution : type_of% @OMA.S_mo_376746.main :=
  ⟨OMA.P_mo_376746.part1,
   OMA.P_mo_376746.part2,
   OMA.P_mo_376746.part3,
   OMA.P_mo_376746.part4,
   OMA.P_mo_376746.part5,
   OMA.P_mo_376746.part6⟩
