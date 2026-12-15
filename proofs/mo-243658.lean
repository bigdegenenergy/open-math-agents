import OMAStatements.S_mo_243658

-- Credit: @bigdegenenergy.

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_243658.main := by
  classical
  intro G _ _ n hn H S ε hε hK hprod
  intro V _ _ π v
  letI := Fintype.ofFinite G
  let m := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmul (a b : G) (x : V) : π (a * b) x = π a (π b x) := by
    rw [map_mul]
    rfl
  -- Average the orbit to obtain a fixed vector independent of the displacement bound.
  let w := ((m : ℂ)⁻¹) • ∑ g : G, π g v
  refine ⟨w, ?_, ?_⟩
  · intro k
    dsimp only [w]
    rw [LinearIsometryEquiv.map_smul, map_sum]
    simp only [← hmul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g : G => π g v)
  · intro δ hδ
    have hsub (i : Fin n) (a : H i) : ‖π (a : G) v - v‖ ≤ 2 * (δ / ε) := by
      obtain ⟨u, hu, hub⟩ := hK i V (π.comp (H i).subtype) v
      have hgen : ∀ s ∈ S i, ‖(π.comp (H i).subtype) s v - v‖ ≤ δ := by
        intro s hs
        exact hδ (s : G) (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ hs⟩)
      have hu' : π (a : G) u = u := hu a
      have hbound : ‖v - u‖ ≤ δ / ε :=
        (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hub δ hgen)
      have heq : ‖π (a : G) v - u‖ = ‖v - u‖ := by
        calc
          ‖π (a : G) v - u‖ = ‖π (a : G) (v - u)‖ := by rw [map_sub, hu']
          _ = ‖v - u‖ := (π (a : G)).norm_map _
      calc
        ‖π (a : G) v - v‖ ≤ ‖π (a : G) v - u‖ + ‖u - v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * (δ / ε) := by rw [heq, norm_sub_rev u v]; linarith
    -- Displacements add along an ordered product of isometries.
    have hlist (l : List G) (hl : ∀ a ∈ l, ‖π a v - v‖ ≤ 2 * (δ / ε)) :
        ‖π l.prod v - v‖ ≤ (l.length : ℝ) * (2 * (δ / ε)) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        rw [List.prod_cons, hmul, List.length_cons, Nat.cast_succ]
        calc
          ‖π a (π l.prod v) - v‖ ≤ ‖π a (π l.prod v) - π a v‖ + ‖π a v - v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖π l.prod v - v‖ + ‖π a v - v‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
          _ ≤ ((l.length : ℝ) + 1) * (2 * (δ / ε)) := by rw [add_mul, one_mul]; exact add_le_add ht ha
    have hall (g : G) : ‖π g v - v‖ ≤ (n : ℝ) * (2 * (δ / ε)) := by
      obtain ⟨h, rfl⟩ := hprod g
      have hb (a : G) (ha : a ∈ List.ofFn (fun i => (h i : G))) : ‖π a v - v‖ ≤ 2 * (δ / ε) := by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact hsub i (h i)
      simpa only [List.length_ofFn] using hlist _ hb
    have hv : (m : ℂ)⁻¹ • (∑ _g : G, v) = v := by
      rw [Finset.sum_const, Finset.card_univ]
      change (m : ℂ)⁻¹ • (m • v) = v
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hmC, one_smul]
    have hw : ‖v - w‖ ≤ (n : ℝ) * (2 * (δ / ε)) := by
      rw [norm_sub_rev, ← hv, show w = (m : ℂ)⁻¹ • (∑ g : G, π g v) from rfl,
        ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast]
      calc
        (m : ℝ)⁻¹ * ‖∑ g : G, (π g v - v)‖ ≤
            (m : ℝ)⁻¹ * ∑ g : G, ‖π g v - v‖ := by
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hmR.le)
        _ ≤ (m : ℝ)⁻¹ * ∑ _g : G, (n : ℝ) * (2 * (δ / ε)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => hall g)) (inv_nonneg.mpr hmR.le)
        _ = (n : ℝ) * (2 * (δ / ε)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change (m : ℝ)⁻¹ * ((m : ℝ) * _) = _
          rw [← mul_assoc, inv_mul_cancel₀ hmR.ne', one_mul]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      (ε / (2 * (n : ℝ))) * ‖v - w‖ ≤
          (ε / (2 * (n : ℝ))) * ((n : ℝ) * (2 * (δ / ε))) := by
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ = δ := by field_simp
