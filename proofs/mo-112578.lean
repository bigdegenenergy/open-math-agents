import OMAStatements.S_mo_112578

open OMA.S_mo_112578

theorem OMA.solution : type_of% @OMA.S_mo_112578.main := by
  intro W S D X P L _ _ _ _ a u v V i j χ cls add z U dbl twice br rel deg
  intro dbl_inj represent U_zero dbl_zero U_add dbl_add U_dbl U_br
  intro br_left br_right cls_u cls_v V_boundary χ_boundary extend glue rel_four deg_rel
  have bracket (x y : L) : U (br x y) = dbl (dbl (br x y)) := by
    rw [U_br, br_left, br_right]
  have sum (l : List (L × L)) :
      U (l.foldr (fun b t => add (br b.1 b.2) t) z) =
        dbl (dbl (l.foldr (fun b t => add (br b.1 b.2) t) z)) := by
    induction l with
    | nil => simpa only [List.foldr_nil, U_zero, dbl_zero]
    | cons b l ih =>
      rw [List.foldr_cons, U_add, bracket, ih, dbl_add, dbl_add]
  have scale (x : P) : U x = dbl (dbl x) := by
    obtain ⟨l, hl⟩ := represent x
    apply dbl_inj
    rw [← U_dbl, hl]
    exact sum l
  have same_class : cls (a.comp v) = cls (u.comp a) := by
    rw [cls_v, cls_u, scale]
  have boundary (s : S) : (χ.comp V) (i s) = j ((a.comp v) s) := by
    change χ (V (i s)) = j (a (v s))
    rw [V_boundary, χ_boundary]
  obtain ⟨e, e_boundary, e_rel⟩ :=
    extend (χ.comp V) (a.comp v) (u.comp a) boundary same_class
  obtain ⟨F, F_w, F_d⟩ := glue (j.comp u) e e_boundary
  have on_w (w : W) : F (j w) = j (u w) := F_w w
  have on_d : F.comp χ = e := ContinuousMap.ext F_d
  refine ⟨F, ?_, on_w⟩
  rw [deg_rel F (fun w => ⟨u w, on_w w⟩), on_d, e_rel, rel_four]
