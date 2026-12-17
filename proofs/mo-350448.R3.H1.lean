import OMAReductions.R_mo_350448_R3

-- Credit: @bigdegenenergy

open OMA.S_mo_350448

theorem OMA.solution : OMA.R_mo_350448_R3.H1 := by
  classical
  intro F _ _ htwo
  let e : F ↪ Multiplicative (F × F) :=
    ⟨fun x => Multiplicative.ofAdd (x, x ^ 2), by
      intro x y h
      exact congrArg (fun p : Multiplicative (F × F) => (Multiplicative.toAdd p).1) h⟩
  refine ⟨Finset.univ.map e, by simp, ?_⟩
  intro a ha b hb c hc d hd _ hac had _ _ _ h
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hd
  have hsum : x + y = z + w :=
    congrArg (fun p : Multiplicative (F × F) => (Multiplicative.toAdd p).1) h
  have hsq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 :=
    congrArg (fun p : Multiplicative (F × F) => (Multiplicative.toAdd p).2) h
  have hprod : x * y = z * w := by
    apply mul_left_cancel₀ htwo
    linear_combination (x + y + z + w) * hsum - hsq
  -- The equal sums and products make x a root of (T - z)(T - w).
  have hroot : (x - z) * (x - w) = 0 := by
    linear_combination x * hsum - hprod
  rcases mul_eq_zero.mp hroot with hxz | hxw
  · exact hac (congrArg e (sub_eq_zero.mp hxz))
  · exact had (congrArg e (sub_eq_zero.mp hxw))
