import OMAStatements.S_mo_285042

open OMA.S_mo_285042

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _
    j δ edge ev E W d q P Q hEv hCoprime hF hB hL hq hE0 hStep hEdge hExact
  obtain ⟨r, s, hBezout⟩ := hCoprime
  have hV (v : V) : P • v = 0 := by
    apply hEv
    rw [ev.map_smul, hF, map_zero]
  have hDiff (n : ℕ) (hn : n < i) : d n = 0 := by
    apply LinearMap.ext
    intro x
    change d n x = 0
    have hx : P • x = 0 := by
      apply Subtype.ext
      exact hV x.val
    have hP : P • d n x = 0 := by
      rw [← (d n).map_smul, hx, map_zero]
    have hQ : Q • d n x = 0 := by
      obtain ⟨z, hz⟩ := hq n hn (d n x)
      have hz0 : Q • z = 0 := by
        apply Subtype.ext
        exact hL n hn z.val
      rw [← hz, ← (q n).map_smul, hz0, map_zero]
    calc
      d n x = (r * P + s * Q) • d n x := by rw [hBezout, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, hP, hQ, smul_zero, smul_zero, add_zero]
  have hMem : ∀ n ≤ i, ∀ v : V, v ∈ E n := by
    intro n
    induction n with
    | zero =>
        intro _ v
        rw [hE0]
        exact Submodule.mem_top
    | succ n ih =>
        intro hn v
        have hlt : n < i := Nat.lt_of_succ_le hn
        exact (hStep n hlt v).2 ⟨ih (Nat.le_of_lt hlt) v, by rw [hDiff n hlt, LinearMap.zero_apply]⟩
  have hSurj : Function.Surjective edge := fun v => (hEdge v).1 (hMem i le_rfl v)
  refine ⟨hDiff, hSurj, ?_⟩
  intro v
  obtain ⟨y, hy⟩ := hSurj v
  have hLift : δ (s • (Q • y)) = 0 := by
    rw [δ.map_smul, δ.map_smul, hB, smul_zero]
  obtain ⟨a, ha⟩ := (hExact _).1 hLift
  refine ⟨a, ?_⟩
  change edge (j a) = v
  rw [ha, edge.map_smul, edge.map_smul, hy]
  calc
    s • (Q • v) = (r * P + s * Q) • v := by
      rw [add_smul, mul_smul, mul_smul, hV, smul_zero, zero_add]
    _ = v := by rw [hBezout, one_smul]
