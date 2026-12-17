import OMAStatements.S_mo_280855

open OMA.S_mo_280855

namespace OMA.P_mo_280855

variable {I : Type} [Fintype I]

lemma pivot_some {f : (I → ℂ) →ₗ[ℂ] ℂ} {v : I → I → ℂ} {j : I}
    (h : pivot f v = some j) : f (v j) ≠ 0 := by
  unfold pivot at h
  have := List.find?_some h
  simpa using this

lemma pivot_none {f : (I → ℂ) →ₗ[ℂ] ℂ} {v : I → I → ℂ}
    (h : pivot f v = none) (j : I) : f (v j) = 0 := by
  unfold pivot at h
  rw [List.find?_eq_none] at h
  have := h j (Finset.mem_toList.2 (Finset.mem_univ j))
  simpa using this

lemma clearAt_apply (f : (I → ℂ) →ₗ[ℂ] ℂ) (p x : I → ℂ) :
    clearAt f p x = x - f x • ((f p)⁻¹ • p) := by
  simp [clearAt]

lemma span_clear (f : (I → ℂ) →ₗ[ℂ] ℂ) (v : I → I → ℂ) (j : I) (hj : f (v j) ≠ 0) :
    Submodule.span ℂ (Set.range (clearAt f (v j) ∘ v)) =
      Submodule.span ℂ (Set.range v) ⊓ LinearMap.ker f := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show _ ∈ Submodule.span ℂ (Set.range v) ⊓ LinearMap.ker f
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [Function.comp_apply, clearAt_apply]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
    · rw [Function.comp_apply, clearAt_apply, LinearMap.mem_ker, map_sub, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hj, mul_one, sub_self]
  · intro x hx
    obtain ⟨hx, hfx⟩ := Submodule.mem_inf.1 hx
    have hx' : clearAt f (v j) x = x := by
      rw [clearAt_apply, LinearMap.mem_ker.1 hfx, zero_smul, sub_zero]
    rw [Set.range_comp, ← Submodule.map_span, ← hx']
    exact Submodule.mem_map_of_mem hx

lemma span_cut (v : I → I → ℂ) (f : (I → ℂ) →ₗ[ℂ] ℂ) :
    Submodule.span ℂ (Set.range (cut v f)) =
      Submodule.span ℂ (Set.range v) ⊓ LinearMap.ker f := by
  rcases h : pivot f v with _ | j
  · have hc : cut v f = v := by simp [cut, h]
    rw [hc]
    refine (inf_eq_left.2 ?_).symm
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact pivot_none h k
  · have hc : cut v f = clearAt f (v j) ∘ v := by simp [cut, h]
    rw [hc]
    exact span_clear f v j (pivot_some h)

lemma mem_span_foldl (fs : List ((I → ℂ) →ₗ[ℂ] ℂ)) (v : I → I → ℂ) (x : I → ℂ) :
    x ∈ Submodule.span ℂ (Set.range (fs.foldl cut v)) ↔
      x ∈ Submodule.span ℂ (Set.range v) ∧ ∀ f ∈ fs, f x = 0 := by
  induction fs generalizing v with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons, ih, span_cut, Submodule.mem_inf, LinearMap.mem_ker]
    simp [and_assoc]

lemma collect_spec (l : List I) (v : I → I → ℂ) (h : ∀ j i, i ∉ l → v j i = 0) :
    LinearIndepOn ℂ id (collect l v : Set (I → ℂ)) ∧
      Submodule.span ℂ (collect l v : Set (I → ℂ)) = Submodule.span ℂ (Set.range v) := by
  induction l generalizing v with
  | nil =>
    have hv : ∀ j, v j = 0 := fun j => funext fun i => h j i (by simp)
    refine ⟨by simp [collect], ?_⟩
    simp only [collect, Finset.coe_empty, Submodule.span_empty]
    exact (Submodule.span_eq_bot.2 (by rintro _ ⟨j, rfl⟩; exact hv j)).symm
  | cons i l ih =>
    rcases hp : pivot (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) v with _ | j
    · have hc : collect (i :: l) v = collect l v := by simp [collect, hp]
      rw [hc]
      apply ih
      intro j k hk
      by_cases hki : k = i
      · subst hki
        simpa using pivot_none hp j
      · exact h j k (by simp [hki, hk])
    · have hc : collect (i :: l) v =
          insert (v j) (collect l (clearAt (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ∘ v)) := by
        simp [collect, hp]
      have hj : (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ≠ 0 := pivot_some hp
      have hsp := span_clear (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) v j hj
      have hmem : ∀ k, (clearAt (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ∘ v) k ∈
          Submodule.span ℂ (Set.range (clearAt (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ∘ v)) :=
        fun k => Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨ih1, ih2⟩ := ih (clearAt (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ∘ v) (by
        intro k m hm
        by_cases hmi : m = i
        · subst hmi
          have h2 := hmem k
          rw [hsp] at h2
          simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 h2).2
        · have hm' : m ∉ i :: l := by simp [hmi, hm]
          simp [clearAt_apply, h k m hm', h j m hm'])
      rw [hc, Finset.coe_insert]
      have hnot : v j ∉ Submodule.span ℂ
          (collect l (clearAt (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ∘ v) : Set (I → ℂ)) := by
        rw [ih2, hsp]
        intro hm
        exact hj (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hm).2)
      refine ⟨ih1.id_insert hnot, ?_⟩
      rw [Submodule.span_insert, ih2]
      apply le_antisymm
      · refine sup_le ?_ (hsp.le.trans inf_le_left)
        rw [Submodule.span_le]
        rintro _ rfl
        exact Submodule.subset_span ⟨j, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hk : v k = (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v k) •
            (((LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j))⁻¹ • v j) +
            (clearAt (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) (v j) ∘ v) k := by
          rw [Function.comp_apply, clearAt_apply]
          abel
        rw [hk]
        exact Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (hmem k)

end OMA.P_mo_280855

theorem OMA.solution : type_of% @OMA.S_mo_280855.main := by
  intro n μ _
  obtain ⟨h1, h2⟩ := OMA.P_mo_280855.collect_spec (Finset.univ : Finset (Word μ n)).toList
    (((Finset.univ : Finset (Constraint μ n)).toList.map (traceEq μ n)).foldl cut (young μ n))
    (fun j i hi => absurd (Finset.mem_toList.2 (Finset.mem_univ i)) hi)
  refine ⟨h1, h2.trans ?_⟩
  ext x
  rw [OMA.P_mo_280855.mem_span_foldl]
  rw [Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr Iff.rfl ⟨fun h c => ?_, fun h f hf => ?_⟩
  · exact LinearMap.mem_ker.2 (h _ (List.mem_map.2 ⟨c, Finset.mem_toList.2 (Finset.mem_univ c), rfl⟩))
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hf
    exact LinearMap.mem_ker.1 (h c)
