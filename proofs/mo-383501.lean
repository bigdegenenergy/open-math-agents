import OMAStatements.S_mo_383501

open OMA.S_mo_383501

theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  classical
  intro A B M _ _ _ _ _ _ C _ _ p j r d h z u act onto ker dz hz self proj gen unorm action
  have expand (b : B) (hb : b ∈ Algebra.adjoin ℚ ({h} : Set B)) :
      ∃ (c : ℚ) (t : B), b = algebraMap ℚ _ c + h * t := by
    refine Algebra.adjoin_induction
      (p := fun x _ => ∃ (c : ℚ) (t : B), x = algebraMap ℚ _ c + h * t) ?_ ?_ ?_ ?_ hb
    · intro x hx
      have hx' : x = h := by simpa using hx
      subst x
      exact ⟨0, 1, by simp⟩
    · intro c
      exact ⟨c, 0, by simp⟩
    · rintro x y _ _ ⟨c, s, rfl⟩ ⟨e, t, rfl⟩
      refine ⟨c + e, s + t, ?_⟩
      rw [map_add]
      ring
    · rintro x y _ _ ⟨c, s, rfl⟩ ⟨e, t, rfl⟩
      refine ⟨c * e, algebraMap ℚ _ c * t + algebraMap ℚ _ e * s + h * s * t, ?_⟩
      rw [map_mul]
      ring
  have lift_exists x : ∃ a, p a = x ∧ Normalized r a := by
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨c, t, ht⟩ := expand _ (gen a)
    let v := t - d t • z
    have dv : d v = 0 := by simp [v, dz]
    have hv : h * v = h * t := by
      simp [v, mul_sub, Algebra.mul_smul_comm, hz]
    have pj : p (j v) = 0 := (ker _).mpr ⟨v, dv, rfl⟩
    refine ⟨a - j v, by simp [pj], c, ?_⟩
    rw [map_sub, self, hv, ht, add_sub_cancel_right]
  have norm_one : Normalized r 1 := ⟨1, by simp⟩
  have norm_mul a b (ha : Normalized r a) (hb : Normalized r b) :
      Normalized r (a * b) := by
    obtain ⟨c, hc⟩ := ha
    obtain ⟨e, he⟩ := hb
    exact ⟨c * e, by rw [map_mul, hc, he, map_mul]⟩
  have vanish a (ha : Normalized r a) b (hb : p b = 0) : p (a * b) = 0 := by
    obtain ⟨t, ht, rfl⟩ := (ker _).mp hb
    obtain ⟨c, hc⟩ := ha
    have hpj : p (j t) = 0 := (ker _).mpr ⟨t, ht, rfl⟩
    rw [proj, hc, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
    simp [hpj]
  have respect a (ha : Normalized r a) b b' (hb : p b = p b') :
      p (a * b) = p (a * b') := by
    have hzero : p (b - b') = 0 := by rw [map_sub, hb, sub_self]
    have hv := vanish a ha (b - b') hzero
    rw [mul_sub, map_sub, sub_eq_zero] at hv
    exact hv
  let lift x := Classical.choose (lift_exists x)
  have plift x : p (lift x) = x := (Classical.choose_spec (lift_exists x)).1
  have nlift x : Normalized r (lift x) := (Classical.choose_spec (lift_exists x)).2
  let μ x y := p (lift x * lift y)
  have rule : ProductRule p r μ := by
    intro a ha b
    change p (lift (p a) * lift (p b)) = p (a * b)
    calc
      _ = p (lift (p b) * lift (p a)) := by rw [mul_comm]
      _ = p (lift (p b) * a) := respect _ (nlift _) _ _ (plift _)
      _ = p (a * lift (p b)) := by rw [mul_comm]
      _ = p (a * b) := respect _ ha _ _ (plift _)
  refine ⟨lift_exists, μ, ⟨rule, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [← plift x, rule 1 norm_one, one_mul]
  · intro x y
    change p (lift x * lift y) = p (lift y * lift x)
    rw [mul_comm]
  · intro x y w
    change μ (p (lift x * lift y)) w = μ x (p (lift y * lift w))
    rw [← plift w, rule _ (norm_mul _ _ (nlift _) (nlift _)),
      ← plift x, rule _ (nlift _), mul_assoc]
    simp only [plift]
  · intro x y w
    have hsum : y + w = p (lift y + lift w) := by simp [plift]
    rw [hsum, ← plift x, rule _ (nlift _), mul_add, map_add, ← plift y,
      ← plift w, rule _ (nlift _), rule _ (nlift _)]
    simp only [plift]
  · intro x q y
    have hsmul : q • y = p (q • lift y) := by simp [plift]
    rw [hsmul, ← plift x, rule _ (nlift _), Algebra.mul_smul_comm, map_smul,
      ← plift y, rule _ (nlift _)]
    simp only [plift]
  · intro c y
    rw [← plift y, rule _ (unorm c), action]
  · intro f hf
    funext x y
    rw [← plift x, ← plift y, hf.1 _ (nlift _), rule _ (nlift _)]
