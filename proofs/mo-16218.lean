import OMAStatements.S_mo_16218

open OMA.S_mo_16218

theorem OMA.solution : type_of% @OMA.S_mo_16218.main := by
  intro A _ T _ _ i m d hinj hrange hS
  -- part 1: cyclicity
  have h1 : ∀ t : T, ∃ g : Module.End A T, g (i 1) = t := by
    intro t
    obtain ⟨g, hg⟩ := hS T LinearMap.id LinearMap.id rfl (LinearMap.toSpanSingleton A T t)
    refine ⟨g, ?_⟩
    have := LinearMap.congr_fun hg 1
    simpa using this
  -- split ↔ summand of a power
  have hQZ : (∃ r : T →ₗ[A] A, r.comp i = LinearMap.id) ↔
      ∃ (n : ℕ) (j : A →ₗ[A] (Fin n → T)) (p : (Fin n → T) →ₗ[A] A),
        p.comp j = LinearMap.id := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨1, LinearMap.pi (fun _ => i), r.comp (LinearMap.proj 0), ?_⟩
      apply LinearMap.ext
      intro a
      have := LinearMap.congr_fun hr a
      simpa using this
    · rintro ⟨n, j, p, hp⟩
      choose h hh using fun k : Fin n => h1 (j 1 k)
      refine ⟨p.comp (LinearMap.pi h), ?_⟩
      apply LinearMap.ext_ring
      have e : (LinearMap.pi h) (i 1) = j 1 := by
        funext k
        simp [hh k]
      have := LinearMap.congr_fun hp 1
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
      rw [e, this]
  -- projective ↔ split
  have hPQ : Module.Projective (Module.End A T) T ↔
      ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id := by
    let π : Module.End A T →ₗ[Module.End A T] T := LinearMap.toSpanSingleton _ T (i 1)
    have hπ : ∀ g : Module.End A T, π g = g (i 1) := fun g => rfl
    constructor
    · intro hP
      have hsurj : Function.Surjective π := by
        intro t
        obtain ⟨g, hg⟩ := h1 t
        exact ⟨g, by rw [hπ, hg]⟩
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hsurj
      set φ : Module.End A T := σ (i 1) with hφdef
      have hφ1 : φ (i 1) = i 1 := by
        have := LinearMap.congr_fun hσ (i 1)
        simpa [hπ] using this
      have key : ∀ h : Module.End A T, h.comp i = 0 → h * φ = 0 := by
        intro h hh
        have h0 : h • (i 1) = 0 := by
          have := LinearMap.congr_fun hh 1
          simpa using this
        have : σ (h • i 1) = h • σ (i 1) := σ.map_smul h (i 1)
        rw [h0, map_zero] at this
        rw [hφdef, ← smul_eq_mul, ← this]
      have hmem : ∀ x : T, φ x ∈ LinearMap.range i := by
        intro x
        rw [hrange, LinearMap.mem_ker]
        funext k
        have hk := key ((LinearMap.proj k).comp d) (by
          apply LinearMap.ext
          intro a
          have : i a ∈ LinearMap.ker d := by rw [← hrange]; exact ⟨a, rfl⟩
          rw [LinearMap.mem_ker] at this
          simp [this])
        have := LinearMap.congr_fun hk x
        simpa using this
      let e := LinearEquiv.ofInjective i hinj
      let r : T →ₗ[A] A := e.symm.toLinearMap.comp (LinearMap.codRestrict _ φ hmem)
      have hr : ∀ y, i (r y) = φ y := by
        intro y
        have := LinearEquiv.ofInjective_apply (f := i) (h := hinj)
          (e.symm ⟨φ y, hmem y⟩)
        rw [LinearEquiv.apply_symm_apply] at this
        simp only [r, LinearMap.comp_apply, LinearEquiv.coe_coe]
        exact this.symm
      refine ⟨r, ?_⟩
      apply LinearMap.ext_ring
      apply hinj
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hr, hφ1]
    · rintro ⟨r, hr⟩
      let s : T →ₗ[Module.End A T] Module.End A T :=
        { toFun := fun t => r.smulRight t
          map_add' := by
            intro x y
            ext z
            simp [smul_add]
          map_smul' := by
            intro g t
            ext z
            simp }
      apply Module.Projective.of_split s π
      apply LinearMap.ext
      intro t
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hπ]
      show r (i 1) • t = t
      have := LinearMap.congr_fun hr 1
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, one_smul]
  exact ⟨h1, hPQ, hPQ.trans hQZ⟩
