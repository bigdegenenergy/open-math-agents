import OMAStatements.S_mo_55149

open OMA.S_mo_55149

namespace OMA.P_mo_55149

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

lemma mulA_def (x y : A L) : mulA x y =
    ((x.1.1 * y.1.1, x.1.1 * y.1.2 + x.1.2 * y.1.1 + x.1.2 * y.1.2),
      x.1.1 • y.2 + y.1.1 • x.2 + ⁅x.2, y.2⁆) := by
  obtain ⟨⟨a, b⟩, l⟩ := x
  obtain ⟨⟨c, d⟩, m⟩ := y
  rfl

lemma algAut_ext {φ ψ : AlgAut L} (h : ∀ x, φ.toLinEquiv x = ψ.toLinEquiv x) : φ = ψ := by
  obtain ⟨f, hf⟩ := φ
  obtain ⟨g, hg⟩ := ψ
  have : f = g := LinearEquiv.ext h
  subst this
  rfl

def symm' (φ : AlgAut L) : AlgAut L where
  toLinEquiv := φ.toLinEquiv.symm
  map_mul' := by
    intro x y
    apply φ.toLinEquiv.injective
    rw [φ.map_mul']
    simp

lemma inl_add (l m : L) : (inl (l + m) : A L) = inl l + inl m := by
  simp [inl]

lemma inl_smul (c : ℝ) (l : L) : (inl (c • l) : A L) = c • inl l := by
  simp [inl]

lemma sq_zero_eq {x : A L} (h : mulA x x = 0) : x = inl x.2 := by
  obtain ⟨⟨c, d⟩, m⟩ := x
  rw [mulA_def] at h
  have h1 := congrArg (fun p : A L => p.1.1) h
  have h2 := congrArg (fun p : A L => p.1.2) h
  simp only [Prod.fst_zero] at h1 h2
  have hc : c = 0 := mul_self_eq_zero.mp h1
  subst hc
  have hd : d = 0 := mul_self_eq_zero.mp (by simpa using h2)
  subst hd
  rfl

lemma map_inl (φ : AlgAut L) (l : L) :
    φ.toLinEquiv (inl l) = inl ((φ.toLinEquiv (inl l)).2) := by
  apply sq_zero_eq
  have h0 : mulA (inl l) (inl l) = (0 : A L) := by
    rw [mulA_def]; simp [inl]
  rw [← φ.map_mul', h0, map_zero]

lemma one_mul' (y : A L) : mulA (e1 L) y = y := by
  rw [mulA_def]; simp [e1]

lemma mul_one' (y : A L) : mulA y (e1 L) = y := by
  rw [mulA_def]; simp [e1]

lemma map_e1 (φ : AlgAut L) : φ.toLinEquiv (e1 L) = e1 L := by
  obtain ⟨y, hy⟩ := φ.toLinEquiv.surjective (e1 L)
  have := φ.map_mul' (e1 L) y
  rw [one_mul', hy, mul_one'] at this
  exact this.symm

lemma map_e2 [Nontrivial L] (φ : AlgAut L) : φ.toLinEquiv (e2 L) = e2 L := by
  obtain ⟨l0, hl0⟩ := exists_ne (0 : L)
  have hw := map_inl φ l0
  have hm : (φ.toLinEquiv (inl l0)).2 ≠ 0 := by
    intro h
    apply hl0
    have h' : φ.toLinEquiv (inl l0) = φ.toLinEquiv 0 := by
      rw [hw, h, map_zero]; rfl
    have := φ.toLinEquiv.injective h'
    exact congrArg Prod.snd this
  have hv0 : φ.toLinEquiv (e2 L) ≠ 0 := by
    intro h
    have h' : φ.toLinEquiv (e2 L) = φ.toLinEquiv 0 := by rw [h, map_zero]
    have := congrArg (fun p : A L => p.1.2) (φ.toLinEquiv.injective h')
    simp [e2] at this
  have hee : mulA (e2 L) (e2 L) = e2 L := by rw [mulA_def]; simp [e2]
  have h1 : mulA (e2 L) (inl l0) = 0 := by rw [mulA_def]; simp [e2, inl]
  have h2 : mulA (inl l0) (e2 L) = 0 := by rw [mulA_def]; simp [e2, inl]
  have k1 := φ.map_mul' (e2 L) (inl l0)
  have k2 := φ.map_mul' (inl l0) (e2 L)
  have k3 := φ.map_mul' (e2 L) (e2 L)
  rw [h1, map_zero, hw] at k1
  rw [h2, map_zero, hw] at k2
  rw [hee] at k3
  generalize (φ.toLinEquiv (inl l0)).2 = m at k1 k2 hm
  generalize φ.toLinEquiv (e2 L) = v at k1 k2 k3 hv0 ⊢
  obtain ⟨⟨a, b⟩, l⟩ := v
  have k1' := congrArg Prod.snd k1
  have k2' := congrArg Prod.snd k2
  rw [mulA_def] at k1' k2'
  simp only [inl, zero_smul, add_zero, zero_add, Prod.snd_zero] at k1' k2'
  rw [← lie_skew] at k2'
  have ha2 : (a + a) • m = 0 := by
    rw [add_smul]
    calc a • m + a • m = (a • m + ⁅l, m⁆) + (a • m + -⁅l, m⁆) := by abel
      _ = 0 := by rw [← k1', ← k2', add_zero]
  have ha : a = 0 := by
    rcases smul_eq_zero.mp ha2 with h | h
    · linarith
    · exact absurd h hm
  subst ha
  rw [mulA_def] at k3
  have k3b := congrArg (fun p : A L => p.1.2) k3
  have k3l := congrArg Prod.snd k3
  simp only [zero_mul, zero_add, zero_smul, lie_self, add_zero] at k3b k3l
  subst k3l
  have hb : b ≠ 0 := by
    rintro rfl
    exact hv0 rfl
  have hb1 : b = 1 := by
    have : b * (b - 1) = 0 := by ring_nf; nlinarith [k3b]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hb
    · linarith
  subst hb1
  rfl

def toLieHom (φ : AlgAut L) : L →ₗ⁅ℝ⁆ L where
  toFun l := (φ.toLinEquiv (inl l)).2
  map_add' l m := by simp [inl_add]
  map_smul' c l := by simp [inl_smul]
  map_lie' {l m} := by
    have : (inl ⁅l, m⁆ : A L) = mulA (inl l) (inl m) := by rw [mulA_def]; simp [inl]
    show (φ.toLinEquiv (inl ⁅l, m⁆)).2 = ⁅(φ.toLinEquiv (inl l)).2, (φ.toLinEquiv (inl m)).2⁆
    rw [this, φ.map_mul', map_inl φ l, map_inl φ m, mulA_def]
    simp [inl]

def toLie (φ : AlgAut L) : L ≃ₗ⁅ℝ⁆ L :=
  { toLieHom φ with
    invFun := fun l => (φ.toLinEquiv.symm (inl l)).2
    left_inv := by
      intro l
      show (φ.toLinEquiv.symm (inl (φ.toLinEquiv (inl l)).2)).2 = l
      rw [← map_inl φ l]
      simp [inl]
    right_inv := by
      intro m
      have h : φ.toLinEquiv.symm (inl m) = inl (φ.toLinEquiv.symm (inl m)).2 :=
        map_inl (symm' φ) m
      show (φ.toLinEquiv (inl (φ.toLinEquiv.symm (inl m)).2)).2 = m
      rw [← h]
      simp [inl] }

def ofLie (ψ : L ≃ₗ⁅ℝ⁆ L) : AlgAut L where
  toLinEquiv := (LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr ψ.toLinearEquiv
  map_mul' x y := by
    rw [mulA_def, mulA_def]
    simp [LinearEquiv.prodCongr_apply]
    exact LieEquiv.map_lie ψ _ _

def eqv [Nontrivial L] : AlgAut L ≃ (L ≃ₗ⁅ℝ⁆ L) where
  toFun := toLie
  invFun := ofLie
  left_inv φ := by
    apply algAut_ext
    rintro ⟨⟨a, b⟩, l⟩
    have hx : ((⟨a, b⟩, l) : A L) = a • e1 L + b • e2 L + inl l := by simp [e1, e2, inl]
    have hφ : φ.toLinEquiv ((a, b), l) = ((a, b), (φ.toLinEquiv (inl l)).2) := by
      rw [hx, map_add, map_add, map_smul, map_smul, map_e1, map_e2, map_inl φ l]
      simp [e1, e2, inl]
    rw [hφ]
    rfl
  right_inv ψ := by
    apply LieEquiv.ext
    intro l
    rfl

end OMA.P_mo_55149

open OMA.P_mo_55149
theorem OMA.solution : type_of% @OMA.S_mo_55149.main := by
  intro L _ _ _
  refine ⟨eqv, ?_, ?_, ?_⟩
  · intro φ ψ
    apply LieEquiv.ext
    intro l
    show ((φ.comp ψ).toLinEquiv (inl l)).2 = (ψ.toLinEquiv (inl (φ.toLinEquiv (inl l)).2)).2
    rw [← map_inl φ l]
    rfl
  · intro φ
    exact ⟨map_e1 φ, map_e2 φ⟩
  · intro ψ
    refine ⟨eqv.symm ψ, ⟨eqv.apply_symm_apply ψ, fun l => rfl⟩, ?_⟩
    rintro φ ⟨h, -⟩
    rw [← h]
    exact (eqv.symm_apply_apply φ).symm
