import OMAStatements.S_mo_204074

open OMA.S_mo_204074

namespace OMA.P_mo_204074

open scoped InnerProductSpace

lemma gram_isometry {n d : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : Matrix.gram ℝ x = Matrix.gram ℝ y) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ i, U (x i) = y i := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let A : (Fin n → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ x
  let B : (Fin n → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ y
  have hn (c : Fin n → ℝ) : ‖A c‖ = ‖B c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪∑ i, c i • x i, ∑ i, c i • x i⟫_ℝ =
      ⟪∑ i, c i • y i, ∑ i, c i • y i⟫_ℝ
    rw [← Matrix.star_dotProduct_gram_mulVec, ← Matrix.star_dotProduct_gram_mulVec, h]
  have hk : A.ker ≤ B.ker := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply norm_eq_zero.mp
    rw [← hn c, hc, norm_zero]
  let f : A.range →ₗ[ℝ] E :=
    (A.ker.liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hf (c : Fin n → ℝ) : f ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    simp [f]
  let L : A.range →ₗᵢ[ℝ] E :=
    { toLinearMap := f
      norm_map' := by
        rintro ⟨v, ⟨c, rfl⟩⟩
        change ‖f ⟨A c, _⟩‖ = ‖A c‖
        rw [hf, hn] }
  let U := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective L.extend.injective)
  refine ⟨U, fun i => ?_⟩
  let c : Fin n → ℝ := Pi.single i 1
  have ha : A c = x i := by simp [A, c]
  have hb : B c = y i := by simp [B, c]
  rw [← ha, ← hb]
  change L.extend (A c) = B c
  exact (L.extend_apply ⟨A c, LinearMap.mem_range_self A c⟩).trans (hf c)

def orbit {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {m | ∃ p : Equiv.Perm (Fin n), m = Matrix.gram ℝ (x ∘ p)}

lemma gram_perm {n d : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : Matrix.gram ℝ x = Matrix.gram ℝ y) (p : Equiv.Perm (Fin n)) :
    Matrix.gram ℝ (x ∘ p) = Matrix.gram ℝ (y ∘ p) := by
  ext i j
  exact congrArg (fun m : Matrix (Fin n) (Fin n) ℝ => m (p i) (p j)) h

lemma orbit_eq {n d : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (p : Equiv.Perm (Fin n)) (h : Matrix.gram ℝ (x ∘ p) = Matrix.gram ℝ y) :
    orbit x = orbit y := by
  ext m
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.trans p.symm, ?_⟩
    have hh := gram_perm h (q.trans p.symm)
    convert hh using 2
    ext i
    simp
  · rintro ⟨q, rfl⟩
    exact ⟨q.trans p, (gram_perm h q).symm⟩

end OMA.P_mo_204074

open OMA.P_mo_204074

theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  classical
  intro n d
  have hn (x : Fin n → EuclideanSpace ℝ (Fin d)) : (orbit x).Nonempty :=
    ⟨Matrix.gram ℝ x, Equiv.refl _, rfl⟩
  let select (s : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    if hs : s.Nonempty then Classical.choose hs else 0
  let normal := fun (x : Fin n → EuclideanSpace ℝ (Fin d)) => select (orbit x)
  have hm (x) : normal x ∈ orbit x := by
    exact (by simpa [normal, select, hn] using Classical.choose_spec (hn x))
  refine ⟨normal, hm, fun x y => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨p, hp⟩ := hm x
    obtain ⟨q, hq⟩ := hm y
    have hg : Matrix.gram ℝ (x ∘ p) = Matrix.gram ℝ (y ∘ q) :=
      hp.symm.trans (h.trans hq)
    obtain ⟨U, hU⟩ := gram_isometry hg
    refine ⟨q.symm.trans p, U, fun i => ?_⟩
    simpa using hU (q.symm i)
  · rintro ⟨p, U, hU⟩
    have h : Matrix.gram ℝ (x ∘ p) = Matrix.gram ℝ y := by
      ext i j
      simp only [Matrix.gram_apply, Function.comp_apply, ← hU i, ← hU j,
        LinearIsometryEquiv.inner_map_map]
    have he := orbit_eq p h
    exact congrArg select he
