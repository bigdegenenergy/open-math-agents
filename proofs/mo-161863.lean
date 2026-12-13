import OMAStatements.S_mo_161863

open OMA.S_mo_161863

theorem OMA.solution : type_of% @OMA.S_mo_161863.main := by
  intro X _ _ 𝒰 P hP
  have hfix (x : X) : P (P x) = P x :=
    congrArg (fun f : X →L[ℝ] X => f x) hP
  let F : boundedSeq X →ₗ[ℝ] boundedSeq X :=
    { toFun := fun x => ⟨fun n => P (x.1 n), by
        obtain ⟨C, hC⟩ := x.property
        exact ⟨‖P‖ * C, fun n => P.le_opNorm_of_le (hC n)⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        exact P.map_add (x.1 n) (y.1 n)
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        exact P.map_smul c (x.1 n) }
  have hF (x : boundedSeq X) (n : ℕ) : (F x).1 n = P (x.1 n) := rfl
  have hnull : nullSeq X 𝒰 ≤ (nullSeq X 𝒰).comap F := by
    intro x hx
    change Filter.Tendsto (fun n => ‖P (x.1 n)‖) 𝒰 (nhds 0)
    change Filter.Tendsto (fun n => ‖x.1 n‖) 𝒰 (nhds 0) at hx
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => P.le_opNorm (x.1 n))
      (by simpa only [mul_zero] using hx.const_mul ‖P‖)
  let Q := (nullSeq X 𝒰).mapQ (nullSeq X 𝒰) F hnull
  have hQ (x : boundedSeq X) :
      Q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F x) := rfl
  refine ⟨Q, fun x => ⟨F x, hF x, hQ x⟩, ?_, ?_⟩
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (nullSeq X 𝒰) q
    rw [LinearMap.comp_apply, hQ, hQ]
    congr 1
    apply Subtype.ext
    funext n
    simp only [hF, hfix]
  · intro q
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (nullSeq X 𝒰) v
      exact ⟨F x, fun n => LinearMap.mem_range_self P.toLinearMap (x.1 n), (hQ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [hQ]
      have h : F x = x := by
        apply Subtype.ext
        funext n
        obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hx n)
        change P y = x.1 n at hy
        rw [hF, ← hy, hfix]
      rw [h]
