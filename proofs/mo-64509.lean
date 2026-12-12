import OMAStatements.S_mo_64509

open OMA.S_mo_64509
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_64509

lemma phase_formula (x : ClassPair) (hx : 0 < x.1) :
    (Z x).arg = Real.pi / 2 + Real.arctan (slope x) := by
  let w : ℂ := ⟨x.1, x.2⟩
  have hr : 0 < w.re := by
    change 0 < (x.1 : ℝ)
    exact_mod_cast hx
  have hlo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hr)
  have hhi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have hw : w ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    change w.re = 0 at he'
    linarith
  have ht : Real.arctan (slope x) = w.arg := by
    rw [← Real.arctan_tan hlo hhi, Complex.tan_arg]
    rfl
  have hz : w * Complex.I = Z x := by
    apply Complex.ext
    · simp [w, Z, Complex.mul_re]
    · simp [w, Z, Complex.mul_im]
  rw [← hz, ht, add_comm, ← Complex.arg_I]
  apply Complex.arg_mul hw Complex.I_ne_zero
  rw [Complex.arg_I]
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

end OMA.P_mo_64509

open OMA.P_mo_64509

theorem OMA.solution : type_of% @OMA.S_mo_64509.main := by
  intro C cat ab
  have horder (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
      (slope x < slope y ↔ (Z x).arg < (Z y).arg) ∧
      (slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg) := by
    rw [phase_formula x hx, phase_formula y hy, add_lt_add_iff_left, add_le_add_iff_left]
    exact ⟨Real.arctan_lt_arctan_iff.symm, Real.arctan_le_arctan_iff.symm⟩
  refine ⟨?_, ?_, phase_formula, horder, ?_⟩
  · rintro ⟨L, hL⟩
    have h := congrArg Complex.re (L.map_add ((1, 1) : ClassPair) (1, 1))
    rw [hL _ (by decide), hL _ (by decide)] at h
    norm_num [OMA.S_mo_64509.slope] at h
  · intro x
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by simpa [Z, Real.norm_eq_abs] using Complex.abs_im_le_norm (Z x),
      by simpa [Z, Real.norm_eq_abs] using Complex.abs_re_le_norm (Z x)⟩
  intro cl
  constructor
  · rintro ⟨X, hX, hcl⟩ ⟨L, hL⟩
    simpa [hcl, upper] using hL X hX
  intro hzero hpos hadd
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    rcases hpos X hX with hr | ⟨hr, hd⟩
    · exact Or.inl (by change 0 < ((cl X).1 : ℝ); exact_mod_cast hr)
    · right
      constructor
      · change ((cl X).1 : ℝ) = 0
        exact_mod_cast hr
      · change -((cl X).2 : ℝ) < 0
        exact neg_neg_of_pos (by exact_mod_cast hd)
  · intro F E i hi
    rw [hadd i hi, map_add]
  intro E hE hfree
  have rk {X : C} : 0 ≤ (cl X).1 := by
    by_cases hX : IsZero X
    · simp [hzero X hX]
    · rcases hpos X hX with h | ⟨h, _⟩ <;> omega
  have deg {X : C} (hX : (cl X).1 = 0) : 0 ≤ (cl X).2 := by
    by_cases hz : IsZero X
    · simp [hzero X hz]
    · rcases hpos X hz with h | ⟨_, h⟩ <;> omega
  have nz {X : C} (hX : 0 < (cl X).1) : ¬ IsZero X := by
    intro hz
    simpa [hzero X hz] using hX
  have ra {X Y : C} (i : X ⟶ Y) (hi : Mono i) :
      (cl Y).1 = (cl X).1 + (cl (cokernel i)).1 := congrArg Prod.fst (hadd i hi)
  have da {X Y : C} (i : X ⟶ Y) (hi : Mono i) :
      (cl Y).2 = (cl X).2 + (cl (cokernel i)).2 := congrArg Prod.snd (hadd i hi)
  have compare (R : ℝ → ℝ → Prop) (hstrict : ∀ {a b}, a < b → R a b)
      (hphase : ∀ x y, 0 < x.1 → 0 < y.1 →
        (R (slope x) (slope y) ↔ R (Z x).arg (Z y).arg)) :
      slopeTest cl E R ↔ phaseTest cl E R := by
    constructor
    · intro hs F i hi hni hF
      have hr := hfree F i hi hF
      apply (hphase _ _ hr hE).mp
      by_cases hlt : (cl F).1 < (cl E).1
      · exact hs F i hi hni hr hlt
      · have hrq := ra i hi
        have hq : (cl (cokernel i)).1 = 0 := by have := rk (X := cokernel i); omega
        have heq : (cl F).1 = (cl E).1 := by omega
        have hnq : ¬ IsZero (cokernel i) := by
          intro hz
          letI : Mono i := hi
          letI : Epi i := Preadditive.epi_of_isZero_cokernel i hz
          exact hni (isIso_of_mono_of_epi i)
        have hdq : 0 < (cl (cokernel i)).2 := by
          rcases hpos _ hnq with h | ⟨_, h⟩ <;> omega
        have hd : (cl F).2 < (cl E).2 := by have := da i hi; omega
        apply hstrict
        simp only [OMA.S_mo_64509.slope, heq]
        exact div_lt_div_of_pos_right (by exact_mod_cast hd) (by exact_mod_cast hE)
    · intro hp F i hi hni hr _
      exact (hphase _ _ hr hE).mpr (hp F i hi hni (nz hr))
  refine ⟨compare _ (fun h => h) (fun x y hx hy => (horder x y hx hy).1),
    compare _ le_of_lt (fun x y hx hy => (horder x y hx hy).2), ?_⟩
  intro hiso hdecomp
  have epiAdd {X Y : C} (p : X ⟶ Y) [Epi p] : cl X = cl (kernel p) + cl Y := by
    have h := hadd (kernel.ι p) inferInstance
    have e : cokernel (kernel.ι p) ≅ Y :=
      (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso
        (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair p 0)))
    rwa [hiso e] at h
  have bundles (R : ℝ → ℝ → Prop) (htrans : ∀ {a b c}, a ≤ b → R b c → R a c) :
      bundleTest cl E R ↔ slopeTest cl E R := by
    constructor
    · intro hb F i hi _ hr hlt
      obtain ⟨B, q, hq, hqr, hB⟩ := hdecomp (cokernel i)
      letI : Epi q := hq
      let p := cokernel.π i ≫ q
      have hcomp := epiAdd p
      have hquot := epiAdd q
      have horig := hadd i hi
      have hrc : (cl (kernel p)).1 = (cl F).1 := by
        have h1 := congrArg (fun v : ClassPair => v.1) hcomp
        have h2 := congrArg (fun v : ClassPair => v.1) hquot
        have h3 := congrArg (fun v : ClassPair => v.1) horig
        simp only [Prod.fst_add] at h1 h2 h3
        omega
      have hdc : (cl F).2 ≤ (cl (kernel p)).2 := by
        have h1 := congrArg (fun v : ClassPair => v.2) hcomp
        have h2 := congrArg (fun v : ClassPair => v.2) hquot
        have h3 := congrArg (fun v : ClassPair => v.2) horig
        simp only [Prod.snd_add] at h1 h2 h3
        have := deg hqr
        omega
      apply htrans _ (hb B p inferInstance hB (by rwa [hrc]) (by rwa [hrc]))
      simp only [OMA.S_mo_64509.slope, hrc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hdc) (by exact_mod_cast hr.le)
    · intro hs B p _ _ hr hlt
      apply hs (kernel p) (kernel.ι p) inferInstance _ hr hlt
      intro hh
      letI : IsIso (kernel.ι p) := hh
      have h := congrArg Prod.fst (hiso (asIso (kernel.ι p)))
      exact hlt.ne h
  exact ⟨(bundles _ lt_of_le_of_lt).trans (compare _ (fun h => h) (fun x y hx hy => (horder x y hx hy).1)),
    (bundles _ le_trans).trans (compare _ le_of_lt (fun x y hx hy => (horder x y hx hy).2))⟩
