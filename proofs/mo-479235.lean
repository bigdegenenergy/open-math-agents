import OMAStatements.S_mo_479235
import Mathlib.Tactic.Linarith

open Filter OMA.S_mo_479235

theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro E _ _ f hf
  obtain ⟨R, hR⟩ := hf
  have bounded (h : E) : atTop.IsBoundedUnder (· ≤ ·) (fun i => ‖f i - h‖) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun i => (norm_sub_le _ _).trans (add_le_add (hR i) le_rfl))
  have cobounded (h : E) : atTop.IsCoboundedUnder (· ≤ ·) (fun i => ‖f i - h‖) :=
    isCoboundedUnder_le_of_le atTop fun i => norm_nonneg (f i - h)
  have upper (h : E) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ‖f i - h‖ ≤ asympRadius f h + ε :=
    (eventually_lt_add_pos_of_limsup_le (bounded h) (show asympRadius f h ≤ _ from le_rfl)
      hε).mono fun _ hi => hi.le
  have lip (x y : E) : asympRadius f x ≤ asympRadius f y + ‖x - y‖ := by
    apply (limsup_le_iff' (cobounded x) (bounded x)).2
    intro z hz
    have hε : 0 < z - (asympRadius f y + ‖x - y‖) := sub_pos.mpr hz
    apply (upper y _ hε).mono
    intro i hi
    have hd := norm_sub_norm_le (f i - x) (f i - y)
    rw [sub_sub_sub_cancel_left, norm_sub_rev y x] at hd
    linarith
  constructor
  · intro x y
    have hxy := lip x y
    have hyx := lip y x
    rw [norm_sub_rev y x] at hyx
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change asympRadius f (a • x + b • y) ≤ a * asympRadius f x + b * asympRadius f y
    apply (limsup_le_iff' (cobounded _) (bounded _)).2
    intro z hz
    let ε := z - (a * asympRadius f x + b * asympRadius f y)
    have hε : 0 < ε := sub_pos.mpr hz
    apply ((upper x ε hε).and (upper y ε hε)).mono
    rintro i ⟨hx, hy⟩
    have heq : a • (f i - x) + b • (f i - y) = f i - (a • x + b • y) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [← heq]
    calc
      ‖a • (f i - x) + b • (f i - y)‖ ≤ a * ‖f i - x‖ + b * ‖f i - y‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
          using norm_add_le (a • (f i - x)) (b • (f i - y))
      _ ≤ a * (asympRadius f x + ε) + b * (asympRadius f y + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = z := by
        have hεsum : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
        simp only [mul_add]
        dsimp [ε] at hεsum ⊢
        linarith
