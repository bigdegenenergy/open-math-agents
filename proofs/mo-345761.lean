import OMAStatements.S_mo_345761

open OMA.S_mo_345761
open scoped DirectSum MatrixGroups
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups

namespace OMA.P_mo_345761

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k m : ℤ}

lemma product (c : ModularForm Γ (k - m)) (h : ModularForm Γ m) :
    DirectSum.of (ModularForm Γ) (k - m) c * DirectSum.of (ModularForm Γ) m h =
      DirectSum.of (ModularForm Γ) k (mcast (sub_add_cancel k m) (c.mul h)) := by
  rw [DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_gradedMonoid_eq
    (ModularForm.gradedMonoid_eq_of_cast (sub_add_cancel k m) rfl)

lemma pointwise (f g : ModularForm Γ k) (h : ModularForm Γ m) :
    CongModForm f g h ↔ ∃ c : ModularForm Γ (k - m), ∀ z : ℍ, f z - g z = c z * h z := by
  unfold CongModForm
  simp only [product, (DirectSum.of_injective k).eq_iff, DFunLike.ext_iff]
  rfl

lemma project_mul (r : ⨁ i, ModularForm Γ i) (h : ModularForm Γ m) :
    (r * DirectSum.of (ModularForm Γ) m h) k =
      mcast (sub_add_cancel k m) ((r (k - m)).mul h) := by
  induction r using DirectSum.induction_on with
  | zero =>
    simp only [zero_mul, DFinsupp.zero_apply]
    exact ModularForm.ext fun z => (zero_mul (h z)).symm
  | of i a =>
    by_cases hi : i = k - m
    · subst i
      rw [product, DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
      exact ModularForm.ext fun z => (zero_mul (h z)).symm
  | add a b ha hb =>
    rw [add_mul, DFinsupp.add_apply, DFinsupp.add_apply, ha, hb]
    exact ModularForm.ext fun z => (add_mul (a (k - m) z) (b (k - m) z) (h z)).symm

lemma ideal (f g : ModularForm Γ k) (h : ModularForm Γ m) :
    CongModForm f g h ↔
      DirectSum.of (ModularForm Γ) k (f - g) ∈ Ideal.span {DirectSum.of (ModularForm Γ) m h} := by
  rw [Ideal.mem_span_singleton']
  refine ⟨fun ⟨c, hc⟩ => ⟨_, hc.symm⟩, fun ⟨r, hr⟩ => ⟨r (k - m), ?_⟩⟩
  have e := congrArg (fun x : ⨁ i, ModularForm Γ i => x k) hr
  rw [project_mul, DirectSum.of_eq_same] at e
  rw [product, e]

lemma cross {l : ℤ} (hne : k ≠ l)
    (f : ModularForm Γ k) (g : ModularForm Γ l) (h : ModularForm Γ m) :
    DirectSum.of (ModularForm Γ) k f - DirectSum.of (ModularForm Γ) l g ∈
      Ideal.span {DirectSum.of (ModularForm Γ) m h} ↔ CongModForm f 0 h ∧ CongModForm g 0 h := by
  constructor
  · intro H
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp H
    have e₁ := congrArg (fun x : ⨁ i, ModularForm Γ i => x k) hr
    have e₂ := congrArg (fun x : ⨁ i, ModularForm Γ i => x l) hr
    change (r * DirectSum.of (ModularForm Γ) m h) k =
      (DirectSum.of (ModularForm Γ) k f) k - (DirectSum.of (ModularForm Γ) l g) k at e₁
    change (r * DirectSum.of (ModularForm Γ) m h) l =
      (DirectSum.of (ModularForm Γ) k f) l - (DirectSum.of (ModularForm Γ) l g) l at e₂
    rw [project_mul, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne, sub_zero] at e₁
    rw [project_mul, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne.symm, zero_sub] at e₂
    refine ⟨(pointwise _ _ _).mpr ⟨r (k - m), fun z => ?_⟩,
      (pointwise _ _ _).mpr ⟨-r (l - m), fun z => ?_⟩⟩
    · change f z - 0 = r (k - m) z * h z
      rw [sub_zero]
      exact (DFunLike.congr_fun e₁ z).symm
    · change g z - 0 = -(r (l - m) z) * h z
      have e : r (l - m) z * h z = -g z := DFunLike.congr_fun e₂ z
      rw [sub_zero, neg_mul, e, neg_neg]
  · rintro ⟨hf, hg⟩
    simpa only [sub_zero] using (Ideal.span {DirectSum.of (ModularForm Γ) m h}).sub_mem
      ((ideal _ _ _).mp hf) ((ideal _ _ _).mp hg)

end OMA.P_mo_345761

open OMA.P_mo_345761

theorem OMA.solution : type_of% @OMA.S_mo_345761.main := by
  refine ⟨?_, fun Γ _ _ _ f g h => ideal f g h, fun Γ _ _ _ _ hn f g h => cross hn f g h,
    ?_, ?_, ?_, ?_⟩
  · intro Γ inst k m h
    simp only [pointwise]
    refine ⟨⟨fun f => ⟨0, fun z => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · change f z - f z = 0 * h z
      simp
    · rintro f g ⟨c, hc⟩
      refine ⟨-c, fun z => ?_⟩
      change g z - f z = -(c z) * h z
      rw [neg_mul, ← hc, neg_sub]
    · rintro f g j ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨c + d, fun z => ?_⟩
      change f z - j z = (c z + d z) * h z
      rw [add_mul, ← hc, ← hd]
      ring
    · rintro f₁ g₁ f₂ g₂ ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨c + d, fun z => ?_⟩
      change f₁ z + f₂ z - (g₁ z + g₂ z) = (c z + d z) * h z
      rw [add_mul, ← hc, ← hd]
      ring
    · rintro a f g ⟨c, hc⟩
      refine ⟨a • c, fun z => ?_⟩
      change a * f z - a * g z = a * c z * h z
      rw [← mul_sub, hc, mul_assoc]
  · intro k m hk f g h
    rw [pointwise]
    refine ⟨fun ⟨c, hc⟩ => ModularForm.ext fun z => sub_eq_zero.mp ?_,
      fun e => ⟨0, fun z => by subst g; change f z - f z = 0 * h z; simp⟩⟩
    have ez := congrFun (levelOne_neg_weight_eq_zero (sub_neg.mpr hk) c) z
    rw [hc, show c z = 0 from ez, zero_mul]
  · intro k f g
    constructor
    · rw [pointwise]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨(CuspForm.discriminant.mulModularForm c).mcast (by omega), ModularForm.ext fun z => ?_⟩
        change CuspForm.discriminant z * c z = f z - g z
        change (∀ z : ℍ, f z - g z = c z * CuspForm.discriminant z) at hc
        rw [hc, mul_comm]
      · rintro ⟨c, hc⟩
        refine ⟨c.discriminantEquiv, fun z => ?_⟩
        rw [mul_comm]
        exact (DFunLike.congr_fun hc z).symm.trans (discriminant_mul_discriminantEquiv_apply c z).symm
    · rw [isCuspForm_iff_coeffZero_eq_zero, FunLike.coe_sub,
        ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, sub_eq_zero]
  · simp only [pointwise]
    have eqn (z : ℍ) : (1728 : ℂ) * ModularForm.discriminant z = E₄ z ^ 3 - E₆ z ^ 2 := by
      rw [discriminant_eq_E₄_cube_sub_E₆_sq]
      ring
    refine ⟨⟨ModularForm.const 1728, fun z => ?_⟩, ⟨E₄.pow 2, fun z => ?_⟩,
      ⟨-E₆, fun z => ?_⟩⟩
    · simp only [coe_mcast, coe_pow, Pi.pow_apply, const_apply]
      exact (eqn z).symm
    · simp only [neg_apply, coe_mcast, coe_pow, Pi.pow_apply]
      change (1728 : ℂ) * ModularForm.discriminant z - -(E₆ z ^ 2) = E₄ z ^ 2 * E₄ z
      rw [eqn]
      ring
    · simp only [coe_mcast, coe_pow, Pi.pow_apply]
      change (1728 : ℂ) * ModularForm.discriminant z - E₄ z ^ 3 = -(E₆ z) * E₆ z
      rw [eqn]
      ring
  · intro Γ inst k m f h
    rw [Ideal.mem_span_singleton']
    exact ⟨_, by rw [mul_sub, mul_one]⟩
