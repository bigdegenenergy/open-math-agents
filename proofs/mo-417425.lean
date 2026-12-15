import OMAStatements.S_mo_417425

open OMA.S_mo_417425 NumberField
open scoped MatrixGroups NumberField
open Matrix.GeneralLinearGroup (det)

namespace OMA.P_mo_417425


variable {K : Type} [Field K] {d : ℕ}

private lemma int_injective (w : RealPlace K) : Function.Injective (realInt w) :=
  (InfinitePlace.embedding_of_isReal w.2).injective.comp RingOfIntegers.coe_injective

private lemma unit_injective (w : RealPlace K) : Function.Injective (realUnit w) := by
  intro u v h
  apply Units.ext
  apply int_injective w
  exact congrArg Units.val h

private lemma det_embed (w : RealPlace K) (g : GL (Fin (d + 1)) (𝓞 K)) :
    det (embed g w) = realUnit w (det g) :=
  Matrix.GeneralLinearGroup.map_det (realInt w) g

private lemma det_scalar (w : RealPlace K) (t : RealPlace K → ℝˣ) :
    det ((scalar t : Arch K d) w) = t w ^ (d + 1) := by
  simp [scalar]

private lemma embed_mul (g h : GL (Fin (d + 1)) (𝓞 K)) :
    embed (g * h) = embed g * embed h := by
  funext w
  exact map_mul (Matrix.GeneralLinearGroup.map (realInt w)) g h

private lemma embed_one : embed (1 : GL (Fin (d + 1)) (𝓞 K)) = 1 := by
  funext w
  exact map_one (Matrix.GeneralLinearGroup.map (realInt w))

private lemma embed_inv (g : GL (Fin (d + 1)) (𝓞 K)) :
    embed g⁻¹ = (embed g)⁻¹ := by
  funext w
  exact map_inv (Matrix.GeneralLinearGroup.map (realInt w)) g

private lemma embed_scalar (v : (𝓞 K)ˣ) :
    embed (Matrix.GeneralLinearGroup.scalar (Fin (d + 1)) v) =
      (scalar (fun w => realUnit w v) : Arch K d) := by
  funext w
  exact Matrix.GeneralLinearGroup.map_scalar (realInt w) v

private lemma scalar_comm (t : RealPlace K → ℝˣ) (x : Arch K d) :
    scalar t * x = x * scalar t := by
  funext w
  exact Matrix.GeneralLinearGroup.scalar_commute (t w) (x w)

private lemma scalar_cancel (t : RealPlace K → ℝˣ) :
    (scalar t : Arch K d) * scalar t⁻¹ = 1 := by
  funext w
  change Matrix.GeneralLinearGroup.scalar _ (t w) *
    Matrix.GeneralLinearGroup.scalar _ (t w)⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

private lemma lift_det (u : (𝓞 K)ˣ) : det (detLift d u) = u :=
  (Matrix.GeneralLinearGroup.det_surjective u).choose_spec

private lemma real_root (m : ℕ) (hm : m ≠ 0) (a : ℝˣ) (ha : 0 < (a : ℝ)) :
    ∃ t : ℝˣ, t ^ m = a := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let r := (a : ℝ) ^ ((m : ℝ)⁻¹)
  refine ⟨Units.mk0 r (Real.rpow_pos_of_pos ha _).ne', ?_⟩
  apply Units.ext
  change r ^ m = (a : ℝ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, inv_mul_cancel₀ hm', Real.rpow_one]

private lemma normalized (x : Arch K d) (t : RealPlace K → ℝˣ)
    (ht : ∀ w, t w ^ (d + 1) = det (x w)) : special (scalar t⁻¹ * x) := by
  intro w
  rw [Pi.mul_apply, map_mul, det_scalar]
  change (t w)⁻¹ ^ (d + 1) * det (x w) = 1
  rw [inv_pow, ht w, inv_mul_cancel]

private lemma onto (y : Arch K d) (hy : archPositive y) :
    ∃ x : Arch K d, special x ∧ sameGL y x := by
  choose t ht using fun w => real_root (d + 1) (Nat.succ_ne_zero d) (det (y w)) (hy w)
  refine ⟨scalar t⁻¹ * y, normalized y t ht, 1, t⁻¹, ?_, ?_⟩
  · intro w
    simp
  · simp [embed_one]

private lemma roots_of_collision (x y : Arch K d) (hx : special x) (hy : special y)
    (g : GL (Fin (d + 1)) (𝓞 K)) (t : RealPlace K → ℝˣ)
    (h : y = scalar t * embed g * x) : Roots d (det g) t⁻¹ := by
  intro w
  have heq := congrArg (fun z : Arch K d => det (z w)) h
  change det (y w) = det (((scalar t * embed g * x) : Arch K d) w) at heq
  rw [hy w, Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, det_scalar, det_embed,
    hx w, mul_one] at heq
  change (t w)⁻¹ ^ (d + 1) = realUnit w (det g)
  rw [inv_pow]
  exact (mul_eq_one_iff_eq_inv'.mp heq.symm).symm

private lemma fiber (x y : Arch K d) (hx : special x) (hy : special y) :
    sameGL x y ↔ ∃ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ),
      positive u ∧ Roots d u t ∧ sameSL (scalar t⁻¹ * embed (detLift d u) * x) y := by
  constructor
  · rintro ⟨g, t, hg, h⟩
    let a := detLift d (det g)
    refine ⟨det g, t⁻¹, hg, roots_of_collision x y hx hy g t h, g * a⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv, a, lift_det, mul_inv_cancel]
    · rw [h, inv_inv, embed_mul, embed_inv, scalar_comm t (embed g)]
      change embed g * scalar t * x =
        (embed g * (embed a)⁻¹) * (scalar t * embed a * x)
      calc
        _ = (embed g * (embed a)⁻¹) * (embed a * scalar t * x) := by group
        _ = _ := by rw [scalar_comm t (embed a)]
  · rintro ⟨u, t, hu, _, s, hs, h⟩
    refine ⟨s * detLift d u, t⁻¹, ?_, ?_⟩
    · simpa only [map_mul, lift_det, hs, one_mul] using hu
    · rw [h, embed_mul, ← mul_assoc, ← mul_assoc, ← scalar_comm t⁻¹ (embed s)]
      simp only [mul_assoc]

private lemma integral_scalar (w₀ : RealPlace K) (g : GL (Fin (d + 1)) (𝓞 K))
    (t : RealPlace K → ℝˣ) (h : embed g = scalar t) :
    ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v := by
  let a := (g : Matrix (Fin (d + 1)) (Fin (d + 1)) (𝓞 K)) 0 0
  have entry (w : RealPlace K) (i j : Fin (d + 1)) :
      realInt w ((g : Matrix (Fin (d + 1)) (Fin (d + 1)) (𝓞 K)) i j) =
        if i = j then (t w : ℝ) else 0 := by
    have he := congrArg
      (fun z : Arch K d => ((z w : GL (Fin (d + 1)) ℝ) : Matrix _ _ ℝ) i j) h
    simpa only [embed, scalar, Matrix.GeneralLinearGroup.map_apply,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply] using he
  have diag (w : RealPlace K) : realInt w a = (t w : ℝ) := by
    simpa [a] using entry w 0 0
  have hmatrix : (g : Matrix (Fin (d + 1)) (Fin (d + 1)) (𝓞 K)) =
      Matrix.scalar (Fin (d + 1)) a := by
    apply Matrix.ext
    intro i j
    apply int_injective w₀
    rw [entry, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [diag]
  have hunit : IsUnit (a ^ (d + 1)) := by
    have hdet : IsUnit ((g : Matrix (Fin (d + 1)) (Fin (d + 1)) (𝓞 K)).det) :=
      (det g).isUnit
    rw [hmatrix, Matrix.scalar_apply, Matrix.det_diagonal] at hdet
    simpa using hdet
  obtain ⟨v, hv⟩ := isUnit_pow_succ_iff.mp hunit
  refine ⟨v, ?_⟩
  funext w
  apply Units.ext
  change (t w : ℝ) = realInt w (v : 𝓞 K)
  rw [hv, diag]

private lemma collision_from_roots (w₀ : RealPlace K) (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ)
    (hu : positive u) (ht : Roots d u t)
    (hbad : ¬ ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v) :
    ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y := by
  let y : Arch K d := scalar t⁻¹ * embed (detLift d u)
  refine ⟨1, y, fun w => map_one _, normalized _ t (fun w => ?_), ?_, ?_⟩
  · rw [det_embed, lift_det]
    exact ht w
  · exact ⟨detLift d u, t⁻¹, by rwa [lift_det], by simp [y]⟩
  · rintro ⟨g, _, hg⟩
    apply hbad
    apply integral_scalar w₀ (detLift d u * g⁻¹) t
    have he : scalar t⁻¹ * embed (detLift d u) = embed g := by
      simpa [y] using hg
    rw [embed_mul, embed_inv, ← he]
    calc
      embed (detLift d u) * (scalar t⁻¹ * embed (detLift d u))⁻¹
          = (scalar t⁻¹)⁻¹ := by group
      _ = scalar t := inv_eq_of_mul_eq_one_left (scalar_cancel (d := d) t)

private lemma injectivity (w₀ : RealPlace K) :
    (∀ x y : Arch K d, special x → special y → sameGL x y → sameSL x y) ↔
    (∀ (u : (𝓞 K)ˣ) (t : RealPlace K → ℝˣ), positive u → Roots d u t →
      ∃ v : (𝓞 K)ˣ, t = fun w => realUnit w v) := by
  classical
  constructor
  · intro hinj u t hu ht
    by_contra hbad
    obtain ⟨x, y, hx, hy, hgl, hsl⟩ := collision_from_roots w₀ u t hu ht hbad
    exact hsl (hinj x y hx hy hgl)
  · intro h x y hx hy hgl
    obtain ⟨g, t, hg, he⟩ := hgl
    obtain ⟨v, hv⟩ := h (det g) t⁻¹ hg (roots_of_collision x y hx hy g t he)
    have hpow : v ^ (d + 1) = det g := by
      apply unit_injective w₀
      have hh := roots_of_collision x y hx hy g t he w₀
      rw [hv] at hh
      simpa only [map_pow] using hh
    refine ⟨Matrix.GeneralLinearGroup.scalar _ v⁻¹ * g, ?_, ?_⟩
    · simp only [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, inv_pow,
        hpow, inv_mul_cancel]
    · rw [embed_mul, embed_scalar, he]
      have ht : t = (fun w => realUnit w v⁻¹) := by
        funext w
        have hw := congrFun hv w
        change (t w)⁻¹ = realUnit w v at hw
        rw [map_inv, ← hw, inv_inv]
      rw [ht]

private lemma even_collision (hplaces : Nontrivial (RealPlace K)) (heven : Even (d + 1)) :
    ∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y := by
  classical
  obtain ⟨p, q, hpq⟩ := hplaces.exists_pair_ne
  let z : ℝˣ := Units.mk0 (-1) (by norm_num)
  let t : RealPlace K → ℝˣ := fun w => if w = p then z else 1
  apply collision_from_roots q 1 t (by intro w; simp)
  · intro w
    apply Units.ext
    by_cases hw : w = p
    · simpa [t, z, hw, Units.val_pow_eq_pow_val] using heven.neg_pow (1 : ℝ)
    · simp [t, hw]
  · rintro ⟨v, hv⟩
    have hq : realUnit q v = 1 := by
      simpa [t, Ne.symm hpq] using (congrFun hv q).symm
    have hv₁ : v = 1 := unit_injective q (by simpa using hq)
    have hp := congrArg Units.val (congrFun hv p)
    have hn : (-1 : ℝ) = 1 := by simpa [t, z, hv₁] using hp
    norm_num at hn

variable [NumberField K]

private lemma unit_obstruction (hplaces : Nontrivial (RealPlace K)) (hd : 2 < d + 1) :
    ∃ u : (𝓞 K)ˣ, positive u ∧ ∀ v : (𝓞 K)ˣ, v ^ (d + 1) ≠ u := by
  classical
  let : Nontrivial (RealPlace K) := hplaces
  have hcard : 1 < Fintype.card (InfinitePlace K) :=
    Fintype.one_lt_card.trans_le (Fintype.card_le_of_injective (fun w : RealPlace K => w.val)
      Subtype.val_injective)
  let i : Fin (NumberField.Units.rank K) := ⟨0, by unfold NumberField.Units.rank; omega⟩
  let e := NumberField.Units.fundSystem K i
  let B := NumberField.Units.basisUnitLattice K
  let F : Additive (𝓞 K)ˣ →+ NumberField.Units.unitLattice K :=
    (NumberField.Units.logEmbedding K).codRestrict _ (fun x => ⟨x, trivial, rfl⟩)
  let c := (B.coord i).toAddMonoidHom.comp F
  have hF : F (Additive.ofMul e) = B i := by
    apply Subtype.ext
    exact NumberField.Units.logEmbedding_fundSystem K i
  have hcoord : c (Additive.ofMul e) = 1 := by
    change B.coord i (F (Additive.ofMul e)) = 1
    rw [hF]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have hpow (v : (𝓞 K)ˣ) (m : ℕ) :
      c (Additive.ofMul (v ^ m)) = (m : ℤ) * c (Additive.ofMul v) := by
    rw [ofMul_pow, map_nsmul, Int.nsmul_eq_mul]
  refine ⟨e ^ 2, ?_, ?_⟩
  · intro w
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero (realUnit w e).ne_zero
  · intro v hv
    have hh : c (Additive.ofMul (v ^ (d + 1))) =
        c (Additive.ofMul (e ^ 2)) := by rw [hv]
    rw [hpow v (d + 1), hpow e 2, hcoord] at hh
    have hd' : (2 : ℤ) < ((d + 1 : ℕ) : ℤ) := by exact_mod_cast hd
    by_cases hle : c (Additive.ofMul v) ≤ 0
    · have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((d + 1 : ℕ) : ℤ) by positivity) hle
      omega
    · have h := mul_le_mul_of_nonneg_left (show 1 ≤ c (Additive.ofMul v) by omega)
        (show 0 ≤ ((d + 1 : ℕ) : ℤ) by positivity)
      omega

private lemma higher_collision (hplaces : Nontrivial (RealPlace K)) (hd : 2 < d + 1) :
    (∃ u : (𝓞 K)ˣ, positive u ∧ ∀ v : (𝓞 K)ˣ, v ^ (d + 1) ≠ u) ∧
    (∃ x y : Arch K d, special x ∧ special y ∧ sameGL x y ∧ ¬ sameSL x y) := by
  obtain ⟨u, hu, hpow⟩ := unit_obstruction hplaces hd
  obtain ⟨w₀, _, _⟩ := hplaces.exists_pair_ne
  choose t ht using fun w => real_root (d + 1) (Nat.succ_ne_zero d) (realUnit w u) (hu w)
  refine ⟨⟨u, hu, hpow⟩, collision_from_roots w₀ u t hu ht ?_⟩
  rintro ⟨v, hv⟩
  apply hpow v
  apply unit_injective w₀
  have hh := ht w₀
  rw [hv] at hh
  simpa only [map_pow] using hh

end OMA.P_mo_417425

theorem OMA.solution : type_of% @OMA.S_mo_417425.main := by
  intro K _ _ d
  exact ⟨OMA.P_mo_417425.onto, OMA.P_mo_417425.fiber,
    fun ⟨w⟩ => OMA.P_mo_417425.injectivity w,
    OMA.P_mo_417425.even_collision, OMA.P_mo_417425.higher_collision⟩
