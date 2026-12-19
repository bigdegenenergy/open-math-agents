import OMAStatements.S_mo_288592

namespace OMA.P_mo_288592

open OMA.S_mo_288592 Matrix Set Topology
open scoped BigOperators

private theorem compact_representatives {n : ℕ} {H K : Subgroup (G n ℝ)}
    (hc : CompactSpace (Component H K)) :
    ∃ C : Set (G n ℝ), IsCompact C ∧
      ∀ x : G n ℝ, ∃ a ∈ H, ∃ y ∈ C, ∃ b ∈ K, x = a * y * b := by
  classical
  let p : G n ℝ → Component H K := Quotient.mk _
  have hp : IsOpenMap p := by
    intro U hU
    change IsOpen (p ⁻¹' (p '' U))
    have he : p ⁻¹' (p '' U) =
        ⋃ a : H, ⋃ b : K, (fun x : G n ℝ => a.val⁻¹ * x * b.val⁻¹) ⁻¹' U := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨y, hy, hxy⟩
        change Quotient.mk _ y = Quotient.mk _ x at hxy
        obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.rel_iff.mp (Quotient.exact hxy)
        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, by simpa [mul_assoc] using hy⟩
      · rintro ⟨a, b, h⟩
        refine ⟨_, h, Quotient.sound (DoubleCoset.rel_iff.mpr ⟨a, a.2, b, b.2, ?_⟩)⟩
        simp [mul_assoc]
    rw [he]
    exact isOpen_iUnion fun a => isOpen_iUnion fun b => hU.preimage (by fun_prop)
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := by
    change LocallyCompactSpace (Fin n → Fin n → ℝ)
    infer_instance
  choose U hU hUn using (fun x : G n ℝ => exists_compact_mem_nhds x)
  have hcover : (univ : Set (Component H K)) ⊆ ⋃ x, p '' interior (U x) := by
    rintro q -
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact mem_iUnion.mpr ⟨x, mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (hUn x))⟩
  let := hc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => p '' interior (U x)) (fun x => hp _ isOpen_interior) hcover
  refine ⟨⋃ x ∈ s, U x, s.isCompact_biUnion fun x _ => hU x, fun x => ?_⟩
  have hx := hs (show p x ∈ univ from trivial)
  obtain ⟨z, hz⟩ := mem_iUnion.mp hx
  obtain ⟨hzs, hz'⟩ := mem_iUnion.mp hz
  obtain ⟨y, hy, hxy⟩ := hz'
  change Quotient.mk _ y = Quotient.mk _ x at hxy
  obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.rel_iff.mp (Quotient.exact hxy)
  exact ⟨a, ha, y, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, interior_subset hy⟩⟩, b, hb, hab⟩

private theorem integral_representatives {n : ℕ} {Γ : Subgroup (G n ℚ)}
    {K : Subgroup (G n ℝ)} (hΓ : Γ.Commensurable (integral n))
    (hc : CompactSpace (Component (realImage Γ) K)) :
    ∃ C : Set (G n ℝ), IsCompact C ∧
      ∀ x : G n ℝ, ∃ a ∈ realImage (integral n), ∃ y ∈ C, ∃ b ∈ K, x = a * y * b := by
  classical
  let f : G n ℚ →* G n ℝ := GeneralLinearGroup.map (Rat.castHom ℝ)
  let L := (integral n).subgroupOf Γ
  let : L.FiniteIndex := ⟨hΓ.2⟩
  let r : Γ ⧸ L → G n ℝ := fun q => f q.out.val⁻¹
  obtain ⟨D, hD, hrep⟩ := compact_representatives hc
  refine ⟨⋃ q, (fun y => r q * y) '' D,
    isCompact_iUnion fun q => hD.image (by fun_prop), fun x => ?_⟩
  obtain ⟨a, ha, y, hy, b, hb, rfl⟩ := hrep x
  obtain ⟨g, hg, rfl⟩ := ha
  let γ : Γ := ⟨g, hg⟩
  let q : Γ ⧸ L := QuotientGroup.mk γ⁻¹
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul L γ⁻¹
  have he : g = z.val.val * q.out.val⁻¹ := by
    have h' := congrArg (fun v : Γ => v.val) hz
    change q.out.val = g⁻¹ * z.val.val at h'
    simp [h', _root_.mul_inv_rev]
  refine ⟨f z.val.val, ⟨z.val.val, z.prop, rfl⟩, r q * y,
    mem_iUnion.mpr ⟨q, mem_image_of_mem _ hy⟩, b, hb, ?_⟩
  change f g * y * b = _
  rw [he, map_mul, mul_assoc (f z.val.val)]

private theorem integral_det {n : ℕ} {a : G n ℝ} (ha : a ∈ realImage (integral n)) :
    |a.val.det| = 1 := by
  obtain ⟨v, ⟨z, rfl⟩, rfl⟩ := ha
  change |(↑(GeneralLinearGroup.det (GeneralLinearGroup.map (Rat.castHom ℝ)
    (GeneralLinearGroup.map (Int.castRingHom ℚ) z))) : ℝ)| = 1
  rw [GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  change |(((z.val.det : ℤ) : ℚ) : ℝ)| = 1
  rw [Rat.cast_intCast]
  exact abs_unit_intCast (α := ℝ) (GeneralLinearGroup.det z)

private theorem integral_entry {n : ℕ} {a : G n ℝ} (ha : a ∈ realImage (integral n))
    (i j : Fin n) (h : a i j ≠ 0) : 1 ≤ |a i j| := by
  obtain ⟨v, ⟨z, rfl⟩, rfl⟩ := ha
  change (1 : ℝ) ≤ |(((z i j : ℤ) : ℚ) : ℝ)|
  have hz : z i j ≠ 0 := by
    intro he
    apply h
    change (((z i j : ℤ) : ℚ) : ℝ) = 0
    simp [he]
  rw [Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz

private theorem orthogonal_det {n : ℕ} (q : Matrix.orthogonalGroup (Fin n) ℝ) :
    |(orthogonalMap n q).val.det| = 1 := by
  have hq := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp q.prop
  have h := congrArg Matrix.det hq
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  change |q.val.det| = 1
  have hs : |q.val.det| * |q.val.det| = 1 := by rw [← abs_mul, h, abs_one]
  exact (sq_eq_one_iff.mp (by simpa only [pow_two] using hs)).resolve_right
    (by linarith [abs_nonneg q.val.det])

private theorem orthogonal_entry {n : ℕ} (q : Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) : |q.val i j| ≤ 1 := by
  classical
  have hq := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp q.prop
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) hq
  have hsum : ∑ k, q.val i k ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using h
  have hj : q.val i j ^ 2 ≤ ∑ k, q.val i k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (q.val i k)) (Finset.mem_univ j)
  rw [hsum] at hj
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa only [pow_two] using hj)

private theorem unthickened_noncompact {n : ℕ} (hn : 0 < n) {Γ : Subgroup (G n ℚ)}
    (hΓ : Γ.Commensurable (integral n)) :
    ¬ CompactSpace (Component (realImage Γ) (orthogonal n)) := by
  intro hc
  obtain ⟨C, hC, hrep⟩ := integral_representatives hΓ hc
  obtain ⟨B, hB⟩ := hC.bddAbove_image
    (f := fun y : G n ℝ => |y.val.det|) (by fun_prop)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d : ℝˣ := Units.mk0 (|B| + 1) (by positivity)
  obtain ⟨x, hx⟩ := GeneralLinearGroup.det_surjective (n := Fin n) d
  obtain ⟨a, ha, y, hy, b, ⟨q, rfl⟩, hab⟩ := hrep x
  have hyB := hB (mem_image_of_mem _ hy)
  have hdet : |x.val.det| = |y.val.det| := by
    rw [hab]
    simp only [Units.val_mul, Matrix.det_mul, abs_mul, integral_det ha, orthogonal_det q,
      one_mul, mul_one]
  have hxd : x.val.det = |B| + 1 := congrArg Units.val hx
  rw [← hdet, hxd, abs_of_pos (by positivity)] at hyB
  linarith [le_abs_self B]

private noncomputable def cuspDiagonal {n : ℕ} (i j : Fin n) (t : ℝ) (ht : t ≠ 0) : G n ℝ :=
  GeneralLinearGroup.mkOfDetNeZero
    (diagonal (fun k => (if k = i then t else 1) * (if k = j then t⁻¹ else 1))) (by
      rw [det_diagonal, Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq', ht])

private theorem cusp_det {n : ℕ} (i j : Fin n) {t : ℝ} (ht : t ≠ 0) :
    (cuspDiagonal i j t ht).val.det = 1 := by
  change (diagonal (fun k => (if k = i then t else 1) * (if k = j then t⁻¹ else 1))).det = 1
  rw [det_diagonal, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq', ht]

private theorem nonzero_row {n : ℕ} (a : G n ℝ) (i : Fin n) : ∃ j, a i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) a.mul_inv
  simp [Matrix.mul_apply, h] at he

private theorem thick_noncompact {n : ℕ} (hn : 1 < n) {Γ : Subgroup (G n ℚ)}
    (hΓ : Γ.Commensurable (integral n)) :
    ¬ CompactSpace (Component (realImage Γ) (thick n)) := by
  classical
  intro hc
  obtain ⟨C, hC, hrep⟩ := integral_representatives hΓ hc
  let F : G n ℝ → ℝ := fun y =>
    |y.val.det| + ∑ i : Fin n, ∑ j : Fin n, |y⁻¹ i j|
  obtain ⟨B₀, hB₀⟩ := hC.bddAbove_image (f := F) (by dsimp [F]; fun_prop)
  let B := max 1 B₀
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let N : ℝ := n
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (show 0 < n by omega)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by
    intro h
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let t := (N * B * B + 1)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htbound : t * (N * B * B) < 1 := by
    dsimp only [t]
    rw [inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ zero_lt_one)
  let x := cuspDiagonal i j t ht.ne'
  obtain ⟨a, ha, y, hy, b, hb, hxy⟩ := hrep x
  have hyB : F y ≤ B := (hB₀ (mem_image_of_mem F hy)).trans (le_max_right _ _)
  have hdy : |y.val.det| ≤ B := by
    have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |y⁻¹ i j| := by positivity
    exact (le_add_of_nonneg_right hsum).trans hyB
  have hyinv (l k : Fin n) : |y⁻¹ l k| ≤ B := by
    have h₁ : |y⁻¹ l k| ≤ ∑ s : Fin n, |y⁻¹ l s| :=
      Finset.single_le_sum (f := fun s : Fin n => |y⁻¹ l s|)
        (fun s _ => abs_nonneg _) (Finset.mem_univ k)
    have h₂ : (∑ s : Fin n, |y⁻¹ l s|) ≤ ∑ r : Fin n, ∑ s : Fin n, |y⁻¹ r s| :=
      Finset.single_le_sum (f := fun r : Fin n => ∑ s : Fin n, |y⁻¹ r s|)
        (fun r _ => by positivity) (Finset.mem_univ l)
    exact h₁.trans (h₂.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hyB))
  obtain ⟨⟨u, q⟩, huq⟩ := (thick n).inv_mem hb
  change positiveScalarMap n u * orthogonalMap n q = b⁻¹ at huq
  let r : ℝ := u.val.val
  have hr : 0 < r := u.prop
  have he : a = x * (positiveScalarMap n u * orthogonalMap n q) * y⁻¹ := by
    rw [huq, hxy, mul_assoc (a * y), mul_inv_cancel, mul_one, mul_inv_cancel_right]
  have hpow : r ^ n = |y.val.det| := by
    have hx' : x * (positiveScalarMap n u * orthogonalMap n q) = a * y := by
      rw [he, inv_mul_cancel_right]
    have hdet := congrArg (fun g : G n ℝ => |g.val.det|) hx'
    change |((x * (positiveScalarMap n u * orthogonalMap n q)).val).det| =
      |((a * y).val).det| at hdet
    simp only [Units.val_mul, Matrix.det_mul, abs_mul, x, cusp_det i j ht.ne',
      integral_det ha, orthogonal_det q, one_mul, mul_one] at hdet
    have hs : (positiveScalarMap n u).val.det = r ^ n := by
      change ((GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) u.val) : ℝˣ) : ℝ) = _
      simp [r]
    rw [hs, abs_of_pos (pow_pos hr _)] at hdet
    exact hdet
  have hrB : r ≤ B := by
    by_contra! h
    have h₁ : 1 ≤ r := hB.trans h.le
    have h₂ := pow_le_pow_right₀ (a := r) h₁ (show 1 ≤ n by omega)
    rw [pow_one, hpow] at h₂
    linarith
  obtain ⟨k, hk⟩ := nonzero_row a i
  have hentry : a i k = t * ∑ l : Fin n, (r * q.val i l) * y⁻¹ l k := by
    have hmat := congrArg Units.val he
    have hscalar : (positiveScalarMap n u).val = diagonal (fun _ : Fin n => r) := rfl
    simp only [Units.val_mul, hscalar] at hmat
    change a.val i k = _
    rw [hmat, mul_assoc (x.val)]
    let d : Fin n → ℝ := fun l => (if l = i then t else 1) * (if l = j then t⁻¹ else 1)
    change (Matrix.diagonal d *
      ((Matrix.diagonal (fun _ : Fin n => r) * q.val) * (y⁻¹).val)) i k = _
    rw [Matrix.diagonal_mul]
    simp only [d, if_neg hij, mul_one]
    congr 1
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_mul]
  have hbnd (l : Fin n) : |(r * q.val i l) * y⁻¹ l k| ≤ B * B := by
    rw [abs_mul, abs_mul, abs_of_pos hr]
    have hq := orthogonal_entry q i l
    have hfirst : r * |q.val i l| ≤ B := by
      calc
        r * |q.val i l| ≤ r * 1 := mul_le_mul_of_nonneg_left hq hr.le
        _ ≤ B := by simpa using hrB
    exact mul_le_mul hfirst (hyinv l k) (abs_nonneg _) hBpos.le
  have htotal : |a i k| < 1 := by
    rw [hentry, abs_mul, abs_of_pos ht]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ht.le) htbound
    calc
      |∑ l : Fin n, (r * q.val i l) * y⁻¹ l k| ≤
          ∑ l : Fin n, |(r * q.val i l) * y⁻¹ l k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, B * B := Finset.sum_le_sum fun l _ => hbnd l
      _ = N * B * B := by simp [N, mul_assoc]
  exact (not_lt_of_ge (integral_entry ha i k hk)) htotal

private theorem rank_one_compact (H : Subgroup (G 1 ℝ)) :
    CompactSpace (Component H (thick 1)) := by
  classical
  have hK (g : G 1 ℝ) : g ∈ thick 1 := by
    let v := g 0 0
    have hv : v ≠ 0 := by
      obtain ⟨k, hk⟩ := nonzero_row g 0
      have : k = 0 := Subsingleton.elim _ _
      simpa [v, this] using hk
    let c : ℝˣ := Units.mk0 |v| (abs_ne_zero.mpr hv)
    let u : positiveUnits := ⟨c, abs_pos.mpr hv⟩
    let Q : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => v / |v|
    have hvQ : (v / |v|) * (v / |v|) = 1 := by
      rcases lt_or_gt_of_ne hv with hp | hp
      · rw [abs_of_neg hp, div_neg, div_self hv]
        norm_num
      · rw [abs_of_pos hp, div_self hv, one_mul]
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
      apply (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).mpr
      dsimp [Q]
      rw [diagonal_transpose, diagonal_mul_diagonal]
      simp [hvQ]
    refine ⟨(u, ⟨Q, hQ⟩), ?_⟩
    apply Units.ext
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst a
    subst b
    change (diagonal (fun _ : Fin 1 => |v|) * Q) 0 0 = v
    rw [Matrix.diagonal_mul]
    simp only [Q, diagonal_apply_eq]
    field_simp [abs_ne_zero.mpr hv]
  have : Subsingleton (Component H (thick 1)) := by
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (DoubleCoset.rel_iff.mpr
      ⟨1, H.one_mem, x⁻¹ * y, hK _, by simp⟩)
  infer_instance

theorem results (n : ℕ) (hn : 0 < n) (Γ : Subgroup (G n ℚ))
    (hΓ : Γ.Commensurable (integral n)) :
    (¬ CompactSpace (Component (realImage Γ) (orthogonal n))) ∧
      (CompactSpace (Component (realImage Γ) (thick n)) ↔ n = 1) := by
  refine ⟨unthickened_noncompact hn hΓ, ?_⟩
  constructor
  · intro hc
    by_contra h
    exact thick_noncompact (by omega) hΓ hc
  · rintro rfl
    exact rank_one_compact _

end OMA.P_mo_288592

theorem OMA.solution : type_of% @OMA.S_mo_288592.main :=
  OMA.P_mo_288592.results
