import OMAStatements.S_mo_55856

open OMA.S_mo_55856

namespace OMA.P_mo_55856

open CongruenceSubgroup Filter

noncomputable def psi : Gamma0 11 →* (ZMod 11)ˣ :=
  (powMonoidHom 2).comp (Gamma0Map 11).toHomUnits

lemma psi_val (g : Gamma0 11) : ((psi g : (ZMod 11)ˣ) : ZMod 11) = ((g.val 1 1 : ℤ) : ZMod 11) ^ 2 := by
  simp [psi, Gamma0Map]

lemma psi_eq_one_iff (g : Gamma0 11) : psi g = 1 ↔ ((g.val 1 1 : ℤ) : ZMod 11) ^ 2 = 1 := by
  rw [← psi_val, Units.val_eq_one]

lemma psi_congr (g h : Gamma0 11) (hgh : g.val 1 1 = h.val 1 1) : psi g = psi h := by
  apply Units.ext
  rw [psi_val, psi_val, hgh]

lemma zmod_aux (a d : ZMod 11) (had : a * d = 1) (t : ℤ) (ht : -2 ≤ t ∧ t ≤ 2)
    (hsum : a + d = (t : ZMod 11)) : d ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := ht
  interval_cases t <;> revert a d <;> simp <;> decide

lemma rel_le : relations 11 5 ≤ psi.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro g (hg | ⟨a, b, rfl⟩ | ⟨a, rfl⟩)
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, psi_eq_one_iff]
    have hdet := g.val.2
    rw [Matrix.det_fin_two] at hdet
    have hc : ((g.val 1 0 : ℤ) : ZMod 11) = 0 := g.2
    have had : ((g.val 0 0 : ℤ) : ZMod 11) * ((g.val 1 1 : ℤ) : ZMod 11) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod 11)) hdet
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hc, mul_zero, sub_zero] at this
      exact this
    exact zmod_aux _ _ had (g.val 0 0 + g.val 1 1) (abs_le.mp hg) (by push_cast; ring)
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [mul_comm (psi a) (psi b)]
    group
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    have key : ∀ u : (ZMod 11)ˣ, (powMonoidHom 2 u) ^ 5 = 1 := by decide
    exact key _

noncomputable def psibar : H1 11 5 →* (ZMod 11)ˣ := QuotientGroup.lift _ psi rel_le

lemma psibar_mk (g : Gamma0 11) : psibar (QuotientGroup.mk g) = psi g := rfl

lemma exists_lift (D i : ℕ) (hD : Nat.Coprime D 11) (hi : Nat.Coprime i D) :
    ∃ g : Gamma0 11, g.val 0 1 = (i : ℤ) ∧ g.val 1 1 = (D : ℤ) := by
  have hc : IsCoprime (D : ℤ) ((11 * i : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_right hD hi.symm)
  obtain ⟨u, v, huv⟩ := hc
  push_cast at huv
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![u, (i : ℤ); -(11 * v), (D : ℤ)]
  have hA : A.det = 1 := by
    simp only [A, Matrix.det_fin_two_of]
    linarith
  let S : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨A, hA⟩
  have hS : S ∈ Gamma0 11 := by
    rw [Gamma0_mem]
    show ((-(11 * v) : ℤ) : ZMod 11) = 0
    push_cast
    rw [show (11 : ZMod 11) = 0 from rfl]
    ring
  exact ⟨⟨S, hS⟩, rfl, rfl⟩

lemma liftCusp_spec (D i : ℕ) (hD : Nat.Coprime D 11) (hi : Nat.Coprime i D) :
    (liftCusp 11 D i).val 0 1 = (i : ℤ) ∧ (liftCusp 11 D i).val 1 1 = (D : ℤ) :=
  Classical.epsilon_spec (exists_lift D i hD hi)

lemma list_prod_zpow {G : Type*} [CommGroup G] (w : G) (f : ℕ → ℤ) (l : List ℕ) :
    (l.map fun i => w ^ (-(f i))).prod = (w ^ (l.map f).sum)⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, zpow_add, mul_inv, zpow_neg]

lemma sum_range_char (D : ℕ) (hD : 1 < D) (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) :
    ((List.range D).map fun i : ℕ => χ (i : ZMod D)).sum = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have h0 := MulChar.sum_eq_zero_of_ne_one hχ
  have h1 : ((List.range (n+1)).map fun i : ℕ => χ (i : ZMod (n+1))).sum
      = ∑ i ∈ Finset.range (n+1), χ (i : ZMod (n+1)) := by
    rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg χ (ZMod.natCast_zmod_val (n := n+1) i)

lemma psibar_special (D : ℕ) (hD : 1 < D) (hcop : Nat.Coprime D 11)
    (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) : psibar (special 11 5 D χ) = 1 := by
  have : NeZero D := ⟨by omega⟩
  set w := psi (liftCusp 11 D 1) with hw
  unfold special
  rw [map_list_prod, List.map_map]
  have hterm : ∀ i ∈ List.range D,
      (psibar ∘ fun i => (QuotientGroup.mk (liftCusp 11 D i) : H1 11 5) ^ (-(χ (i : ZMod D)))) i
        = w ^ (-(χ (i : ZMod D))) := by
    intro i _
    simp only [Function.comp, map_zpow, psibar_mk]
    by_cases hz : χ (i : ZMod D) = 0
    · rw [hz]; simp
    · have hu : IsUnit (i : ZMod D) := by
        by_contra hn
        exact hz (MulChar.map_nonunit χ hn)
      have hi : Nat.Coprime i D := (ZMod.isUnit_iff_coprime i D).mp hu
      congr 1
      apply psi_congr
      rw [(liftCusp_spec D i hcop hi).2, (liftCusp_spec D 1 hcop (Nat.coprime_one_left D)).2]
  rw [List.map_congr_left hterm, list_prod_zpow w (fun i : ℕ => χ (i : ZMod D)),
    sum_range_char D hD χ hχ, zpow_zero, inv_one]

lemma mul_comm_H1 (x y : H1 11 5) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  apply Subgroup.subset_normalClosure
  exact Or.inr (Or.inl ⟨b⁻¹, a⁻¹, by group⟩)

lemma pow_five_H1 (x : H1 11 5) : x ^ 5 = 1 := by
  induction x using QuotientGroup.induction_on with
  | H a =>
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  apply Subgroup.subset_normalClosure
  exact Or.inr (Or.inr ⟨a, rfl⟩)

instance fgSL : Group.FG (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Group.fg_iff.mpr ⟨{ModularGroup.S, ModularGroup.T},
    SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩

lemma finite_H1 : Finite (H1 11 5) := by
  letI : CommGroup (H1 11 5) := { (inferInstance : Group (H1 11 5)) with mul_comm := mul_comm_H1 }
  haveI : Group.FG (Gamma0 11) := Subgroup.fg_of_index_ne_zero _
  haveI : Group.FG (H1 11 5) := QuotientGroup.fg _
  exact CommGroup.finite_of_fg_isMulTorsion (H1 11 5) (fun x => (isOfFinOrder_iff_pow_eq_one).mpr
    ⟨5, by norm_num, pow_five_H1 x⟩)

def g0mat : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![6, 1; 11, 2], by simp [Matrix.det_fin_two_of]⟩

lemma g0_mem : g0mat ∈ Gamma0 11 := by
  rw [Gamma0_mem]
  show ((11 : ℤ) : ZMod 11) = 0
  decide

end OMA.P_mo_55856

open OMA.P_mo_55856 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55856.main) := by
  intro h
  let g0 : CongruenceSubgroup.Gamma0 11 := ⟨g0mat, g0_mem⟩
  have hne : psibar (QuotientGroup.mk g0) ≠ 1 := by
    rw [psibar_mk, Ne, psi_eq_one_iff]
    show ¬ ((2 : ℤ) : ZMod 11) ^ 2 = 1
    decide
  have h2 := h 11 5 (by norm_num) (by norm_num) (QuotientGroup.mk g0)
  have hzero : (fun B : ℕ =>
      (Nat.card {x : family 11 B // special 11 5 x.val.1 x.val.2 = QuotientGroup.mk g0} : ℝ) /
        (Nat.card (family 11 B) : ℝ)) = fun _ => 0 := by
    funext B
    have hemp : IsEmpty {x : family 11 B // special 11 5 x.val.1 x.val.2 = QuotientGroup.mk g0} := by
      constructor
      rintro ⟨⟨⟨D, χ⟩, hD1, _, hcop, _, _, hχ⟩, hs⟩
      apply hne
      rw [← hs]
      exact psibar_special D hD1 hcop χ hχ
    rw [Nat.card_of_isEmpty]
    simp
  rw [hzero] at h2
  have h3 := tendsto_nhds_unique tendsto_const_nhds h2
  haveI := finite_H1
  have hpos : 0 < Nat.card (H1 11 5) := Nat.card_pos
  have : (0 : ℝ) < 1 / (Nat.card (H1 11 5) : ℝ) := by positivity
  linarith
