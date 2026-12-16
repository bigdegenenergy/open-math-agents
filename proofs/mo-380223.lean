import OMAStatements.S_mo_380223

namespace OMA.P_mo_380223

open OMA.S_mo_380223
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

private lemma form_apply (x : α → ℂ) : form α x = ∑ i, x i * x i := by
  simp [form, QuadraticMap.weightedSumSquares_apply]

private lemma polar_form (x y : α → ℂ) :
    QuadraticMap.polar (form α) x y = ∑ i, 2 * (x i * y i) := by
  simp only [QuadraticMap.polar, form_apply, ← Finset.sum_sub_distrib, Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma generator_relations : Relations (@generator α _ _) := by
  intro i j
  simp only [generator, CliffordAlgebra.ι_mul_ι_add_swap, polar_form]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [map_ofNat]
    · simp [Pi.single_eq_of_ne h, h]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

private lemma generator_sq (i : α) :
    (generator i : CliffordAlgebra (form α)) * generator i = 1 := by
  unfold generator
  rw [CliffordAlgebra.ι_sq_scalar, form_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma generator_swap (i j : α) (h : i ≠ j) :
    (generator i : CliffordAlgebra (form α)) * generator j = -(generator j * generator i) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [h] using generator_relations i j

section Presentation

variable {A : Type} [Ring A] [Algebra ℂ A]

private noncomputable def onCoordinates (g : α → A) : (α → ℂ) →ₗ[ℂ] A :=
  ∑ i : α, (LinearMap.proj i).smulRight (g i)

private lemma onCoordinates_apply (g : α → A) (x : α → ℂ) :
    onCoordinates g x = ∑ i, x i • g i := by
  simp [onCoordinates]

private lemma onCoordinates_single (g : α → A) (i : α) :
    onCoordinates g (Pi.single i 1) = g i := by
  rw [onCoordinates_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma onCoordinates_square (g : α → A) (hg : Relations g) (x : α → ℂ) :
    onCoordinates g x * onCoordinates g x = algebraMap ℂ A (form α x) := by
  let p (i j : α) : A := (x i * x j) • (g i * g j)
  have hsum : onCoordinates g x * onCoordinates g x = ∑ i, ∑ j, p i j := by
    simp only [onCoordinates_apply, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, p]
  have hadd :
      (onCoordinates g x * onCoordinates g x) + (onCoordinates g x * onCoordinates g x) =
        algebraMap ℂ A (form α x) + algebraMap ℂ A (form α x) := by
    calc
      _ = (∑ i, ∑ j, p i j) + ∑ i, ∑ j, p j i := by
        rw [hsum]
        congr 1
        exact Finset.sum_comm
      _ = ∑ i, ∑ j, (x i * x j) • (g i * g j + g j * g i) := by
        simp only [← Finset.sum_add_distrib, smul_add, p]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm (x i) (x j)]
      _ = ∑ i, (x i * x i) • (2 : A) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hg i]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      _ = _ := by
        simp only [form_apply, Algebra.smul_def, mul_two, Finset.sum_add_distrib, map_sum]
  have hscale := congrArg (fun a : A => (2 : ℂ)⁻¹ • a) hadd
  simp only [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul] at hscale
  exact hscale

private lemma coordinates_sum (x : α → ℂ) : (∑ i, x i • Pi.single i (1 : ℂ)) = x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

private lemma presentation (g : α → A) (hg : Relations g) :
    ∃! F : CliffordAlgebra (form α) →ₐ[ℂ] A, ∀ i, F (generator i) = g i := by
  let F := CliffordAlgebra.lift (form α) ⟨onCoordinates g, onCoordinates_square g hg⟩
  have hF (i : α) : F (generator i) = g i := by
    simp [F, generator, onCoordinates_single]
  refine ⟨F, hF, fun G hG => ?_⟩
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  change G (CliffordAlgebra.ι (form α) x) = F (CliffordAlgebra.ι (form α) x)
  rw [← coordinates_sum x]
  simp only [generator] at hG hF
  simp only [map_sum, map_smul, hG, hF]

end Presentation

section OrderedProducts

variable {n : ℕ}

private abbrev IncreasingWords (n : ℕ) := {l : List (Fin n) // l.Pairwise (· < ·)}

private noncomputable def wordSpan (n : ℕ) : Submodule ℂ (CliffordAlgebra (form (Fin n))) :=
  Submodule.span ℂ (Set.range fun l : IncreasingWords n => word l.val)

private lemma word_cons (i : Fin n) (l : List (Fin n)) :
    word (i :: l) = generator i * word l := rfl

private lemma word_mem {l : List (Fin n)} (hl : l.Pairwise (· < ·)) :
    word l ∈ wordSpan n :=
  Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

private lemma multiply_word (i : Fin n) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    ∃ (c : ℂ) (m : List (Fin n)),
      m.Pairwise (· < ·) ∧ (∀ k ∈ m, k = i ∨ k ∈ l) ∧
      generator i * word l = c • word m := by
  induction l with
  | nil =>
      refine ⟨1, [i], by simp, by simp, ?_⟩
      rw [word_cons, one_smul]
  | cons j l ih =>
      obtain ⟨hj, htail⟩ := List.pairwise_cons.mp hl
      rcases lt_trichotomy i j with hij | heq | hji
      · refine ⟨1, i :: j :: l, List.pairwise_cons.mpr ⟨?_, hl⟩,
          fun k hk => List.mem_cons.mp hk, ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hij
          · exact hij.trans (hj k hk)
        · simp only [word_cons, one_smul]
      · subst j
        refine ⟨1, l, htail, fun k hk => Or.inr (List.mem_cons_of_mem _ hk), ?_⟩
        rw [word_cons, ← mul_assoc, generator_sq, one_mul, one_smul]
      · obtain ⟨c, m, hm, hmem, heq⟩ := ih htail
        refine ⟨-c, j :: m, List.pairwise_cons.mpr ⟨?_, hm⟩, ?_, ?_⟩
        · intro k hk
          rcases hmem k hk with rfl | hk
          · exact hji
          · exact hj k hk
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact Or.inr (List.mem_cons_self ..)
          · exact (hmem k hk).imp_right (List.mem_cons_of_mem _)
        · rw [word_cons, ← mul_assoc, generator_swap i j (ne_of_gt hji), neg_mul,
            mul_assoc, heq, mul_smul_comm, word_cons, neg_smul]

private lemma generator_mul_mem (i : Fin n) {x : CliffordAlgebra (form (Fin n))}
    (hx : x ∈ wordSpan n) : generator i * x ∈ wordSpan n := by
  change x ∈ Submodule.span ℂ (Set.range fun l : IncreasingWords n => word l.val) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨l, hl⟩, rfl⟩ := hx
      obtain ⟨c, m, hm, _, heq⟩ := multiply_word i l hl
      rw [heq]
      exact (wordSpan n).smul_mem c (word_mem hm)
  | zero => simp
  | add x y _ _ hx hy =>
      rw [mul_add]
      exact (wordSpan n).add_mem hx hy
  | smul c x _ hx =>
      rw [mul_smul_comm]
      exact (wordSpan n).smul_mem c hx

private lemma wordSpan_eq_top (n : ℕ) : wordSpan n = ⊤ := by
  have hall (x : CliffordAlgebra (form (Fin n))) : x ∈ wordSpan n := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one]
        exact (wordSpan n).smul_mem c (word_mem (l := []) .nil)
    | add x y hx hy => exact (wordSpan n).add_mem hx hy
    | ι_mul x v hx =>
        rw [← coordinates_sum v]
        simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
        exact Submodule.sum_mem _ fun i _ => (wordSpan n).smul_mem _ (generator_mul_mem i hx)
  apply top_unique
  intro x _
  exact hall x

end OrderedProducts

private lemma commutator (i j k : α) :
    ((generator i : CliffordAlgebra (form α)) * generator j) * generator k -
      generator k * (generator i * generator j) =
      (if j = k then (2 : ℂ) else 0) • generator i -
      (if i = k then (2 : ℂ) else 0) • generator j := by
  calc
    _ = generator i * (generator j * generator k + generator k * generator j) -
        (generator i * generator k + generator k * generator i) * generator j := by
      noncomm_ring
    _ = _ := by
      rw [generator_relations j k, generator_relations i k]
      split_ifs <;> simp [two_mul, mul_two, two_smul]

section PauliOperators

variable {n : ℕ}

private noncomputable def parityBefore (i : Fin n) (s : Fin n → Bool) : ℂ :=
  ∏ k ∈ Finset.univ.filter (· < i), sign (s k)

private def phase (y : Bool) (b : Bool) : ℂ :=
  if y then -Complex.I * sign b else 1

private lemma pauliString_apply (i : Fin n) (y : Bool) (f : SpinSpace n) (s : Fin n → Bool) :
    pauliString i y f s = parityBefore i s * phase y (s i) * f (OMA.S_mo_380223.flip i s) := rfl

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

private lemma flip_same (i : Fin n) (s : Fin n → Bool) : OMA.S_mo_380223.flip i s i = !s i := by
  simp [OMA.S_mo_380223.flip]

private lemma flip_other {i j : Fin n} (h : j ≠ i) (s : Fin n → Bool) :
    OMA.S_mo_380223.flip i s j = s j := by
  simp [OMA.S_mo_380223.flip, Function.update_of_ne h]

private lemma flip_twice (i : Fin n) (s : Fin n → Bool) : OMA.S_mo_380223.flip i (OMA.S_mo_380223.flip i s) = s := by
  funext k
  by_cases h : k = i
  · subst k
    simp only [flip_same, Bool.not_not]
  · simp only [flip_other h]

private lemma flip_commute {i j : Fin n} (h : i ≠ j) (s : Fin n → Bool) :
    OMA.S_mo_380223.flip j (OMA.S_mo_380223.flip i s) = OMA.S_mo_380223.flip i (OMA.S_mo_380223.flip j s) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [flip_same, flip_other h]
  by_cases hkj : k = j
  · subst k
    simp only [flip_same, flip_other hki]
  · simp only [flip_other hki, flip_other hkj]

private lemma parityBefore_flip (i j : Fin n) (s : Fin n → Bool) :
    parityBefore j (OMA.S_mo_380223.flip i s) = if i < j then -parityBefore j s else parityBefore j s := by
  classical
  let sites := Finset.univ.filter fun k : Fin n => k < j
  change (∏ k ∈ sites, sign (OMA.S_mo_380223.flip i s k)) = if i < j then _ else _
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hi : i ∈ sites := by simp [sites, hij]
    change (∏ k ∈ sites, sign (OMA.S_mo_380223.flip i s k)) = -(∏ k ∈ sites, sign (s k))
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
    rw [flip_same, sign_not, neg_mul]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    rw [flip_other (Finset.ne_of_mem_erase hk)]
  · simp only [hij, if_false]
    change (∏ k ∈ sites, sign (OMA.S_mo_380223.flip i s k)) = ∏ k ∈ sites, sign (s k)
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := by
      rintro rfl
      exact hij (Finset.mem_filter.mp hk).2
    rw [flip_other hki]

private lemma parityBefore_sq (i : Fin n) (s : Fin n → Bool) : parityBefore i s ^ 2 = 1 := by
  simp [parityBefore, ← Finset.prod_pow, sign_sq]

private lemma pauli_relations (n : ℕ) :
    Relations (fun p : Fin n × Bool => pauliString p.1 p.2) := by
  rintro ⟨i, y⟩ ⟨j, z⟩
  apply LinearMap.ext
  intro f
  funext s
  by_cases hij : i = j
  · subst j
    cases y <;> cases z <;>
      simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, if_true,
        if_false, ← one_add_one_eq_two, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply,
        LinearMap.zero_apply, Pi.zero_apply, pauliString_apply, parityBefore_flip, lt_irrefl, flip_same,
        flip_twice, phase, sign_not, Module.End.one_apply] <;>
      ring_nf <;> simp [parityBefore_sq, sign_sq, Complex.I_sq] <;> ring
  · have hp : (i, y) ≠ (j, z) := fun h => hij (congrArg Prod.fst h)
    rw [if_neg hp]
    simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, LinearMap.zero_apply,
      Pi.zero_apply, pauliString_apply, parityBefore_flip, flip_other hij, flip_other (Ne.symm hij), flip_commute hij]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, if_neg (not_lt_of_ge h.le)]
      ring
    · rw [if_pos h, if_neg (not_lt_of_ge h.le)]
      ring

private lemma parityBefore_succ (i j : Fin n) (hj : j.val = i.val + 1) (s : Fin n → Bool) :
    parityBefore j s = sign (s i) * parityBefore i s := by
  classical
  have hsites : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · refine Or.inr (Fin.lt_def.mpr ?_)
        have hlt := Fin.lt_def.mp hk
        have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
        omega
    · rintro (rfl | hk)
      · exact Fin.lt_def.mpr (by omega)
      · have hlt := Fin.lt_def.mp hk
        exact Fin.lt_def.mpr (by omega)
  simp [parityBefore, hsites, Finset.prod_insert]

private lemma ising_site (j : Fin n) (f : SpinSpace n) (s : Fin n → Bool) :
    -Complex.I * (pauliString j false * pauliString j true) f s = sign (s j) * f s := by
  simp only [Module.End.mul_apply, pauliString_apply, parityBefore_flip, lt_irrefl, if_false,
    phase, Bool.false_eq_true, ite_false, ite_true, flip_same, sign_not, flip_twice, mul_one]
  calc
    _ = -(Complex.I ^ 2) * parityBefore j s ^ 2 * (sign (s j) * f s) := by ring
    _ = _ := by simp [Complex.I_sq, parityBefore_sq]

private lemma ising_bond (i j : Fin n) (hj : j.val = i.val + 1)
    (f : SpinSpace n) (s : Fin n → Bool) :
    -Complex.I * (pauliString i true * pauliString j false) f s = f (OMA.S_mo_380223.flip j (OMA.S_mo_380223.flip i s)) := by
  have hij : i < j := Fin.lt_def.mpr (by omega)
  simp only [Module.End.mul_apply, pauliString_apply, phase, Bool.false_eq_true, ite_false,
    ite_true, mul_one, parityBefore_flip, if_pos hij, parityBefore_succ i j hj, lt_irrefl,
    if_false, flip_same, sign_not]
  calc
    _ = -(Complex.I ^ 2) * parityBefore i s ^ 2 * sign (s i) ^ 2 * f (OMA.S_mo_380223.flip j (OMA.S_mo_380223.flip i s)) := by
      ring
    _ = _ := by simp [Complex.I_sq, parityBefore_sq, sign_sq]

end PauliOperators

end OMA.P_mo_380223

open OMA.S_mo_380223 OMA.P_mo_380223 in
theorem OMA.solution : type_of% @OMA.S_mo_380223.main := by
  exact ⟨fun n => ⟨generator_relations (α := Fin n), fun A _ _ g hg => presentation g hg,
    wordSpan_eq_top n, commutator⟩,
    fun n => ⟨presentation _ (pauli_relations n), ising_site, ising_bond⟩⟩
