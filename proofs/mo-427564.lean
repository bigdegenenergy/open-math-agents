import OMAStatements.S_mo_427564
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Abel

open OMA.S_mo_427564

namespace OMA.P_mo_427564

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

noncomputable abbrev gen (s : SingularCube X n) : CubicalChain X n := Finsupp.single s 1

theorem gen_ext {B : Type*} [AddCommGroup B] {f g : CubicalChain X n →+ B}
    (h : ∀ s, f (gen s) = g (gen s)) : f = g := by
  apply AddMonoidHom.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s k =>
    have e : Finsupp.single s k = k • gen s := by simp [gen, Finsupp.smul_single]
    rw [e, map_zsmul, map_zsmul, h]

abbrev sign {m : ℕ} (i : Fin m) : ℤ := (-1) ^ i.val

noncomputable abbrev delta (i : Fin (n + 1)) (s : SingularCube X (n + 1)) : CubicalChain X n :=
  gen (faceCube i 0 s) - gen (faceCube i 1 s)

theorem bd_gen (s : SingularCube X (n + 1)) :
    cubicalBoundary (gen s) = ∑ i, sign i • delta i s := by
  change (Finsupp.single s (1 : ℤ)).sum (fun u k => k • ∑ i, sign i • delta i u) = _
  rw [Finsupp.sum_single_index (zero_zsmul _), one_zsmul]

def swapIdx (p : Fin (n + 2) × Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  if h : p.2.val < p.1.val then (p.2.castSucc, ⟨p.1.val - 1, by omega⟩)
  else (p.2.succ, ⟨p.1.val, by omega⟩)

theorem swap_twice (p : Fin (n + 2) × Fin (n + 1)) : swapIdx (swapIdx p) = p := by
  rcases p with ⟨j,i⟩
  by_cases h : i.val < j.val
  · have hh : ¬ j.val - 1 < i.val := by omega
    simp only [swapIdx, Prod.fst, Prod.snd, dif_pos h, Fin.val_mk, Fin.val_castSucc, dif_neg hh]
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  · have hh : j.val < i.val + 1 := by omega
    simp only [swapIdx, Prod.fst, Prod.snd, dif_neg h, Fin.val_mk, Fin.val_succ, dif_pos hh]
    rfl

theorem swap_ne (p : Fin (n + 2) × Fin (n + 1)) : swapIdx p ≠ p := by
  rcases p with ⟨j,i⟩
  intro h
  have e := congrArg (fun q : Fin (n + 2) × Fin (n + 1) => q.1.val) h
  by_cases hh : i.val < j.val
  · simp only [swapIdx, Prod.fst, Prod.snd, dif_pos hh, Fin.val_castSucc] at e
    omega
  · simp only [swapIdx, Prod.fst, Prod.snd, dif_neg hh, Fin.val_succ] at e
    omega

theorem insert_at (i k : Fin (n + 1)) (a : unitInterval) (t : Fin n → unitInterval)
    (h : k.val = i.val) : insertCoord i a t k = a := by
  have e : k = i := Fin.ext h
  subst k
  simp [insertCoord]

theorem insert_below (i k : Fin (n + 1)) (a : unitInterval) (t : Fin n → unitInterval)
    (h : k.val < i.val) : insertCoord i a t k = t ⟨k.val, by omega⟩ := by
  simp [insertCoord, Fin.ne_of_lt (show k < i from h), h]

theorem insert_above (i k : Fin (n + 1)) (a : unitInterval) (t : Fin n → unitInterval)
    (h : i.val < k.val) : insertCoord i a t k = t ⟨k.val - 1, by omega⟩ := by
  simp [insertCoord, Fin.ne_of_gt (show i < k from h), Nat.not_lt_of_ge h.le]

theorem face_swap (j : Fin (n + 2)) (i : Fin (n + 1)) (h : i.val < j.val)
    (a b : unitInterval) (s : SingularCube X (n + 2)) :
    faceCube i a (faceCube j b s) =
      faceCube (⟨j.val - 1, by omega⟩ : Fin (n + 1)) b (faceCube i.castSucc a s) := by
  apply Subtype.ext
  funext t
  apply congrArg s.val
  funext k
  change insertCoord j b (insertCoord i a t) k =
    insertCoord i.castSucc a (insertCoord ⟨j.val - 1, by omega⟩ b t) k
  rcases lt_trichotomy k.val i.val with hi | hi | hi
  · rw [insert_below j k _ _ (by omega), insert_below i.castSucc k _ _ hi,
      insert_below i _ _ _ hi, insert_below _ _ _ _ (by simp only [Fin.val_mk]; omega)]
  · rw [insert_below j k _ _ (by omega), insert_at i.castSucc k _ _ hi, insert_at i _ _ _ hi]
  · rcases lt_trichotomy k.val j.val with hj | hj | hj
    · rw [insert_below j k _ _ hj, insert_above i.castSucc k _ _ hi,
        insert_above i _ _ _ hi, insert_below _ _ _ _ (by simp only [Fin.val_mk]; omega)]
    · rw [insert_at j k _ _ hj, insert_above i.castSucc k _ _ hi,
        insert_at _ _ _ _ (by simp only [Fin.val_mk]; omega)]
    · rw [insert_above j k _ _ hj, insert_above i.castSucc k _ _ hi,
        insert_above i _ _ _ (by simp only [Fin.val_mk]; omega),
        insert_above _ _ _ _ (by simp only [Fin.val_mk]; omega)]

noncomputable def cross (s : SingularCube X (n + 2)) (p : Fin (n + 2) × Fin (n + 1)) :
    CubicalChain X n := sign p.1 • (sign p.2 • (delta p.2 (faceCube p.1 0 s) -
      delta p.2 (faceCube p.1 1 s)))

theorem cross_low (s : SingularCube X (n + 2)) (j : Fin (n + 2))
    (i : Fin (n + 1)) (h : i.val < j.val) :
    cross s (j,i) + cross s (swapIdx (j,i)) = 0 := by
  have hj : j.val = j.val - 1 + 1 := by omega
  simp only [cross, swapIdx, dif_pos h, delta, face_swap j i h, smul_smul]
  have hs : sign j * sign i = -(sign i * (-1 : ℤ) ^ (j.val - 1)) := by
    change (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val = _
    rw [show (-1 : ℤ) ^ j.val = (-1) ^ (j.val - 1) * (-1) by rw [← pow_succ, ← hj]]
    ring
  simp only [sign, Fin.val_castSucc] at hs ⊢
  rw [hs, neg_smul]
  simp only [smul_sub]
  abel

theorem bd_bd (s : SingularCube X (n + 2)) : cubicalBoundary (cubicalBoundary (gen s)) = 0 := by
  rw [bd_gen]
  simp only [map_sum, map_zsmul, map_sub, bd_gen, ← Finset.sum_sub_distrib, Finset.smul_sum, ← smul_sub]
  change (∑ j, ∑ i, cross s (j,i)) = 0
  rw [← Fintype.sum_prod_type]
  apply Finset.sum_ninvolution swapIdx _ (fun p _ => swap_ne p) (fun _ => Finset.mem_univ _) swap_twice
  rintro ⟨j,i⟩
  by_cases h : i.val < j.val
  · exact cross_low s j i h
  · have e := cross_low s (swapIdx (j,i)).1 (swapIdx (j,i)).2 (by simp [swapIdx, h]; omega)
    simpa only [Prod.mk.eta, swap_twice, add_comm] using e

theorem gen_mem {s : SingularCube X n} (hs : IsDegenerate s) : gen s ∈ DegenerateSubgroup X n :=
  AddSubgroup.subset_closure ⟨s, hs, rfl⟩

theorem insert_eq (i : Fin (n + 1)) (a : unitInterval) (t : Fin n → unitInterval) :
    insertCoord i a t i = a := by simp [insertCoord]

theorem insert_skip (i : Fin (n + 1)) (a : unitInterval) (t : Fin n → unitInterval) (j : Fin n) :
    insertCoord i a t (i.succAbove j) = t j := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp [insertCoord, Fin.ne_of_lt h, show j.val < i.val from h]
  · have h' := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h']
    have hh : i.val < j.succ.val := by have : i.val ≤ j.val := h'; simpa using Nat.lt_succ_of_le this
    have hn : ¬ j.val + 1 < i.val := Nat.not_lt_of_ge hh.le
    simp [insertCoord, Fin.ne_of_gt (show i < j.succ from hh), hn]

theorem bd_mem (s : SingularCube X (n + 1)) (hs : IsDegenerate s) :
    cubicalBoundary (gen s) ∈ DegenerateSubgroup X n := by
  obtain ⟨d, hd⟩ := hs
  rw [bd_gen]
  apply AddSubgroup.sum_mem
  intro i _
  apply AddSubgroup.zsmul_mem
  rcases eq_or_ne i d with rfl | h
  · have e : faceCube i 0 s = faceCube i 1 s := by
      apply Subtype.ext
      funext t
      apply hd
      intro k hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [insert_skip, insert_skip]
    simp [delta, e]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h.symm
    apply AddSubgroup.sub_mem <;> apply gen_mem <;> refine ⟨j, fun t u ht => hd _ _ ?_⟩
    all_goals
      intro k hk
      rcases eq_or_ne k i with rfl | hki
      · rw [insert_eq, insert_eq]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
        rw [insert_skip, insert_skip]
        exact ht l (fun e => hk (e ▸ hj))

def mapCube (f : ContinuousMap X Y) (s : SingularCube X n) : SingularCube Y n :=
  ⟨f ∘ s.val, f.continuous.comp s.property⟩

def prismCube (H : ContinuousMap (unitInterval × X) Y) (s : SingularCube X n) :
    SingularCube Y (n + 1) :=
  ⟨fun t => H (t 0, s.val (t ∘ Fin.succ)), H.continuous.comp
    ((continuous_apply 0).prodMk (s.property.comp (continuous_pi fun j => continuous_apply j.succ)))⟩

def lastCube (s : SingularCube X n) : SingularCube X (n + 1) :=
  ⟨fun t => s.val (t ∘ Fin.castSucc), s.property.comp (continuous_pi fun j => continuous_apply j.castSucc)⟩

theorem map_eq (f : ContinuousMap X Y) :
    cubicalMap f (n := n) = Finsupp.mapDomain.addMonoidHom (mapCube f) := by
  apply gen_ext
  intro s
  change (Finsupp.single s (1 : ℤ)).sum _ = Finsupp.mapDomain (mapCube f) (gen s)
  rw [Finsupp.sum_single_index (Finsupp.single_zero _), Finsupp.mapDomain_single]
  rfl

theorem prism_gen (H : ContinuousMap (unitInterval × X) Y) (s : SingularCube X n) :
    cubicalPrism H (gen s) = gen (prismCube H s) := by
  change (Finsupp.single s (1 : ℤ)).sum _ = _
  rw [Finsupp.sum_single_index (Finsupp.single_zero _)]
  rfl

theorem last_eq : sLast (X := X) (n := n) = Finsupp.mapDomain.addMonoidHom lastCube := by
  apply gen_ext
  intro s
  change (Finsupp.single s (1 : ℤ)).sum _ = Finsupp.mapDomain lastCube (gen s)
  rw [Finsupp.sum_single_index (Finsupp.single_zero _), Finsupp.mapDomain_single]
  rfl

theorem map_gen (f : ContinuousMap X Y) (s : SingularCube X n) :
    cubicalMap f (gen s) = gen (mapCube f s) := by
  rw [map_eq]
  exact Finsupp.mapDomain_single

theorem last_gen (s : SingularCube X n) : sLast (gen s) = gen (lastCube s) := by
  rw [last_eq]
  exact Finsupp.mapDomain_single

def endpoint (H : ContinuousMap (unitInterval × X) Y) (b : unitInterval) : ContinuousMap X Y :=
  ⟨fun x => H (b,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem prism_zero (H : ContinuousMap (unitInterval × X) Y) (s : SingularCube X n)
    (b : unitInterval) : faceCube 0 b (prismCube H s) = mapCube (endpoint H b) s := by
  apply Subtype.ext
  funext t
  change H (insertCoord 0 b t 0, s.val (insertCoord 0 b t ∘ Fin.succ)) = H (b, s.val t)
  rw [insert_eq]
  congr 2

theorem prism_succ (H : ContinuousMap (unitInterval × X) Y) (s : SingularCube X (n + 1))
    (i : Fin (n + 1)) (b : unitInterval) :
    faceCube i.succ b (prismCube H s) = prismCube H (faceCube i b s) := by
  apply Subtype.ext
  funext t
  change H (insertCoord i.succ b t 0, s.val (insertCoord i.succ b t ∘ Fin.succ)) =
    H (t 0, s.val (insertCoord i b (t ∘ Fin.succ)))
  have hh : insertCoord i.succ b t 0 = t 0 := by
    simpa only [Fin.succAbove_succ_of_le _ _ (Fin.zero_le _), Fin.castSucc_zero] using
      (insert_skip i.succ b t 0)
  rw [hh]
  congr 2
  apply congrArg s.val
  funext j
  change insertCoord i.succ b t j.succ = insertCoord i b (t ∘ Fin.succ) j
  unfold insertCoord
  simp only [Fin.succ_inj, Fin.val_succ, Nat.add_lt_add_iff_right]
  split_ifs <;> try rfl
  all_goals
    change t _ = t _
    congr 1
    apply Fin.ext
    simp
    omega

theorem last_last (s : SingularCube X n) (b : unitInterval) :
    faceCube (Fin.last n) b (lastCube s) = s := by
  apply Subtype.ext
  funext t
  apply congrArg s.val
  funext j
  simpa only [Function.comp_apply, Fin.succAbove_last_apply] using insert_skip (Fin.last n) b t j

theorem last_cast (s : SingularCube X (n + 1)) (i : Fin (n + 1)) (b : unitInterval) :
    faceCube i.castSucc b (lastCube s) = lastCube (faceCube i b s) := by
  apply Subtype.ext
  funext t
  apply congrArg s.val
  funext j
  change insertCoord i.castSucc b t j.castSucc = insertCoord i b (t ∘ Fin.castSucc) j
  unfold insertCoord
  simp only [Fin.castSucc_inj, Fin.val_castSucc]
  split_ifs <;> rfl

end OMA.P_mo_427564

open OMA.P_mo_427564

theorem OMA.solution : type_of% @OMA.S_mo_427564.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro X _ n c
    exact DFunLike.congr_fun (gen_ext (f := cubicalBoundary.comp cubicalBoundary)
      (g := 0) bd_bd) c
  · intro n
    have ss (k : ℕ) : Subsingleton (SingularCube PUnit k) :=
      ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
    letI := ss n
    letI := ss (n + 1)
    refine ⟨fun c => DFunLike.congr_fun (gen_ext (f := cubicalBoundary) (g := 0) ?_) c,
      ⟨Finsupp.uniqueAddEquiv ⟨fun _ => PUnit.unit, continuous_const⟩⟩⟩
    intro s
    rw [bd_gen]
    exact Finset.sum_eq_zero fun i _ => by simp [delta, Subsingleton.elim (faceCube i 0 s) (faceCube i 1 s)]
  · intro X _ n
    change DegenerateSubgroup X (n + 1) ≤ (DegenerateSubgroup X n).comap cubicalBoundary
    unfold DegenerateSubgroup
    apply (AddSubgroup.closure_le _).2
    rintro c ⟨s, hs, rfl⟩
    exact bd_mem s hs
  · intro n
    apply top_unique
    intro c hc
    clear hc
    induction c using Finsupp.induction_linear with
    | zero => exact AddSubgroup.zero_mem _
    | add a b ha hb => exact AddSubgroup.add_mem _ ha hb
    | single s k =>
      have e : Finsupp.single s k = k • gen s := by simp [gen, Finsupp.smul_single]
      rw [e]
      exact AddSubgroup.zsmul_mem _ (gen_mem ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩) _
  · unfold DegenerateSubgroup
    rw [show {c | ∃ s : SingularCube PUnit 0, IsDegenerate s ∧ c = gen s} = ∅ by
      ext c
      exact ⟨fun ⟨_, ⟨⟨i, _⟩, _⟩⟩ => i.elim0, fun h => h.elim⟩, AddSubgroup.closure_empty]
  · intro X Y _ _ f n c
    refine DFunLike.congr_fun (gen_ext (f := cubicalBoundary.comp (cubicalMap f))
      (g := (cubicalMap f).comp cubicalBoundary) ?_) c
    intro s
    simp only [AddMonoidHom.comp_apply, map_gen, bd_gen, map_sum, map_zsmul, delta, map_sub]
    rfl
  · intro X Y _ _ H
    change (∀ c, _ = cubicalMap (endpoint H 0) c - cubicalMap (endpoint H 1) c) ∧
      (∀ n c, _ = cubicalMap (endpoint H 0) c - cubicalMap (endpoint H 1) c)
    constructor
    · intro c
      refine DFunLike.congr_fun (gen_ext (f := cubicalBoundary.comp (cubicalPrism H))
        (g := cubicalMap (endpoint H 0) - cubicalMap (endpoint H 1)) ?_) c
      intro s
      simp [prism_gen, bd_gen, delta, prism_zero, map_gen]
    · intro n c
      refine DFunLike.congr_fun (gen_ext
        (f := cubicalBoundary.comp (cubicalPrism H) + (cubicalPrism H).comp cubicalBoundary)
        (g := cubicalMap (endpoint H 0) - cubicalMap (endpoint H 1)) ?_) c
      intro s
      simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        prism_gen, bd_gen, map_sum, map_zsmul, delta, map_sub, map_gen]
      rw [Fin.sum_univ_succ]
      simp only [sign, Fin.val_zero, pow_zero, one_smul, prism_zero, prism_succ, Fin.val_succ,
        pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
      abel
  · intro X _ A n
    rw [map_eq]
    apply Finsupp.mapDomain_injective
    intro s t e
    exact Subtype.ext (funext fun u => Subtype.ext (congrFun (congrArg Subtype.val e) u))
  · intro X _ c
    refine DFunLike.congr_fun (gen_ext (f := cubicalBoundary.comp sLast) (g := 0) ?_) c
    intro s
    simp only [AddMonoidHom.comp_apply, last_gen, bd_gen, AddMonoidHom.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have hb := i.isLt
      change i.val = 0
      omega
    subst i
    simp only [delta, last_last, sub_self, smul_zero]
  · intro X _ n c
    refine DFunLike.congr_fun (gen_ext (f := cubicalBoundary.comp sLast) (g := sLast.comp cubicalBoundary) ?_) c
    intro s
    simp only [AddMonoidHom.comp_apply, last_gen, bd_gen, map_sum, map_zsmul, delta, map_sub]
    rw [Fin.sum_univ_castSucc]
    simp [sign, last_cast, last_last]
  · intro X _ n
    rw [last_eq]
    apply Finsupp.mapDomain_injective
    intro s t e
    simpa only [last_last] using congrArg (faceCube (Fin.last n) 0) e
