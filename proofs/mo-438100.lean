import OMAStatements.S_mo_438100

namespace OMA.P_mo_438100

open OMA.S_mo_438100 CategoryTheory
universe u
noncomputable section

variable {X Y : TopCat.{u}} {n : ℕ}

lemma gen_ext {A B : Type*} [AddCommGroup B] [Module ℤ B]
    {f g : (A →₀ ℤ) →ₗ[ℤ] B} (h : ∀ s, f (gen s) = g (gen s)) : f = g := by
  apply Finsupp.lhom_ext
  intro s a
  have e : Finsupp.single s a = a • gen s := by simp [gen, Finsupp.smul_single]
  calc
    f (Finsupp.single s a) = a • f (gen s) := e ▸ map_zsmul f a (gen s)
    _ = a • g (gen s) := congrArg (a • ·) (h s)
    _ = g (Finsupp.single s a) := e ▸ (map_zsmul g a (gen s)).symm

lemma lin_gen {A B : Type*} [AddCommGroup B] [Module ℤ B] (f : A → B) (s : A) :
    lin f (gen s) = f s := by
  change Finsupp.linearCombination ℤ f (Finsupp.single s (1 : ℤ)) = f s
  rw [Finsupp.linearCombination_single]
  exact @one_smul ℤ B _ (‹Module ℤ B›.toDistribMulAction.toMulAction) (f s)

lemma qMap_gen (f : X ⟶ Y) (s : Cube X n) :
    qMap f n (gen s) = gen (f.hom.comp s) := lin_gen _ _

lemma nMap_gen (f : X ⟶ Y) (s : {s : Cube X n // ¬ Deg s}) :
    nMap f n (gen s) = πgen (f.hom.comp s.val) := lin_gen _ _

lemma proj_gen (s : Cube X n) : proj X n (gen s) = πgen s := lin_gen _ _

lemma nD_gen (s : {s : Cube X (n + 1) // ¬ Deg s}) :
    nD X n (gen s) = proj X n (qD X n (gen s.val)) := lin_gen _ _

lemma πgen_deg (s : Cube X n) (h : Deg s) : πgen s = 0 := dif_neg (not_not_intro h)

lemma πgen_non (s : Cube X n) (h : ¬ Deg s) : πgen s = gen ⟨s, h⟩ := dif_pos h

abbrev sign {m : ℕ} (i : Fin m) : ℤ := (-1) ^ i.val

abbrev delta (i : Fin (n + 1)) (s : Cube X (n + 1)) : Q X n :=
  gen (face i 0 s) - gen (face i 1 s)

lemma bd_gen (s : Cube X (n + 1)) :
    qD X n (gen s) = ∑ i, sign i • delta i s := lin_gen _ _

abbrev insertCoord {n : ℕ} (i : Fin (n + 1)) : I → Box n → Box (n + 1) :=
  Fin.insertNth (α := fun _ => I) i

lemma insert_eq (i : Fin (n + 1)) (b : I) (x : Box n) : insertCoord i b x i = b :=
  Fin.insertNth_apply_same _ _ _

lemma insert_skip (i : Fin (n + 1)) (b : I) (x : Box n) (j : Fin n) :
    insertCoord i b x (i.succAbove j) = x j := Fin.insertNth_apply_succAbove _ _ _ _

lemma insert_at (i k : Fin (n + 1)) (a : I) (t : Box n)
    (h : k.val = i.val) : insertCoord i a t k = a := by
  have e : k = i := Fin.ext h
  subst k
  exact insert_eq _ _ _

lemma insert_below (i k : Fin (n + 1)) (a : I) (t : Box n)
    (h : k.val < i.val) : insertCoord i a t k = t ⟨k.val, by omega⟩ :=
  by
    unfold insertCoord
    rw [Fin.insertNth_apply_below h, eq_rec_constant]
    congr 1

lemma insert_above (i k : Fin (n + 1)) (a : I) (t : Box n)
    (h : i.val < k.val) : insertCoord i a t k = t ⟨k.val - 1, by omega⟩ :=
  by
    unfold insertCoord
    rw [Fin.insertNth_apply_above h, eq_rec_constant]
    congr 1

def swapIdx (p : Fin (n + 2) × Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  if h : p.2.val < p.1.val then (p.2.castSucc, ⟨p.1.val - 1, by omega⟩)
  else (p.2.succ, ⟨p.1.val, by omega⟩)

theorem swap_twice (p : Fin (n + 2) × Fin (n + 1)) : swapIdx (swapIdx p) = p := by
  rcases p with ⟨j,i⟩
  by_cases h : i.val < j.val
  · have hh : ¬ j.val - 1 < i.val := by omega
    simp only [swapIdx, dif_pos h, Fin.val_mk, Fin.val_castSucc, dif_neg hh]
    apply Prod.ext <;> (apply Fin.ext; simp <;> omega)
  · have hh : j.val < i.val + 1 := by omega
    simp only [swapIdx, dif_neg h, Fin.val_mk, Fin.val_succ, dif_pos hh]
    rfl

theorem swap_ne (p : Fin (n + 2) × Fin (n + 1)) : swapIdx p ≠ p := by
  rcases p with ⟨j,i⟩
  intro h
  have e := congrArg (fun q : Fin (n + 2) × Fin (n + 1) => q.1.val) h
  by_cases hh : i.val < j.val
  · simp only [swapIdx, dif_pos hh, Fin.val_castSucc] at e
    omega
  · simp only [swapIdx, dif_neg hh, Fin.val_succ] at e
    omega

theorem face_swap (j : Fin (n + 2)) (i : Fin (n + 1)) (h : i.val < j.val)
    (a b : I) (s : Cube X (n + 2)) :
    face i a (face j b s) =
      face (⟨j.val - 1, by omega⟩ : Fin (n + 1)) b (face i.castSucc a s) := by
  ext t
  apply congrArg s
  funext k
  change insertCoord j b (insertCoord i a t) k =
    insertCoord i.castSucc a (insertCoord ⟨j.val - 1, by omega⟩ b t) k
  rcases lt_trichotomy k.val i.val with hi | hi | hi
  · rw [insert_below j k _ _ (by omega), insert_below i.castSucc k _ _ hi,
      insert_below i _ _ _ hi, insert_below _ _ _ _ (by dsimp; omega)]
  · rw [insert_below j k _ _ (by omega), insert_at i.castSucc k _ _ hi, insert_at i _ _ _ hi]
  · rcases lt_trichotomy k.val j.val with hj | hj | hj
    · rw [insert_below j k _ _ hj, insert_above i.castSucc k _ _ hi,
        insert_above i _ _ _ hi, insert_below _ _ _ _ (by dsimp; omega)]
    · rw [insert_at j k _ _ hj, insert_above i.castSucc k _ _ hi,
        insert_at _ _ _ _ (by dsimp; omega)]
    · rw [insert_above j k _ _ hj, insert_above i.castSucc k _ _ hi,
        insert_above i _ _ _ (by dsimp; omega),
        insert_above _ _ _ _ (by dsimp; omega)]

noncomputable def cross (s : Cube X (n + 2)) (p : Fin (n + 2) × Fin (n + 1)) :
    Q X n := sign p.1 • (sign p.2 • (delta p.2 (face p.1 0 s) -
      delta p.2 (face p.1 1 s)))

theorem cross_low (s : Cube X (n + 2)) (j : Fin (n + 2))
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

theorem bd_bd (s : Cube X (n + 2)) : qD X n (qD X (n + 1) (gen s)) = 0 := by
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

lemma bd_sq (X : TopCat.{u}) (n : ℕ) (c : Q X (n + 2)) :
    qD X n (qD X (n + 1) c) = 0 := by
  exact LinearMap.congr_fun (gen_ext (f := (qD X n).comp (qD X (n + 1))) (g := 0)
    bd_bd) c

lemma deg_comp (f : X ⟶ Y) {s : Cube X n} (h : Deg s) : Deg (f.hom.comp s) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun x y hxy => congrArg f.hom (hi x y hxy)⟩

lemma qMap_d (f : X ⟶ Y) (c : Q X (n + 1)) :
    qD Y n (qMap f (n + 1) c) = qMap f n (qD X n c) := by
  apply LinearMap.congr_fun (f := (qD Y n).comp (qMap f (n + 1)))
    (g := (qMap f n).comp (qD X n)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, qMap_gen, bd_gen, map_sum, map_smul, delta, map_sub]
  rfl

lemma proj_natural (f : X ⟶ Y) (c : Q X n) :
    nMap f n (proj X n c) = proj Y n (qMap f n c) := by
  apply LinearMap.congr_fun (f := (nMap f n).comp (proj X n))
    (g := (proj Y n).comp (qMap f n)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, proj_gen, qMap_gen]
  by_cases hs : Deg s
  · simp [πgen_deg _ hs, πgen_deg _ (deg_comp f hs)]
  · simp only [πgen_non _ hs, nMap_gen]

lemma proj_d_deg (s : Cube X (n + 1)) (hs : Deg s) :
    proj X n (qD X n (gen s)) = 0 := by
  obtain ⟨d, hd⟩ := hs
  rw [bd_gen, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rcases eq_or_ne i d with rfl | h
  · have e : face i 0 s = face i 1 s := by
      ext x
      apply hd
      intro k hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      exact (insert_skip i 0 x j).trans (insert_skip i 1 x j).symm
    simp [delta, e]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h.symm
    have hh (b : I) : Deg (face i b s) := by
      refine ⟨j, fun t u ht => hd _ _ ?_⟩
      intro k hk
      rcases eq_or_ne k i with rfl | hki
      · simp only [facePoint, ContinuousMap.coe_mk, insert_eq]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
        simp only [facePoint, ContinuousMap.coe_mk, insert_skip]
        exact ht l (fun e => hk (e ▸ hj))
    simp [delta, proj_gen, πgen_deg _ (hh 0), πgen_deg _ (hh 1)]

lemma proj_d (c : Q X (n + 1)) :
    nD X n (proj X (n + 1) c) = proj X n (qD X n c) := by
  apply LinearMap.congr_fun (f := (nD X n).comp (proj X (n + 1)))
    (g := (proj X n).comp (qD X n)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, proj_gen]
  by_cases hs : Deg s
  · simp [πgen_deg _ hs, proj_d_deg _ hs]
  · simp only [πgen_non _ hs, nD_gen]

def inc (X : TopCat.{u}) (n : ℕ) : N X n →ₗ[ℤ] Q X n :=
  lin fun s => gen s.val

lemma proj_inc (c : N X n) : proj X n (inc X n c) = c := by
  apply LinearMap.congr_fun (f := (proj X n).comp (inc X n)) (g := LinearMap.id) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, inc, lin_gen, proj_gen, πgen_non _ s.property,
    LinearMap.id_apply]

lemma nD_sq (X : TopCat.{u}) (n : ℕ) (c : N X (n + 2)) :
    nD X n (nD X (n + 1) c) = 0 := by
  rw [← proj_inc c, proj_d, proj_d, bd_sq, map_zero]

lemma nMap_d (f : X ⟶ Y) (c : N X (n + 1)) :
    nD Y n (nMap f (n + 1) c) = nMap f n (nD X n c) := by
  rw [← proj_inc c, proj_natural, proj_d, proj_d, proj_natural, qMap_d]

/- Reset a coordinate to zero. Taking the differences for all coordinates
gives a natural section of the projection to normalized chains. -/
def clamp {n : ℕ} (i : Fin n) : C(Box n, Box n) :=
  ⟨fun x j => if j = i then 0 else x j, continuous_pi fun j => by
    by_cases h : j = i
    · simpa only [if_pos h] using (continuous_const : Continuous fun _ : Box n => (0 : I))
    · simpa only [if_neg h] using (continuous_apply j : Continuous fun x : Box n => x j)⟩

lemma clamp_deg (s : Cube X n) (i : Fin n) : Deg (s.comp (clamp i)) := by
  refine ⟨i, fun x y h => congrArg s ?_⟩
  funext j
  by_cases hj : j = i
  · simp [clamp, hj]
  · simp [clamp, hj, h j hj]

lemma clamp_preserve (s : Cube X n) (i j : Fin n)
    (h : ∀ x y, (∀ k ≠ j, x k = y k) → s x = s y) :
    ∀ x y, (∀ k ≠ j, x k = y k) → (s.comp (clamp i)) x = (s.comp (clamp i)) y := by
  intro x y hxy
  apply h
  intro k hk
  by_cases hki : k = i
  · simp [clamp, hki]
  · simp [clamp, hki, hxy k hk]

lemma clamp_fixed (s : Cube X n) (i : Fin n)
    (h : ∀ x y, (∀ k ≠ i, x k = y k) → s x = s y) :
    s.comp (clamp i) = s := by
  ext x
  apply h
  intro k hk
  simp [clamp, hk]

def normalize : List (Fin n) → Cube X n → Q X n
  | [], s => gen s
  | i :: is, s => normalize is s - normalize is (s.comp (clamp i))

lemma normalize_kills (is : List (Fin n)) (j : Fin n) (hj : j ∈ is) (s : Cube X n)
    (h : ∀ x y, (∀ k ≠ j, x k = y k) → s x = s y) : normalize is s = 0 := by
  induction is generalizing s with
  | nil => simp at hj
  | cons i is ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · simp only [normalize, clamp_fixed s j h, sub_self]
    · simp only [normalize, ih hj s h, ih hj _ (clamp_preserve s i j h), sub_self]

lemma normalize_proj (is : List (Fin n)) (s : Cube X n) :
    proj X n (normalize is s) = πgen s := by
  induction is generalizing s with
  | nil => exact proj_gen s
  | cons i is ih =>
    simp [normalize, ih, πgen_deg _ (clamp_deg s i)]

lemma normalize_nat (is : List (Fin n)) (f : X ⟶ Y) (s : Cube X n) :
    qMap f n (normalize is s) = normalize is (f.hom.comp s) := by
  induction is generalizing s with
  | nil => exact qMap_gen f s
  | cons i is ih =>
    simp only [normalize, map_sub, ih]
    rfl

def allCoords (n : ℕ) : List (Fin n) := List.ofFn id

def liftNorm (X : TopCat.{u}) (n : ℕ) : N X n →ₗ[ℤ] Q X n :=
  lin fun s => normalize (allCoords n) s.val

lemma liftNorm_proj (s : Cube X n) :
    liftNorm X n (πgen s) = normalize (allCoords n) s := by
  by_cases h : Deg s
  · rw [πgen_deg _ h, map_zero]
    obtain ⟨j, hj⟩ := h
    exact (normalize_kills _ j (by simp [allCoords]) s hj).symm
  · simp only [πgen_non _ h, liftNorm, lin_gen]

lemma proj_liftNorm (c : N X n) : proj X n (liftNorm X n c) = c := by
  apply LinearMap.congr_fun (f := (proj X n).comp (liftNorm X n)) (g := LinearMap.id) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, liftNorm, lin_gen, normalize_proj, πgen_non _ s.property,
    LinearMap.id_apply]

lemma liftNorm_nat (f : X ⟶ Y) (c : N X n) :
    qMap f n (liftNorm X n c) = liftNorm Y n (nMap f n c) := by
  apply LinearMap.congr_fun (f := (qMap f n).comp (liftNorm X n))
    (g := (liftNorm Y n).comp (nMap f n)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, liftNorm] at *
  rw [lin_gen, normalize_nat, nMap_gen]
  exact (liftNorm_proj (f.hom.comp s.val)).symm

def boxModel (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Box n))

def universal (n : ℕ) : Cube (boxModel n) n := ⟨ULift.up, continuous_uliftUp⟩

def realized (s : Cube X n) : boxModel n ⟶ X :=
  TopCat.ofHom ⟨fun x => s x.down, s.continuous.comp continuous_uliftDown⟩

lemma realized_gen (s : Cube X n) :
    qMap (realized s) n (gen (universal n)) = gen s := by
  rw [qMap_gen]
  rfl

def origin (n : ℕ) : boxModel.{u} n := ULift.up fun _ => 0

def contraction (n : ℕ) : C(I × boxModel.{u} n, boxModel.{u} n) :=
  ⟨fun p => ULift.up fun j => Set.Icc.convexComb (p.2.down j) 0 p.1,
    continuous_uliftUp.comp (continuous_pi fun j => by
      have h : Continuous (fun p : I × boxModel.{u} n => (p.2.down j, (0 : I), p.1)) :=
        ((continuous_apply j).comp (continuous_uliftDown.comp continuous_snd)).prodMk
          (continuous_const.prodMk continuous_fst)
      exact (Set.Icc.continuous_convexComb_prod (a := (0 : ℝ)) (b := 1)).comp h)⟩

/- The prism for contraction to a vertex works on both complexes. -/
def prismCube (H : C(I × X, X)) (s : Cube X n) : Cube X (n + 1) :=
  ⟨fun t => H (t 0, s (t ∘ Fin.succ)), H.continuous.comp
    ((continuous_apply 0).prodMk (s.continuous.comp (continuous_pi fun j => continuous_apply j.succ)))⟩

def endpoint (H : C(I × X, X)) (b : I) : X ⟶ X :=
  TopCat.ofHom ⟨fun x => H (b, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma prism_zero (H : C(I × X, X)) (s : Cube X n) (b : I) :
    face 0 b (prismCube H s) = (endpoint H b).hom.comp s := by
  ext t
  change H (insertCoord 0 b t 0, s (insertCoord 0 b t ∘ Fin.succ)) = H (b, s t)
  simp only [insertCoord, Fin.insertNth_zero', Fin.cons_zero]
  rfl

lemma prism_succ (H : C(I × X, X)) (s : Cube X (n + 1)) (i : Fin (n + 1)) (b : I) :
    face i.succ b (prismCube H s) = prismCube H (face i b s) := by
  ext t
  change H (insertCoord i.succ b t 0, s (insertCoord i.succ b t ∘ Fin.succ)) =
    H (t 0, s (insertCoord i b (t ∘ Fin.succ)))
  have ht : Fin.cons (t 0) (t ∘ Fin.succ) = t := by ext j; cases j using Fin.cases <;> rfl
  rw [← ht]
  simp only [insertCoord, Fin.insertNth_succ_cons, Fin.cons_zero]
  rfl

lemma prism_deg (H : C(I × X, X)) (s : Cube X n) (h : Deg s) :
    Deg (prismCube H s) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i.succ, fun t u ht => ?_⟩
  change H (t 0, s (t ∘ Fin.succ)) = H (u 0, s (u ∘ Fin.succ))
  apply congrArg₂ (fun a b => H (a, b))
  · exact ht 0 (fun e => by have he := congrArg Fin.val e; simp at he)
  · exact hi _ _ (fun j hj => ht j.succ (fun e => hj (Fin.succ_inj.mp e)))

def prism (H : C(I × X, X)) (n : ℕ) : Q X n →ₗ[ℤ] Q X (n + 1) :=
  lin fun s => gen (prismCube H s)

lemma prism_bd0 (H : C(I × X, X)) (c : Q X 0) :
    qD X 0 (prism H 0 c) = qMap (endpoint H 0) 0 c - qMap (endpoint H 1) 0 c := by
  apply LinearMap.congr_fun (f := (qD X 0).comp (prism H 0))
    (g := qMap (endpoint H 0) 0 - qMap (endpoint H 1) 0) _ c
  apply gen_ext
  intro s
  simp [LinearMap.comp_apply, prism, lin_gen, bd_gen, delta, prism_zero, qMap_gen]

lemma prism_bd (H : C(I × X, X)) (c : Q X (n + 1)) :
    qD X (n + 1) (prism H (n + 1) c) + prism H n (qD X n c) =
      qMap (endpoint H 0) (n + 1) c - qMap (endpoint H 1) (n + 1) c := by
  apply LinearMap.congr_fun
    (f := (qD X (n + 1)).comp (prism H (n + 1)) + (prism H n).comp (qD X n))
    (g := qMap (endpoint H 0) (n + 1) - qMap (endpoint H 1) (n + 1)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, prism, lin_gen,
    bd_gen, map_sum, map_smul, delta, map_sub, qMap_gen]
  rw [Fin.sum_univ_succ]
  simp only [sign, Fin.val_zero, pow_zero, one_smul, prism_zero, prism_succ, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
  abel

def nPrism (H : C(I × X, X)) (n : ℕ) : N X n →ₗ[ℤ] N X (n + 1) :=
  lin fun s => πgen (prismCube H s.val)

lemma proj_prism (H : C(I × X, X)) (c : Q X n) :
    nPrism H n (proj X n c) = proj X (n + 1) (prism H n c) := by
  apply LinearMap.congr_fun (f := (nPrism H n).comp (proj X n))
    (g := (proj X (n + 1)).comp (prism H n)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, proj_gen, prism, lin_gen]
  by_cases hs : Deg s
  · simp [πgen_deg _ hs, πgen_deg _ (prism_deg H s hs)]
  · simp only [πgen_non _ hs, nPrism, lin_gen]

lemma nPrism_bd0 (H : C(I × X, X)) (c : N X 0) :
    nD X 0 (nPrism H 0 c) = nMap (endpoint H 0) 0 c - nMap (endpoint H 1) 0 c := by
  obtain ⟨c, rfl⟩ : ∃ x, proj X 0 x = c := ⟨inc X 0 c, proj_inc c⟩
  rw [proj_prism, proj_d, prism_bd0, map_sub, proj_natural, proj_natural]

lemma nPrism_bd (H : C(I × X, X)) (c : N X (n + 1)) :
    nD X (n + 1) (nPrism H (n + 1) c) + nPrism H n (nD X n c) =
      nMap (endpoint H 0) (n + 1) c - nMap (endpoint H 1) (n + 1) c := by
  obtain ⟨c, rfl⟩ : ∃ x, proj X (n + 1) x = c := ⟨inc X _ c, proj_inc c⟩
  rw [proj_prism, proj_d, proj_d, proj_prism, ← map_add, prism_bd, map_sub, proj_natural,
    proj_natural]

lemma qMap_id (c : Q X n) : qMap (𝟙 X) n c = c := by
  apply LinearMap.congr_fun (f := qMap (𝟙 X) n) (g := LinearMap.id) _ c
  apply gen_ext
  intro s
  rw [qMap_gen]
  congr 1

lemma qMap_comp {Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (c : Q X n) :
    qMap (f ≫ g) n c = qMap g n (qMap f n c) := by
  apply LinearMap.congr_fun (f := qMap (f ≫ g) n)
    (g := (qMap g n).comp (qMap f n)) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, qMap_gen]
  rfl

lemma nMap_id (c : N X n) : nMap (𝟙 X) n c = c := by
  obtain ⟨c, rfl⟩ : ∃ x, proj X n x = c := ⟨inc X n c, proj_inc c⟩
  rw [proj_natural, qMap_id]

lemma nMap_comp {Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (c : N X n) :
    nMap (f ≫ g) n c = nMap g n (nMap f n c) := by
  obtain ⟨c, rfl⟩ : ∃ x, proj X n x = c := ⟨inc X n c, proj_inc c⟩
  rw [proj_natural, qMap_comp, proj_natural, proj_natural]

def qAug (X : TopCat.{u}) (n : ℕ) : Q X n →ₗ[ℤ] ℤ := lin fun _ => 1

def nAug (X : TopCat.{u}) : N X 0 →ₗ[ℤ] ℤ := lin fun _ => 1

lemma qAug_map (f : X ⟶ Y) (c : Q X n) : qAug Y n (qMap f n c) = qAug X n c := by
  apply LinearMap.congr_fun (f := (qAug Y n).comp (qMap f n)) (g := qAug X n) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, qMap_gen, qAug, lin_gen]

lemma qAug_d (c : Q X (n + 1)) : qAug X n (qD X n c) = 0 := by
  apply LinearMap.congr_fun (f := (qAug X n).comp (qD X n)) (g := 0) _ c
  apply gen_ext
  intro s
  simp [bd_gen, delta, qAug, lin_gen]

lemma no_deg_zero (s : Cube X 0) : ¬ Deg s := by
  rintro ⟨i, _⟩
  exact Fin.elim0 i

lemma nAug_proj (c : Q X 0) : nAug X (proj X 0 c) = qAug X 0 c := by
  apply LinearMap.congr_fun (f := (nAug X).comp (proj X 0)) (g := qAug X 0) _ c
  apply gen_ext
  intro s
  simp only [LinearMap.comp_apply, proj_gen, πgen_non _ (no_deg_zero s), nAug, qAug, lin_gen]

lemma nAug_map (f : X ⟶ Y) (c : N X 0) : nAug Y (nMap f 0 c) = nAug X c := by
  obtain ⟨c, rfl⟩ : ∃ x, proj X 0 x = c := ⟨inc X 0 c, proj_inc c⟩
  rw [proj_natural, nAug_proj, nAug_proj, qAug_map]

lemma nAug_d (c : N X 1) : nAug X (nD X 0 c) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ x, proj X 1 x = c := ⟨inc X 1 c, proj_inc c⟩
  rw [proj_d, nAug_proj, qAug_d]

def constCube (x : X) (n : ℕ) : Cube X n := ContinuousMap.const _ x

def constMap (x : X) : X ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)

lemma qD_const (x : X) (n : ℕ) : qD X n (gen (constCube x (n + 1))) = 0 := by
  rw [bd_gen]
  apply Finset.sum_eq_zero
  intro i _
  have h (b : I) : face i b (constCube x (n + 1)) = constCube x n := rfl
  simp [delta, h]

lemma qMap_const (x : X) (c : Q X n) :
    qMap (constMap x) n c = qAug X n c • gen (constCube x n) := by
  have h : qMap (constMap x) n =
      ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (gen (constCube x n))).comp (qAug X n) := by
    apply gen_ext
    intro s
    simp only [qMap_gen, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      qAug, lin_gen, one_smul]
    rfl
  exact LinearMap.congr_fun h c

lemma nMap_const_zero (x : X) (c : N X 0) :
    nMap (constMap x) 0 c = nAug X c • πgen (constCube x 0) := by
  obtain ⟨c, rfl⟩ : ∃ y, proj X 0 y = c := ⟨inc X 0 c, proj_inc c⟩
  rw [proj_natural, qMap_const, map_smul, proj_gen, nAug_proj]

lemma nMap_const_succ (x : X) (c : N X (n + 1)) : nMap (constMap x) (n + 1) c = 0 := by
  obtain ⟨c, rfl⟩ : ∃ y, proj X (n + 1) y = c := ⟨inc X (n + 1) c, proj_inc c⟩
  rw [proj_natural, qMap_const, map_smul, proj_gen,
    πgen_deg _ ⟨0, fun _ _ _ => rfl⟩, smul_zero]

lemma contraction_zero (k : ℕ) : endpoint (contraction.{u} k) 0 = 𝟙 (boxModel k) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  funext j
  exact Set.Icc.convexComb_zero _ _

lemma contraction_one (k : ℕ) :
    endpoint (contraction.{u} k) 1 = constMap (origin k) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  funext j
  exact Set.Icc.convexComb_one _ _

lemma norm_fill_zero (k : ℕ) (c : N (boxModel.{u} k) 0) (a : nAug _ c = 0) :
    ∃ b, nD _ 0 b = c := by
  refine ⟨nPrism (contraction k) 0 c, ?_⟩
  rw [nPrism_bd0, contraction_zero, contraction_one, nMap_id, nMap_const_zero, a,
    zero_smul, sub_zero]

lemma norm_fill_succ (k n : ℕ) (c : N (boxModel.{u} k) (n + 1)) (h : nD _ n c = 0) :
    ∃ b, nD _ (n + 1) b = c := by
  have hr := nPrism_bd (contraction k) c
  rw [h, map_zero, add_zero, contraction_zero, contraction_one, nMap_id, nMap_const_succ,
    sub_zero] at hr
  exact ⟨_, hr⟩

abbrev norm : Data.{u} := ⟨fun X n => ModuleCat.of ℤ (N X n), nMap, nD⟩

def shiftAug (X : TopCat.{u}) : (n : ℕ) → Shifted X n →ₗ[ℤ] ℤ
  | 0 => nAug X
  | n + 1 => (shiftAug X n).comp (LinearMap.snd ℤ _ _)

lemma shiftAug_map (f : X ⟶ Y) :
    ∀ (n : ℕ) (c : Shifted X n), shiftAug Y n (shiftedMap f n c) = shiftAug X n c
  | 0, c => nAug_map f c
  | n + 1, c => shiftAug_map f n c.2

lemma shiftAug_d (X : TopCat.{u}) :
    ∀ (n : ℕ) (c : Shifted X (n + 1)), shiftAug X n (shiftedD X n c) = 0
  | 0, c => nAug_d c.1
  | n + 1, c => shiftAug_d X n c.2

lemma shiftedMap_id (X : TopCat.{u}) : ∀ (n : ℕ) (c : Shifted X n),
    shiftedMap (𝟙 X) n c = c
  | 0, c => nMap_id c
  | n + 1, c => Prod.ext (nMap_id c.1) (shiftedMap_id X n c.2)

lemma shiftedMap_comp {Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ (n : ℕ) (c : Shifted X n), shiftedMap (f ≫ g) n c = shiftedMap g n (shiftedMap f n c)
  | 0, c => nMap_comp f g c
  | n + 1, c => Prod.ext (nMap_comp f g c.1) (shiftedMap_comp f g n c.2)

lemma shiftedMap_d (f : X ⟶ Y) : ∀ (n : ℕ) (c : Shifted X (n + 1)),
    shiftedD Y n (shiftedMap f (n + 1) c) = shiftedMap f n (shiftedD X n c)
  | 0, c => nMap_d f c.1
  | n + 1, c => Prod.ext (nMap_d f c.1) (shiftedMap_d f n c.2)

lemma shiftedD_sq (X : TopCat.{u}) : ∀ (n : ℕ) (c : Shifted X (n + 2)),
    shiftedD X n (shiftedD X (n + 1) c) = 0
  | 0, c => nD_sq X 0 c.1
  | n + 1, c => Prod.ext (nD_sq X (n + 1) c.1) (shiftedD_sq X n c.2)

def shiftCycle (X : TopCat.{u}) : (n : ℕ) → Shifted X n → Prop
  | 0, _ => True
  | n + 1, c => shiftedD X n c = 0

lemma shift_fill (k : ℕ) : ∀ (n : ℕ) (c : Shifted (boxModel.{u} k) n),
    shiftCycle _ n c → shiftAug _ n c = 0 → ∃ b, shiftedD _ n b = c
  | 0, c, _, ha => by
    obtain ⟨b, hb⟩ := norm_fill_zero k c ha
    exact ⟨(b, 0), hb⟩
  | n + 1, c, hc, ha => by
    have hc₁ : nD _ n c.1 = 0 := by
      cases n with
      | zero => exact hc
      | succ n => exact congrArg Prod.fst hc
    have hc₂ : shiftCycle _ n c.2 := by
      cases n with
      | zero => trivial
      | succ n => exact congrArg Prod.snd hc
    obtain ⟨b₁, hb₁⟩ := norm_fill_succ k n c.1 hc₁
    obtain ⟨b₂, hb₂⟩ := shift_fill k n c.2 hc₂ ha
    exact ⟨(b₁, b₂), Prod.ext hb₁ hb₂⟩

def shiftUnit (X : TopCat.{u}) (x : X) : (n : ℕ) → Shifted X n
  | 0 => πgen (constCube x 0)
  | n + 1 => (0, shiftUnit X x n)

lemma shiftAug_unit (X : TopCat.{u}) (x : X) :
    ∀ n, shiftAug X n (shiftUnit X x n) = 1
  | 0 => by
    change nAug X (πgen (constCube x 0)) = 1
    rw [πgen_non _ (no_deg_zero _)]
    exact lin_gen _ _
  | n + 1 => shiftAug_unit X x n

lemma shiftedD_unit (X : TopCat.{u}) (x : X) :
    ∀ n, shiftedD X n (shiftUnit X x (n + 1)) = 0
  | 0 => (nD X 0).map_zero
  | n + 1 => Prod.ext ((nD X (n + 1)).map_zero) (shiftedD_unit X x n)

section Lifting

variable {F G H : Data.{u}}

structure Functorial (F : Data.{u}) : Prop where
  id : ∀ X n (c : F.C X n), F.map (𝟙 X) n c = c
  comp : ∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) n (c : F.C X n),
    F.map (f ≫ g) n c = F.map g n (F.map f n c)

structure Lawful (F : Data.{u}) : Prop extends Functorial F where
  sq : ∀ X n (c : F.C X (n + 2)), F.d X n (F.d X (n + 1) c) = 0
  comm : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) n (c : F.C X (n + 1)),
    F.d Y n (F.map f (n + 1) c) = F.map f n (F.d X n c)

def identity (F : Data.{u}) (n : ℕ) : Op F F n n :=
  ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

def compOp {a b c : ℕ} (f : Op F G a b) (g : Op G H b c) : Op F H a c :=
  ⟨fun X => (g.app X).comp (f.app X), fun p x => by
    simp only [LinearMap.comp_apply, g.natural p, f.natural p]⟩

def subOp {a b : ℕ} (f g : Op F G a b) : Op F G a b :=
  ⟨fun X => f.app X - g.app X, fun p x => by
    simp only [LinearMap.sub_apply, map_sub, f.natural p, g.natural p]⟩

def dOp (l : Lawful F) (n : ℕ) : Op F F (n + 1) n :=
  ⟨fun X => F.d X n, fun f c => (l.comm f n c).symm⟩

def zeroOp (F G : Data.{u}) (a b : ℕ) : Op F G a b :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

/- A lifting problem need only be solved on the cube models. In an
unnormalized chain group the identity cube supplies a universal generator. -/
def HasLift (F : Data.{u}) (n : ℕ) : Prop :=
  ∀ (G H : Data.{u}) (_hG : Functorial G) (p q : ℕ)
    (T : Op G H p q) (f : Op F H n q),
    (∀ k (c : F.C (boxModel k) n), ∃ b, T.app (boxModel k) b = f.app (boxModel k) c) →
    ∃ g : Op F G n p, ∀ X c, T.app X (g.app X c) = f.app X c

lemma cube_lift (n : ℕ) : HasLift cubical.{u} n := by
  intro G H hG p q T f hex
  let z : cubical.C (boxModel.{u} n) n := gen (universal.{u} n)
  obtain ⟨b, hb⟩ := hex n z
  let g (X : TopCat.{u}) : Q X n →ₗ[ℤ] G.C X p :=
    lin fun s => G.map (realized s) p b
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro X Y f c
    apply LinearMap.congr_fun
      (f := (G.map f p).comp (g X)) (g := (g Y).comp (qMap f n)) _ c
    apply gen_ext
    intro s
    simp only [LinearMap.comp_apply, g, lin_gen, qMap_gen]
    exact (hG.comp (realized s) f p b).symm
  · intro X c
    apply LinearMap.congr_fun (f := (T.app X).comp (g X)) (g := f.app X) _ c
    apply gen_ext
    intro s
    simp only [LinearMap.comp_apply, g, lin_gen]
    rw [← T.natural, hb]
    exact (f.natural (realized s) z).trans (congrArg (f.app X) (realized_gen s))

lemma lift_retract {a b : ℕ} (h : HasLift G b) (i : Op F G a b) (r : Op G F b a)
    (hr : ∀ X c, r.app X (i.app X c) = c) : HasLift F a := by
  intro U V hU p q T f hf
  obtain ⟨g, hg⟩ := h U V hU p q T (compOp r f) (fun k c => hf k (r.app _ c))
  refine ⟨compOp i g, fun X c => ?_⟩
  exact (hg X (i.app X c)).trans (congrArg (f.app X) (hr X c))

lemma lift_sum {J : Data.{u}} {a b c : ℕ} (hG : HasLift G b) (hJ : HasLift J c)
    (pG : Op F G a b) (iG : Op G F b a) (pJ : Op F J a c) (iJ : Op J F c a)
    (hs : ∀ X x, iG.app X (pG.app X x) + iJ.app X (pJ.app X x) = x) :
    HasLift F a := by
  intro U V hU p q T f hf
  obtain ⟨g, hg⟩ := hG U V hU p q T (compOp iG f) (fun k c => hf k (iG.app _ c))
  obtain ⟨j, hj⟩ := hJ U V hU p q T (compOp iJ f) (fun k c => hf k (iJ.app _ c))
  let b₁ := compOp pG g
  let b₂ := compOp pJ j
  refine ⟨⟨fun X => b₁.app X + b₂.app X, ?_⟩, ?_⟩
  · intro X Y f x
    simp only [LinearMap.add_apply, map_add, b₁.natural f, b₂.natural f]
  · intro X x
    change T.app X (g.app X (pG.app X x) + j.app X (pJ.app X x)) = f.app X x
    rw [map_add, hg, hj]
    change f.app X (iG.app X (pG.app X x)) + f.app X (iJ.app X (pJ.app X x)) = f.app X x
    rw [← map_add, hs]

lemma norm_lift (n : ℕ) : HasLift norm.{u} n := by
  apply lift_retract (cube_lift n)
    ⟨fun X => liftNorm X n, liftNorm_nat⟩
    ⟨fun X => proj X n, proj_natural⟩
  exact fun _ => proj_liftNorm

lemma shifted_lift : ∀ n, HasLift shifted.{u} n
  | 0 => lift_retract (norm_lift 0)
      ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
      ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩ (fun _ _ => rfl)
  | n + 1 => by
    let p₁ : Op shifted norm (n + 1) (n + 1) := ⟨fun _ => LinearMap.fst ℤ _ _, fun _ _ => rfl⟩
    let p₂ : Op shifted shifted (n + 1) n := ⟨fun X => LinearMap.snd ℤ (N X (n + 1)) (Shifted X n), fun _ _ => rfl⟩
    let i₁ : Op norm shifted (n + 1) (n + 1) :=
      ⟨fun X => @LinearMap.inl ℤ (N X (n + 1)) (Shifted X n) _ _ _ _ _,
        fun f c => Prod.ext rfl ((shiftedMap f n).map_zero)⟩
    let i₂ : Op shifted shifted n (n + 1) :=
      ⟨fun X => @LinearMap.inr ℤ (N X (n + 1)) (Shifted X n) _ _ _ _ _,
        fun f c => Prod.ext ((nMap f (n + 1)).map_zero) rfl⟩
    apply lift_sum (norm_lift (n + 1)) (shifted_lift n) p₁ i₁ p₂ i₂
    intro X c
    change (c.1 + 0, 0 + c.2) = (c.1, c.2)
    rw [add_zero, zero_add]

structure Aug (F : Data.{u}) where
  app : (X : TopCat.{u}) → (n : ℕ) → F.C X n →ₗ[ℤ] ℤ
  natural : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) n (c : F.C X n),
    app Y n (F.map f n c) = app X n c
  d_zero : ∀ X n (c : F.C X (n + 1)), app X n (F.d X n c) = 0

def observed (H : Data.{u}) (q : ℕ) : Data.{u} where
  C X _ := @ModuleCat.of ℤ _ (H.C X q × ℤ) _ Prod.instModule
  map f _ := (H.map f q).prodMap LinearMap.id
  d _ _ := 0

def observe {p q : ℕ} (T : Op G H p q) (A : Aug G) : Op G (observed H q) p 0 where
  app X := (T.app X).prod (A.app X p)
  natural f c := Prod.ext (T.natural f c) (A.natural f p c).symm

lemma lift_observed {n p q : ℕ} (lp : HasLift F n) (lg : Functorial G)
    (T : Op G H p q) (A : Aug G) (f : Op F H n q) (B : Aug F)
    (hh : ∀ k (c : F.C (boxModel k) n), ∃ b,
      T.app (boxModel k) b = f.app (boxModel k) c ∧ A.app _ p b = B.app _ n c) :
    ∃ g : Op F G n p, (∀ X c, T.app X (g.app X c) = f.app X c) ∧
      ∀ X c, A.app X p (g.app X c) = B.app X n c := by
  obtain ⟨g, hg⟩ := lp G (observed H q) lg p 0 (observe T A) (observe f B) (by
    intro k c
    obtain ⟨b, hb, ha⟩ := hh k c
    exact ⟨b, Prod.ext hb ha⟩)
  exact ⟨g, fun X c => congrArg Prod.fst (hg X c), fun X c => congrArg Prod.snd (hg X c)⟩

def zeroAug (F : Data.{u}) : Aug F :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Lifting

section AcyclicModels

variable {F G H : Data.{u}}

def Cycles (F : Data.{u}) (X : TopCat.{u}) : (n : ℕ) → F.C X n → Prop
  | 0, _ => True
  | n + 1, c => F.d X n c = 0

lemma boundary_cycle (L : Lawful F) (X : TopCat.{u}) (n : ℕ) (c : F.C X (n + 1)) :
    Cycles F X n (F.d X n c) := by
  cases n with
  | zero => trivial
  | succ n => exact L.sq X n c

structure Models (F : Data.{u}) (A : Aug F) where
  unit : (k n : ℕ) → F.C (boxModel k) n
  aug_unit : ∀ k n, A.app (boxModel k) n (unit k n) = 1
  d_unit : ∀ k n, F.d (boxModel k) n (unit k (n + 1)) = 0
  fill : ∀ k n (c : F.C (boxModel k) n), Cycles F _ n c → A.app _ n c = 0 →
    ∃ b, F.d (boxModel k) n b = c

lemma fill_aug {A : Aug F} (M : Models F A) (k n : ℕ) (c : F.C (boxModel k) n)
    (hc : Cycles F _ n c) (ha : A.app _ n c = 0) (z : ℤ) :
    ∃ b, F.d (boxModel k) n b = c ∧ A.app (boxModel k) (n + 1) b = z := by
  obtain ⟨b, hb⟩ := M.fill k n c hc ha
  let d := z - A.app (boxModel k) (n + 1) b
  refine ⟨b + d • M.unit k (n + 1), ?_, ?_⟩
  · rw [map_add, map_zsmul, M.d_unit, zsmul_zero, add_zero, hb]
  · rw [map_add, map_zsmul, M.aug_unit, Int.zsmul_eq_mul, mul_one]
    dsimp [d]
    abel

structure MapAt (A : Aug F) (B : Aug G) (n : ℕ) where
  op : Op F G n n
  aug : ∀ X c, B.app X n (op.app X c) = A.app X n c
  cycle : ∀ X c, Cycles F X n c → Cycles G X n (op.app X c)

def startMap (A : Aug F) {B : Aug G} (lg : Functorial G) (M : Models G B)
    (lp : HasLift F 0) : MapAt A B 0 := by
  have e := lift_observed lp lg (zeroOp G G 0 0) B (zeroOp F G 0 0) A (by
    intro k c
    exact ⟨A.app _ 0 c • M.unit k 0, rfl, by
      rw [map_zsmul, M.aug_unit, Int.zsmul_eq_mul, mul_one]⟩)
  exact ⟨e.choose, e.choose_spec.2, fun _ _ _ => trivial⟩

/- Extend an augmentation-preserving chain map by lifting its boundary
in the next degree. The cycle invariant permits the next extension. -/
def stepMap {A : Aug F} {B : Aug G} (lf : Lawful F) (lg : Lawful G) (M : Models G B)
    {n : ℕ} (lp : HasLift F (n + 1)) (m : MapAt A B n) :
    {m' : MapAt A B (n + 1) // ∀ X c, G.d X n (m'.op.app X c) = m.op.app X (F.d X n c)} := by
  have e := lift_observed lp lg.toFunctorial (dOp lg n) B (compOp (dOp lf n) m.op) A (by
    intro k c
    apply fill_aug M
    · exact m.cycle _ _ (boundary_cycle lf _ n c)
    · exact (m.aug _ _).trans (A.d_zero _ n c))
  have he (X : TopCat.{u}) (c) : G.d X n (e.choose.app X c) = m.op.app X (F.d X n c) :=
    e.choose_spec.1 X c
  refine ⟨⟨e.choose, e.choose_spec.2, ?_⟩, he⟩
  intro X c hc
  change F.d X n c = 0 at hc
  change G.d X n (e.choose.app X c) = 0
  rw [he, hc, map_zero]

def mapAt (A : Aug F) {B : Aug G} (lf : Lawful F) (lg : Lawful G) (M : Models G B)
    (lp : ∀ n, HasLift F n) : (n : ℕ) → MapAt A B n
  | 0 => startMap A lg.toFunctorial M (lp 0)
  | n + 1 => (stepMap lf lg M (lp (n + 1)) (mapAt A lf lg M lp n)).val

def makeMap (A : Aug F) {B : Aug G} (lf : Lawful F) (lg : Lawful G) (M : Models G B)
    (lp : ∀ n, HasLift F n) : ChainMap F G where
  op n := (mapAt A lf lg M lp n).op
  comm X n c := (stepMap lf lg M (lp (n + 1)) (mapAt A lf lg M lp n)).property X c

lemma makeMap_aug (A : Aug F) {B : Aug G} (lf : Lawful F) (lg : Lawful G) (M : Models G B)
    (lp : ∀ n, HasLift F n) (X : TopCat.{u}) (n : ℕ) (c : F.C X n) :
    B.app X n (((makeMap A lf lg M lp).op n).app X c) = A.app X n c :=
  (mapAt A lf lg M lp n).aug X c

def idChain (F : Data.{u}) : ChainMap F F := ⟨identity F, fun _ _ _ => rfl⟩

def compChain (f : ChainMap F G) (g : ChainMap G H) : ChainMap F H :=
  ⟨fun n => compOp (f.op n) (g.op n), fun X n c => by
    simp only [compOp, LinearMap.comp_apply, g.comm, f.comm]⟩

def diff (f g : ChainMap F G) (n : ℕ) : Op F G n n := subOp (f.op n) (g.op n)

lemma diff_comm (f g : ChainMap F G) (X : TopCat.{u}) (n : ℕ) (c : F.C X (n + 1)) :
    G.d X n ((diff f g (n + 1)).app X c) = (diff f g n).app X (F.d X n c) := by
  simp only [diff, subOp, LinearMap.sub_apply, map_sub, f.comm, g.comm]

structure HomAt (f g : ChainMap F G) (B : Aug G) (n : ℕ) where
  op : Op F G n (n + 1)
  augZero : ∀ X c, B.app X (n + 1) (op.app X c) = 0
  nextCycle : ∀ X c,
    G.d X n ((diff f g (n + 1)).app X c - op.app X (F.d X n c)) = 0

def startHom {f g : ChainMap F G} {B : Aug G} (lg : Lawful G) (M : Models G B)
    (lp : HasLift F 0)
    (he : ∀ X n c, B.app X n ((f.op n).app X c) = B.app X n ((g.op n).app X c)) :
    {h : HomAt f g B 0 // ∀ X c, G.d X 0 (h.op.app X c) = (diff f g 0).app X c} := by
  have e := lift_observed lp lg.toFunctorial (dOp lg 0) B (diff f g 0) (zeroAug F) (by
    intro k c
    apply fill_aug M
    · trivial
    · change B.app _ 0 ((f.op 0).app _ c - (g.op 0).app _ c) = 0
      rw [map_sub, he, sub_self])
  have hb (X : TopCat.{u}) (c) : G.d X 0 (e.choose.app X c) = (diff f g 0).app X c :=
    e.choose_spec.1 X c
  refine ⟨⟨e.choose, e.choose_spec.2, ?_⟩, hb⟩
  intro X c
  rw [map_sub, diff_comm, hb, sub_self]

/- The obstruction to extending the homotopy is the difference of the
two maps after subtracting the term already supplied in the preceding degree. -/
def stepHom {f g : ChainMap F G} {B : Aug G} (lf : Lawful F) (lg : Lawful G) (M : Models G B)
    {n : ℕ} (lp : HasLift F (n + 1)) (h : HomAt f g B n)
    (he : ∀ X n c, B.app X n ((f.op n).app X c) = B.app X n ((g.op n).app X c)) :
    {h' : HomAt f g B (n + 1) // ∀ X c,
      G.d X (n + 1) (h'.op.app X c) = (diff f g (n + 1)).app X c - h.op.app X (F.d X n c)} := by
  let r := subOp (diff f g (n + 1)) (compOp (dOp lf n) h.op)
  have e := lift_observed lp lg.toFunctorial (dOp lg (n + 1)) B r (zeroAug F) (by
    intro k c
    apply fill_aug M
    · exact h.nextCycle _ c
    · change B.app _ (n + 1)
        (((f.op (n + 1)).app _ c - (g.op (n + 1)).app _ c) - h.op.app _ (F.d _ n c)) = 0
      rw [map_sub, map_sub, he, h.augZero, sub_self, sub_zero])
  have hb (X : TopCat.{u}) (c) :
      G.d X (n + 1) (e.choose.app X c) =
        (diff f g (n + 1)).app X c - h.op.app X (F.d X n c) := e.choose_spec.1 X c
  refine ⟨⟨e.choose, e.choose_spec.2, ?_⟩, hb⟩
  intro X c
  rw [map_sub, diff_comm, hb, lf.sq, map_zero, sub_zero, sub_self]

def homAt {f g : ChainMap F G} {B : Aug G} (lf : Lawful F) (lg : Lawful G) (M : Models G B)
    (lp : ∀ n, HasLift F n)
    (he : ∀ X n c, B.app X n ((f.op n).app X c) = B.app X n ((g.op n).app X c)) :
    (n : ℕ) → HomAt f g B n
  | 0 => (startHom lg M (lp 0) he).val
  | n + 1 => (stepHom lf lg M (lp (n + 1)) (homAt lf lg M lp he n) he).val

end AcyclicModels

theorem cubeLaws : Lawful cubical.{u} where
  id _ _ := qMap_id
  comp f g _ := qMap_comp f g
  sq := bd_sq
  comm f _ := qMap_d f

theorem shiftedLaws : Lawful shifted.{u} where
  id := shiftedMap_id
  comp := shiftedMap_comp
  sq := shiftedD_sq
  comm := shiftedMap_d

def cubeAug : Aug cubical.{u} := ⟨qAug, fun f _ => qAug_map f, fun _ _ => qAug_d⟩
def shiftedAug : Aug shifted.{u} := ⟨shiftAug, shiftAug_map, shiftAug_d⟩

def cubeModels : Models cubical.{u} cubeAug where
  unit k n := gen (constCube (origin k) n)
  aug_unit _ _ := lin_gen _ _
  d_unit k n := qD_const (origin k) n
  fill k n c hc ha := by
    change Q (boxModel k) n at c
    cases n with
    | zero =>
      refine ⟨prism (contraction k) 0 c, ?_⟩
      change qD _ 0 (prism (contraction k) 0 c) = c
      rw [prism_bd0, contraction_zero, contraction_one, qMap_id, qMap_const]
      change qAug _ 0 c = 0 at ha
      rw [ha, zero_smul, sub_zero]
    | succ n =>
      refine ⟨prism (contraction k) (n + 1) c, ?_⟩
      have h := prism_bd (contraction k) c
      change qD _ n c = 0 at hc
      change qAug _ (n + 1) c = 0 at ha
      rw [hc, map_zero, add_zero, contraction_zero, contraction_one, qMap_id, qMap_const,
        ha, zero_smul, sub_zero] at h
      exact h

def shiftedModels : Models shifted.{u} shiftedAug where
  unit k n := shiftUnit _ (origin k) n
  aug_unit k n := shiftAug_unit _ _ n
  d_unit k n := shiftedD_unit _ _ n
  fill k n c hc ha := by
    have e : Cycles shifted (boxModel k) n c ↔ shiftCycle _ n c := by cases n <;> rfl
    exact shift_fill k n c (e.mp hc) ha

def solution : ChainEquivalence cubical.{u} shifted.{u} := by
  let f := makeMap cubeAug cubeLaws shiftedLaws shiftedModels cube_lift
  let g := makeMap shiftedAug shiftedLaws cubeLaws cubeModels shifted_lift
  have hf := makeMap_aug cubeAug cubeLaws shiftedLaws shiftedModels cube_lift
  have hg := makeMap_aug shiftedAug shiftedLaws cubeLaws cubeModels shifted_lift
  have hl (X : TopCat.{u}) (n : ℕ) (c : cubical.C X n) :
      cubeAug.app X n (((compChain f g).op n).app X c) =
        cubeAug.app X n (((idChain cubical).op n).app X c) := by
    change cubeAug.app X n ((g.op n).app X ((f.op n).app X c)) = cubeAug.app X n c
    exact (hg X n _).trans (hf X n c)
  have hr (X : TopCat.{u}) (n : ℕ) (c : shifted.C X n) :
      shiftedAug.app X n (((compChain g f).op n).app X c) =
        shiftedAug.app X n (((idChain shifted).op n).app X c) := by
    change shiftedAug.app X n ((f.op n).app X ((g.op n).app X c)) = shiftedAug.app X n c
    exact (hf X n _).trans (hg X n c)
  let h₁ := homAt cubeLaws cubeLaws cubeModels cube_lift hl
  let h₂ := homAt shiftedLaws shiftedLaws shiftedModels shifted_lift hr
  refine ⟨f, g, fun n => (h₁ n).op, fun n => (h₂ n).op, ?_, ?_, ?_, ?_⟩
  · exact (startHom cubeLaws cubeModels (cube_lift 0) hl).property
  · exact (startHom shiftedLaws shiftedModels (shifted_lift 0) hr).property
  · intro X n c
    have h := (stepHom cubeLaws cubeLaws cubeModels (cube_lift (n + 1)) (h₁ n) hl).property X c
    exact eq_sub_iff_add_eq.mp h
  · intro X n c
    have h := (stepHom shiftedLaws shiftedLaws shiftedModels (shifted_lift (n + 1))
      (h₂ n) hr).property X c
    exact eq_sub_iff_add_eq.mp h

end
end OMA.P_mo_438100

theorem OMA.solution : type_of% @OMA.S_mo_438100.main := by
  exact ⟨OMA.P_mo_438100.solution⟩
