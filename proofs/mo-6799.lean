import OMAStatements.S_mo_6799
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation

open OMA.S_mo_6799

namespace OMA.P_mo_6799

instance group (A : AbGrp) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

def hom {A B : AbGrp} (h : AbHom A B) : A.Carrier →+ B.Carrier :=
  { toFun := h.toFun
    map_zero' := by
      have e : h.toFun A.zero = h.toFun A.zero + h.toFun A.zero :=
        (congrArg h.toFun (A.zero_add A.zero)).symm.trans (h.map_add _ _)
      exact add_left_cancel (a := h.toFun A.zero) ((add_zero _).trans e)
        |>.symm
    map_add' := h.map_add }

lemma exactDiff {A B C : AbGrp} (i : AbHom A B) (p : AbHom B C)
    (he : ∀ x, p.toFun x = C.zero → ∃ k, i.toFun k = x)
    (x y : B.Carrier) (e : p.toFun x = p.toFun y) :
    ∃ k, hom i k = x - y := by
  apply he
  change hom p (x - y) = 0
  rw [map_sub, sub_eq_zero]
  exact e

lemma exactChart (S : TwoChartHomSystem) (f : GlobalQ S) (l : LocalLift S f) :
    (∃ δ, IsObstructionCocycle S l δ ∧ (∀ δ', IsObstructionCocycle S l δ' → δ' = δ)) ∧
    (∀ (l' : LocalLift S f) δ δ', IsObstructionCocycle S l δ →
      IsObstructionCocycle S l' δ' →
      IsCechCoboundary S (S.homK₀₁.add δ (S.homK₀₁.neg δ'))) ∧
    (∀ δ, IsObstructionCocycle S l δ →
      ((∃ g : GlobalI S, IsGlobalLift S f g) ↔ IsCechCoboundary S δ)) := by
  have r₀ (k : S.homK₀.Carrier) : hom S.resI₀ (hom S.ι₀ k) = hom S.ι₀₁ (hom S.resK₀ k) :=
    S.resI₀_ι₀ k
  have r₁ (k : S.homK₁.Carrier) : hom S.resI₁ (hom S.ι₁ k) = hom S.ι₀₁ (hom S.resK₁ k) :=
    S.resI₁_ι₁ k
  have diff (a b : LocalLift S f) (d e : S.homK₀₁.Carrier)
      (hd : IsObstructionCocycle S a d) (he : IsObstructionCocycle S b e) :
      IsCechCoboundary S (d - e) := by
    obtain ⟨k, hk⟩ := exactDiff S.ι₀ S.π₀ S.exact₀ _ _ (a.lift₀.trans b.lift₀.symm)
    obtain ⟨j, hj⟩ := exactDiff S.ι₁ S.π₁ S.exact₁ _ _ (a.lift₁.trans b.lift₁.symm)
    refine ⟨k, j, S.ι₀₁_inj _ _ ?_⟩
    change hom S.ι₀₁ (d - e) = hom S.ι₀₁ (hom S.resK₀ k - hom S.resK₁ j)
    change hom S.ι₀₁ d = hom S.resI₀ a.l₀ - hom S.resI₁ a.l₁ at hd
    change hom S.ι₀₁ e = hom S.resI₀ b.l₀ - hom S.resI₁ b.l₁ at he
    rw [map_sub, map_sub, hd, he, ← r₀, ← r₁, hk, hj, map_sub, map_sub, sub_sub_sub_comm]
  have compat : S.π₀₁.toFun (S.resI₀.toFun l.l₀) =
      S.π₀₁.toFun (S.resI₁.toFun l.l₁) := by
    rw [← S.resQ₀_π₀, ← S.resQ₁_π₁, l.lift₀, l.lift₁, f.compat]
  obtain ⟨d, hd⟩ := exactDiff S.ι₀₁ S.π₀₁ S.exact₀₁ _ _ compat
  exact ⟨⟨d, hd, fun e he => S.ι₀₁_inj _ _ (he.trans hd.symm)⟩, diff l, by
    intro δ hδ
    constructor
    · rintro ⟨g, hg⟩
      have h : IsObstructionCocycle S ⟨g.g₀, g.g₁, hg.1, hg.2⟩ 0 := by
        change hom S.ι₀₁ 0 = hom S.resI₀ g.g₀ - hom S.resI₁ g.g₁
        exact (map_zero _).trans (sub_eq_zero.mpr g.compat).symm
      simpa only [sub_zero] using diff l _ δ 0 hδ h
    · rintro ⟨k, j, e⟩
      change hom S.ι₀₁ δ = hom S.resI₀ l.l₀ - hom S.resI₁ l.l₁ at hδ
      change δ = hom S.resK₀ k - hom S.resK₁ j at e
      refine ⟨⟨l.l₀ - hom S.ι₀ k, l.l₁ - hom S.ι₁ j, ?_⟩, ?_, ?_⟩
      · change hom S.resI₀ (l.l₀ - hom S.ι₀ k) = hom S.resI₁ (l.l₁ - hom S.ι₁ j)
        apply sub_eq_zero.mp
        rw [map_sub, map_sub, sub_sub_sub_comm, r₀, r₁, ← map_sub, ← e, ← hδ, sub_self]
      · change hom S.π₀ (l.l₀ - hom S.ι₀ k) = f.f₀
        rw [map_sub, show hom S.π₀ (hom S.ι₀ k) = 0 from S.π₀_ι₀ k, sub_zero]
        exact l.lift₀
      · change hom S.π₁ (l.l₁ - hom S.ι₁ j) = f.f₁
        rw [map_sub, show hom S.π₁ (hom S.ι₁ j) = 0 from S.π₁_ι₁ j, sub_zero]
        exact l.lift₁⟩

def mono (K : FieldData) (i : Nat) : PolyFun K :=
  ⟨fun n => if n = i then K.one else K.zero, ⟨i + 1, fun n hn => if_neg (by omega)⟩⟩

lemma projective (K : FieldData) :
    (∃ l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K),
      ∃ δ, IsObstructionCocycle (p1TrivialBundleSystem K) l δ ∧
        ¬ IsCechCoboundary (p1TrivialBundleSystem K) δ) ∧
    (¬ ∃ g, IsGlobalLift (p1TrivialBundleSystem K) (p1EvalMorph K) g) := by
  let S := p1TrivialBundleSystem K
  let l : LocalLift S (p1EvalMorph K) := ⟨⟨mono K 1, rfl⟩, polyZero K, rfl, rfl⟩
  obtain ⟨⟨d, hd, _⟩, _, iffLift⟩ := exactChart S (p1EvalMorph K) l
  have ncb : ¬ IsCechCoboundary S d := by
    rintro ⟨a, b, e⟩
    have h₁ := congrArg (fun p : LaurFun K => p.1 1) hd
    have h₂ := congrArg (fun p : LaurFun K => p.1 1) e
    change d.1 1 = K.add K.one (K.neg K.zero) at h₁
    change d.1 1 = K.add (a.1.1 1) (K.neg K.zero) at h₂
    have h := K.add_left_neg K.zero
    rw [K.add_comm, K.zero_add] at h
    rw [a.2.2, h, K.zero_add] at h₂
    rw [h, K.add_comm, K.zero_add] at h₁
    exact K.zero_ne_one (h₂.symm.trans h₁)
  exact ⟨⟨l, d, hd, ncb⟩, fun h => ncb ((iffLift d hd).mp h)⟩

lemma notSpan (K : FieldData) (u v : BivPoly K)
    (h : ∀ (w₁ w₂ w₃ : K.Carrier), ∃ (a b : K.Carrier),
      K.add (K.mul a (u.1 2 0)) (K.mul b (v.1 2 0)) = w₁ ∧
      K.add (K.mul a (u.1 1 1)) (K.mul b (v.1 1 1)) = w₂ ∧
      K.add (K.mul a (u.1 0 2)) (K.mul b (v.1 0 2)) = w₃) : False := by
  letI : Field K.Carrier := by
    classical
    letI : Add K.Carrier := ⟨K.add⟩
    letI : Mul K.Carrier := ⟨K.mul⟩
    letI : Neg K.Carrier := ⟨K.neg⟩
    letI : Zero K.Carrier := ⟨K.zero⟩
    letI : One K.Carrier := ⟨K.one⟩
    letI : Inv K.Carrier := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
    refine Field.ofMinimalAxioms _ K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
      K.mul_comm K.one_mul (fun a ha => ?_) (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩
    change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    rw [if_neg (show a ≠ K.zero from ha)]
    exact K.mul_inv_cancel a ha
  let arr (p : BivPoly K) : Fin 3 → K.Carrier := ![p.1 2 0, p.1 1 1, p.1 0 2]
  let V : Fin 2 → (Fin 3 → K.Carrier) := ![arr u, arr v]
  have hv : Submodule.span K.Carrier (Set.range V) = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨a, b, h₀, h₁, h₂⟩ := h (w 0) (w 1) (w 2)
    have e : a • V 0 + b • V 1 = w := by
      funext i
      fin_cases i
      · change (a • V 0 + b • V 1) 0 = w 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact h₀
      · change (a • V 0 + b • V 1) 1 = w 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact h₁
      · change (a • V 0 + b • V 1) 2 = w 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact h₂
    rw [← e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have bound := finrank_le_of_span_eq_top hv
  simp only [Module.finrank_fin_fun, Fintype.card_fin] at bound
  omega

def small (K : FieldData) (a b c : K.Carrier) : BivPoly K :=
  ⟨fun i j => if (i, j) = (0, 0) then a else if (i, j) = (1, 0) then b else
    if (i, j) = (0, 1) then c else K.zero, by
      refine ⟨2, fun i j hij => ?_⟩
      have ne (x y : Nat) (hxy : x + y < 2) : (i, j) ≠ (x, y) := by
        intro e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        omega
      simp only [if_neg (ne 0 0 (by decide)), if_neg (ne 1 0 (by decide)), if_neg (ne 0 1 (by decide))]⟩

end OMA.P_mo_6799

open OMA.P_mo_6799

theorem OMA.solution : type_of% @OMA.S_mo_6799.main := by
  refine ⟨exactChart, projective, ?_, ?_⟩
  · intro K
    refine ⟨⟨⟨mono K 1, rfl⟩, rfl⟩, ⟨⟨mono K 0, mono K 0, ?_⟩, rfl, rfl⟩⟩
    apply Subtype.ext
    funext n
    change (if 0 ≤ n then (mono K 0).1 n.toNat else K.zero) =
      (if n ≤ 0 then (mono K 0).1 (-n).toNat else K.zero)
    by_cases h : n = 0
    · subst n
      rfl
    · rcases lt_or_gt_of_ne h with hn | hn
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (if_neg (by omega)).symm
      · rw [if_pos (by omega), if_neg (by omega)]
        exact if_neg (by omega)
  · intro K
    have hz (a : K.Carrier) : K.add a K.zero = a := (K.add_comm _ _).trans (K.zero_add _)
    refine ⟨fun u v _ _ => notSpan K u v, ?_, ?_⟩
    · intro p₁ p₂ p₃
      exact ⟨by simp [InFatIdeal, fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2, K.zero_add], rfl⟩
    · intro q
      refine ⟨small K q.c20 q.c30 q.c21, small K q.c11 K.zero q.c12,
        small K q.c02 K.zero q.c03, ?_⟩
      cases q
      simp [fatConormalMap, fatProj, fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2,
        small, K.zero_add, hz]
