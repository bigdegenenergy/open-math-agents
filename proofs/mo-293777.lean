import OMAStatements.S_mo_293777
import Mathlib

open OMA.S_mo_293777

namespace OMA.P_mo_293777

lemma finiteType_iff (A : Type) : IsFiniteType A ↔ Finite A := by
  constructor
  · rintro ⟨n, f, hf⟩
    exact Finite.of_surjective f hf
  · intro h
    letI := Fintype.ofFinite A
    exact ⟨_, (Fintype.equivFin A).symm, (Fintype.equivFin A).symm.surjective⟩

lemma fg_iff (A : Type) [AddCommGroup A] :
    IsFinitelyGenerated A ↔ Module.Finite ℤ A := by
  classical
  constructor
  · rintro ⟨n, f, hf⟩
    exact Module.Finite.of_surjective f.toIntLinearMap hf
  · intro h
    obtain ⟨s, hs⟩ := h.fg_top
    let e := s.equivFin.symm
    let v : Fin s.card → A := fun j => (e j : A)
    have hr : Set.range v = (s : Set A) := by
      ext a
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).property
      · intro ha
        obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
        exact ⟨j, congrArg Subtype.val hj⟩
    refine ⟨_, (Fintype.linearCombination ℤ v).toAddMonoidHom, ?_⟩
    apply LinearMap.range_eq_top.mp
    rwa [Fintype.range_linearCombination, hr]

lemma exact_finite {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Finite ℤ A] [Module.Finite ℤ C] (i : A →+ B) (p : B →+ C)
    (h : ∀ b, p b = 0 ↔ ∃ a, i a = b) : Module.Finite ℤ B := by
  haveI := isNoetherian_of_range_eq_ker i.toIntLinearMap p.toIntLinearMap (by
    ext b
    exact (h b).symm)
  infer_instance

lemma eff_finite {P : Type} (deg : P → ℕ) (hp : ∀ v, 0 < deg v)
    (hb : ∀ d, ∃ S : Finset P, ∀ v, deg v ≤ d → v ∈ S) (d : ℕ) :
    Finite (EffDiv deg d) := by
  classical
  obtain ⟨S, hS⟩ := hb d
  have bound (D : EffDiv deg d) (v : P) : D.1 v * (deg v : ℤ) ≤ (d : ℤ) := by
    suffices hh : D.1 v * (deg v : ℤ) ≤ divDegree deg D.1 from hh.trans_eq D.2.2
    change _ ≤ D.1.sum (fun w m => m * (deg w : ℤ))
    by_cases hv : v ∈ D.1.support
    · exact Finset.single_le_sum (f := fun w => D.1 w * (deg w : ℤ))
        (fun w _ => mul_nonneg (D.2.1 w) (by positivity)) hv
    · rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
      exact Finset.sum_nonneg (fun w _ => mul_nonneg (D.2.1 w) (by positivity))
  have hd (v : P) : (1 : ℤ) ≤ (deg v : ℤ) := by exact_mod_cast hp v
  let f (D : EffDiv deg d) (v : S) : Set.Icc (0 : ℤ) (d : ℤ) :=
    ⟨D.1 v, D.2.1 v, by nlinarith [bound D v, D.2.1 v, hd v]⟩
  apply Finite.of_injective f
  intro A B h
  apply Subtype.ext
  ext v
  by_cases hv : v ∈ S
  · exact congrArg (fun q => (q ⟨v, hv⟩).val) h
  · have hv' : (d : ℤ) < (deg v : ℤ) := by
      exact_mod_cast Nat.lt_of_not_ge (fun hh => hv (hS v hh))
    have zero (D : EffDiv deg d) : D.1 v = 0 := by
      by_contra hn
      have : 1 ≤ D.1 v := by have := D.2.1 v; omega
      nlinarith [bound D v, hd v]
    rw [zero A, zero B]

def classOf {P : Type} {deg : P → ℕ} (Prin : PrincipalSubgroup deg) :
    (P →₀ ℤ) →+ PicardGroup Prin where
  toFun := Quotient.mk (linEquivSetoid Prin)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma single_degree {P : Type} (deg : P → ℕ) (v : P) (n : ℤ) :
    divDegree deg (Finsupp.single v n) = n * (deg v : ℤ) := by
  change (Finsupp.single v n).sum (fun w m => m * (deg w : ℤ)) = _
  exact Finsupp.sum_single_index (zero_mul _)

lemma pic_zero_finite {P : Type} {deg : P → ℕ} {Prin : PrincipalSubgroup deg}
    (hp : ∀ v, 0 < deg v) (v : P) (g : ℕ) (rr : HasRiemannRochBound Prin g)
    [Finite (EffDiv deg (g * deg v))] : Finite (PicardZero Prin) := by
  classical
  let T : P →₀ ℤ := Finsupp.single v (g : ℤ)
  have hT : divDegree deg T = (↑(g * deg v) : ℤ) := by
    simp [T, single_degree]
  have liftable (x : PicardZero Prin) :
      ∃ E : EffDiv deg (g * deg v), classOf Prin E.1 = x.1 + classOf Prin T := by
    obtain ⟨D, hD⟩ := Quotient.exists_rep x.1
    change classOf Prin D = x.1 at hD
    have hz : divDegree deg D = 0 := by
      change picDegree Prin (classOf Prin D) = 0
      rw [hD]
      exact x.2
    have hd : divDegree deg (D + T) = (↑(g * deg v) : ℤ) := by
      rw [map_add, hz, zero_add, hT]
    obtain ⟨E, he, hrel⟩ := rr (D + T) (by
      rw [hd]
      exact_mod_cast Nat.le_mul_of_pos_right g (hp v))
    have hm := Prin.deg_eq_zero hrel
    rw [map_sub, sub_eq_zero, hd] at hm
    refine ⟨⟨E, he, hm.symm⟩, ?_⟩
    rw [← hD, ← map_add]
    exact (Quotient.sound hrel).symm
  choose f hf using liftable
  exact Finite.of_injective f fun x y h =>
    Subtype.ext (add_right_cancel ((hf x).symm.trans ((congrArg (fun E : EffDiv deg (g * deg v) => classOf Prin E.1) h).trans (hf y))))

end OMA.P_mo_293777

open OMA.P_mo_293777

theorem OMA.solution : type_of% @OMA.S_mo_293777.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ i p he hc
    letI := (fg_iff C).mp hc
    simp only [fg_iff]
    exact ⟨fun h => Module.Finite.of_injective i.toIntLinearMap he.1,
      fun h => exact_finite i p he.2.2⟩
  · intro A B C K N _ _ _ _ i p j k he hj hk hi hn
    letI := (finiteType_iff K).mp hk
    letI := Finite.of_injective j hj
    letI := (fg_iff N).mp hn
    letI := Module.Finite.of_injective k.toIntLinearMap hi
    exact ⟨(finiteType_iff A).mpr inferInstance, (fg_iff B).mpr (exact_finite i p he.2.2)⟩
  · intro P deg Prin hp hb
    refine ⟨fun d => (finiteType_iff _).mpr (eff_finite deg hp hb d), ?_⟩
    intro v g rr
    letI := eff_finite deg hp hb (g * deg v)
    letI := pic_zero_finite hp v g rr
    let p := (picDegree Prin).toIntLinearMap
    let I : Ideal ℤ := LinearMap.range p
    let a := Submodule.IsPrincipal.generator I
    obtain ⟨e, he⟩ := (Submodule.IsPrincipal.generator_mem I : a ∈ LinearMap.range p)
    have hpos : p (classOf Prin (Finsupp.single v 1)) ≠ 0 := by
      change divDegree deg (Finsupp.single v 1) ≠ 0
      rw [single_degree, one_mul]
      exact_mod_cast (hp v).ne'
    have ha : a ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
        (LinearMap.mem_range_self p (classOf Prin (Finsupp.single v 1)))
      exact hpos (by simpa [← show a = Submodule.IsPrincipal.generator I from rfl, hz] using hk)
    let i : PicardZero Prin →+ PicardGroup Prin :=
      { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let q := p.rangeRestrict.toAddMonoidHom
    refine ⟨(finiteType_iff _).mpr inferInstance, (fg_iff _).mpr (exact_finite i q ?_), e, ?_⟩
    · intro b
      change p.rangeRestrict b = 0 ↔ _
      constructor
      · intro h
        exact ⟨⟨b, congrArg Subtype.val h⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact Subtype.ext t.2
    · intro x
      obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
        (LinearMap.mem_range_self p x)
      change p x = k • a at hk
      let t : PicardZero Prin := ⟨x - k • e, by
        change p (x - k • e) = 0
        rw [map_sub, map_zsmul, he, hk, sub_self]⟩
      have ht : x = k • e + t.1 := by change x = k • e + (x - k • e); abel
      refine ⟨k, t, ht, ?_⟩
      intro k' t' ht'
      have hq : p x = k' • a := by
        have hz : p t'.1 = 0 := t'.2
        rw [ht', map_add, map_zsmul, he, hz, add_zero]
      have hkk : k' = k := by
        exact mul_right_cancel₀ ha (show k' * a = k * a from hq.symm.trans hk)
      subst k'
      exact ⟨rfl, Subtype.ext (add_left_cancel (ht'.symm.trans ht))⟩
