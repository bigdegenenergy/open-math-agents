import OMAStatements.S_mo_486363
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fin.Tuple.Basic

open OMA.S_mo_486363

namespace OMA.P_mo_486363

variable {R B A : Type*} [CommRing R] [CommRing B] [CommRing A]

theorem gen_map (e : R →+* B) {I : Ideal R} {s : ℕ} (h : IsSetTheoreticGen I s) :
    IsSetTheoreticGen (I.map e) s := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e ∘ f, ?_⟩
  rw [Set.range_comp, ← Ideal.map_span]
  have step (J K : Ideal R) (h : J.radical ≤ K.radical) :
      (J.map e).radical ≤ (K.map e).radical :=
    Ideal.radical_le_radical_iff.mpr
      ((Ideal.map_mono (Ideal.le_radical.trans h)).trans (Ideal.map_radical_le e))
  exact le_antisymm (step _ _ hf.le) (step _ _ hf.ge)

theorem gen_sup {I J : Ideal R} {s t : ℕ}
    (hI : IsSetTheoreticGen I s) (hJ : IsSetTheoreticGen J t) :
    IsSetTheoreticGen (I ⊔ J) (s + t) := by
  obtain ⟨f, hf⟩ := hI
  obtain ⟨g, hg⟩ := hJ
  refine ⟨Fin.append f g, ?_⟩
  have hr : Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases <;> simp
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd t i, by simp⟩
      · exact ⟨Fin.natAdd s i, by simp⟩
  rw [hr, Ideal.span_union, Ideal.radical_sup, hf, hg, ← Ideal.radical_sup]

theorem ker_pull (e : R →+* B) (p : B →+* A) (he : Function.Surjective e) :
    (RingHom.ker (p.comp e)).map e = RingHom.ker p := by
  rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective e he]

theorem ker_lift (e : R →+* B) (p : B →+* A) (he : Function.Surjective e)
    (J : Ideal R) (hJ : J.map e = RingHom.ker p) :
    RingHom.ker (p.comp e) = J ⊔ RingHom.ker e := by
  rw [← RingHom.comap_ker, ← hJ, Ideal.comap_map_of_surjective e he, RingHom.ker_eq_comap_bot]

theorem ker_by_quotient (e : R →+* B) (c : B →+* R) (J : Ideal R)
    (hle : J ≤ RingHom.ker e)
    (h : Ideal.Quotient.mk J = (Ideal.Quotient.mk J).comp (c.comp e)) :
    RingHom.ker e = J := by
  refine le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_) hle
  rw [RingHom.mem_ker] at hx
  simpa [RingHom.comp_apply, hx] using RingHom.congr_fun h x

theorem mv_graph (p : R →+* A) (n : ℕ) (a : Fin n → R) :
    (∀ s, IsSetTheoreticGen (RingHom.ker p) s →
      IsSetTheoreticGen (RingHom.ker (mvPolyExtHom p a)) (s + n)) ∧
    (∀ t, IsSetTheoreticGen (RingHom.ker (mvPolyExtHom p a)) t →
      IsSetTheoreticGen (RingHom.ker p) t) := by
  let e := MvPolynomial.eval₂Hom (RingHom.id R) a
  let c : R →+* MvPolynomial (Fin n) R := MvPolynomial.C
  let d : Fin n → MvPolynomial (Fin n) R := fun i => MvPolynomial.X i - c (a i)
  let J := Ideal.span (Set.range d)
  have he (x : R) : e (c x) = x := by simp [c, e]
  have hs : Function.Surjective e := fun x => ⟨c x, he x⟩
  have hk : RingHom.ker e = J := by
    apply ker_by_quotient e c J
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change e (MvPolynomial.X i - c (a i)) = 0
      rw [map_sub, he]
      simp [e]
    · apply MvPolynomial.ringHom_ext
      · intro x
        simp [RingHom.comp_apply, ← show c x = MvPolynomial.C x from rfl, he]
      · intro i
        have hi : d i ∈ J := Ideal.subset_span (Set.mem_range_self i)
        simpa [d, e, RingHom.comp_apply, map_sub, sub_eq_zero] using
          (Ideal.Quotient.eq_zero_iff_mem.mpr hi)
  have hc : p.comp e = mvPolyExtHom p a := by
    rw [mvPolyExtHom, MvPolynomial.comp_eval₂Hom, RingHom.comp_id]
  have hm : ((RingHom.ker p).map c).map e = RingHom.ker p := by
    rw [Ideal.map_map, show e.comp c = RingHom.id R from RingHom.ext he]
    simp
  rw [← hc]
  exact ⟨fun s h => ker_lift e p hs _ hm ▸ hk ▸ gen_sup (gen_map c h) ⟨d, rfl⟩,
    fun t h => ker_pull e p hs ▸ gen_map e h⟩

theorem sharp (k : Type) [CommRing k] (n : ℕ) (a : Fin (n + 1) → Polynomial k)
    (ha : a 0 = Polynomial.X) :
    IsSetTheoreticGen (RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C a)) n := by
  let e := MvPolynomial.eval₂Hom Polynomial.C a
  let c : Polynomial k →+* MvPolynomial (Fin (n + 1)) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let d : Fin n → MvPolynomial (Fin (n + 1)) k :=
    fun i => MvPolynomial.X i.succ - c (a i.succ)
  let J := Ideal.span (Set.range d)
  have hc : e.comp c = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [e, c, RingHom.comp_apply]
    · simp [e, c, RingHom.comp_apply, ha]
  have he (x : Polynomial k) : e (c x) = x := RingHom.congr_fun hc x
  refine ⟨d, congrArg Ideal.radical (Eq.symm ?_)⟩
  apply ker_by_quotient e c J
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp [d, RingHom.mem_ker, he, show e (MvPolynomial.X i.succ) = a i.succ by simp [e]]
  · apply MvPolynomial.ringHom_ext
    · intro x
      simp [e, c, RingHom.comp_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e, c, RingHom.comp_apply, ha]
      · have hj : d j ∈ J := Ideal.subset_span (Set.mem_range_self j)
        simpa [d, e, RingHom.comp_apply, map_sub, sub_eq_zero] using
          (Ideal.Quotient.eq_zero_iff_mem.mpr hj)

end OMA.P_mo_486363

open OMA.P_mo_486363

theorem OMA.solution : type_of% @OMA.S_mo_486363.main := by
  classical
  refine ⟨?_, fun R A _ _ n p a => mv_graph p n a, ?_, fun R _ S I s h => gen_map _ h, ?_⟩
  · intro R A _ _ p a
    let e := Polynomial.evalRingHom a
    have he (x : R) : e (Polynomial.C x) = x := by simp [e, Polynomial.evalRingHom]
    have hs : Function.Surjective e := fun x => ⟨Polynomial.C x, he x⟩
    have hc : p.comp e = polyExtHom p a := by
      apply Polynomial.ringHom_ext <;> simp [RingHom.comp_apply, e, polyExtHom, Polynomial.evalRingHom]
    have hm : ((RingHom.ker p).map Polynomial.C).map e = RingHom.ker p := by
      rw [Ideal.map_map, show e.comp Polynomial.C = RingHom.id R from RingHom.ext he]
      simp
    have hk := ker_lift e p hs _ hm
    rw [show RingHom.ker e = Ideal.span {Polynomial.X - Polynomial.C a} from
      Polynomial.ker_evalRingHom a, hc] at hk
    refine ⟨hk, fun s h => hk ▸ gen_sup (gen_map Polynomial.C h) ⟨fun _ => Polynomial.X - Polynomial.C a, ?_⟩, ?_⟩
    · rw [Set.range_const]
    · intro t h
      rw [← hc] at h
      exact ker_pull e p hs ▸ gen_map e h
  · intro k A _ _ _ N m p q hp hq
    constructor
    · intro s h
      choose a ha using fun j : Fin m => hp (q (MvPolynomial.X j))
      choose b hb using fun i : Fin N => hq (p (MvPolynomial.X i))
      let c : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin m) k := MvPolynomial.aeval b
      let e := MvPolynomial.eval₂Hom c.toRingHom (MvPolynomial.X (R := k))
      let u : MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) (MvPolynomial (Fin N) k) :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) MvPolynomial.X
      have hc : q.comp c = p := by
        ext i
        simpa [c] using hb i
      have hu : e.comp u = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro x
          simp [e, u, c, RingHom.comp_apply, MvPolynomial.algebraMap_eq]
        · intro i
          simp [e, u, RingHom.comp_apply]
      have he : Function.Surjective e := fun x => ⟨u x, RingHom.congr_fun hu x⟩
      have hh : q.toRingHom.comp e = mvPolyExtHom p.toRingHom a := by
        apply MvPolynomial.ringHom_ext
        · intro x
          simpa [e, RingHom.comp_apply, mvPolyExtHom] using DFunLike.congr_fun hc x
        · intro j
          simpa [e, RingHom.comp_apply, mvPolyExtHom] using (ha j).symm
      have hg := (mv_graph p.toRingHom m a).1 s h
      rw [← hh] at hg
      exact ker_pull e q.toRingHom he ▸ gen_map e hg
    · intro psi r hpsi hcomp hr s hs
      obtain ⟨f, hf⟩ := hs
      choose g hg using fun i => hpsi (f i)
      let J := Ideal.span (Set.range g)
      have hj : J.map psi.toRingHom = Ideal.span (Set.range f) := by
        change (Ideal.span (Set.range g)).map psi.toRingHom = _
        rw [Ideal.map_span, ← Set.range_comp]
        exact congrArg (Ideal.span ∘ Set.range) (funext hg)
      have hj' := (Ideal.comap_map_of_surjective psi.toRingHom hpsi J).symm
      rw [hj, ← RingHom.ker_eq_comap_bot] at hj'
      have hr' := gen_sup (I := J) ⟨g, rfl⟩ hr
      obtain ⟨v, hv⟩ := hr'
      refine ⟨v, ?_⟩
      rw [hv, hj', ← Ideal.comap_radical, hf, Ideal.comap_radical, RingHom.comap_ker]
      exact congrArg (fun f : MvPolynomial (Fin m) k →ₐ[k] A => (RingHom.ker f.toRingHom).radical) hcomp
  · intro k _
    exact ⟨sharp k 1 _ rfl, sharp k 2 _ rfl⟩
