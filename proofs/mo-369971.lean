import OMAStatements.S_mo_369971
import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Algebra.BigOperators.Pi

open OMA.S_mo_369971 AddMonoidAlgebra
open scoped BigOperators

namespace OMA.P_mo_369971

lemma extreme {k : Type} [CommRing k] [IsDomain k]
    {f g : AddMonoidAlgebra k ℤ} {a b : ℤ} (h : f * g = 1)
    (D : ℤ → ℤ) (hi : Function.Injective D)
    (hd : ∀ x y, D (x + y) = D x + D y)
    (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
    (hf : ∀ x ∈ f.coeff.support, D x ≤ D a)
    (hg : ∀ x ∈ g.coeff.support, D x ≤ D b) :
    a + b = 0 ∧ f.coeff a * g.coeff b = 1 := by
  classical
  have hc : (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
    simp_rw [coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single_of_mem a ha, Finset.sum_eq_single_of_mem b hb, if_pos rfl]
    · intro y hy hyb
      apply if_neg
      intro he
      have he' := congrArg D he
      rw [hd, hd] at he'
      exact hyb (hi (by omega))
    · intro x hx hxa
      apply Finset.sum_eq_zero
      intro y hy
      apply if_neg
      intro he
      have he' := congrArg D he
      rw [hd, hd] at he'
      have hx' := hf x hx
      have hy' := hg y hy
      exact hxa (hi (by omega))
  rw [h] at hc
  have hn := mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  have hz : a + b = 0 := by
    by_contra hne
    exact hn (by simpa [AddMonoidAlgebra.one_def, Finsupp.single_apply, Ne.symm hne] using hc.symm)
  exact ⟨hz, by simpa [hz] using hc.symm⟩

lemma single_unit {k M : Type} [CommRing k] [AddCommGroup M]
    (a : M) (c : kˣ) : IsUnit (single a (c : k)) := by
  apply IsUnit.of_mul_eq_one (single (-a) ((c⁻¹ : kˣ) : k))
  simp [AddMonoidAlgebra.one_def]

lemma unit_form {k : Type} [CommRing k] [IsDomain k]
    (f : AddMonoidAlgebra k ℤ) (h : IsUnit f) :
    ∃ (c : kˣ) (m : ℤ), f = single m (c : k) := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp h
  have hf0 : f ≠ 0 := by
    intro e
    simp [e] at hg
  have hg0 : g ≠ 0 := by
    intro e
    simp [e] at hg
  have sf : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun e => hf0 (coeff_injective e))
  have sg : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun e => hg0 (coeff_injective e))
  let a := f.coeff.support.max' sf
  let b := g.coeff.support.max' sg
  let l := f.coeff.support.min' sf
  let r := g.coeff.support.min' sg
  have ha : a ∈ f.coeff.support := Finset.max'_mem _ _
  have hb : b ∈ g.coeff.support := Finset.max'_mem _ _
  have hl : l ∈ f.coeff.support := Finset.min'_mem _ _
  have hr : r ∈ g.coeff.support := Finset.min'_mem _ _
  obtain ⟨hab, hc⟩ := extreme hg id Function.injective_id (fun _ _ => rfl) ha hb
    (fun x hx => Finset.le_max' _ x hx) (fun x hx => Finset.le_max' _ x hx)
  obtain ⟨hlr, _⟩ := extreme hg (fun x => -x) neg_injective neg_add hl hr
    (fun x hx => neg_le_neg (Finset.min'_le _ x hx))
    (fun x hx => neg_le_neg (Finset.min'_le _ x hx))
  have hrb : r ≤ b := Finset.min'_le _ _ hb
  obtain ⟨c, hc'⟩ := (IsUnit.of_mul_eq_one (g.coeff b) hc : IsUnit (f.coeff a))
  refine ⟨c, a, coeff_injective (Finsupp.eq_single_iff.mpr ⟨?_, hc'.symm⟩)⟩
  intro x hx
  have hxa : x ≤ a := Finset.le_max' _ x hx
  have hlx : l ≤ x := Finset.min'_le _ x hx
  exact Finset.mem_singleton.mpr (by omega)

lemma monomial_inj {k : Type} [CommRing k] [IsDomain k] :
    Function.Injective (fun x : ℤ => (single x (1 : k) : AddMonoidAlgebra k ℤ)) := by
  intro x y h
  by_contra hn
  have hc := congrArg (fun f : AddMonoidAlgebra k ℤ => f.coeff x) h
  simpa [Finsupp.single_apply, Ne.symm hn] using hc

lemma aug_single {k M : Type} [CommRing k] [AddMonoid M] (m : M) (c : k) :
    aug k M (single m c) = c := by
  simp [aug, smul_eq_mul]

def dot {n : ℕ} (a x : Fin n → ℤ) : ℤ := ∑ i, x i * a i

lemma dot_single {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    dot a (Pi.single i 1) = a i := by
  classical
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma basis_sum {n : ℕ} (x : Fin n → ℤ) :
    (∑ i, x i • (Pi.single i 1 : Fin n → ℤ)) = x := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

end OMA.P_mo_369971

open OMA.P_mo_369971

theorem OMA.solution : type_of% @OMA.S_mo_369971.main := by
  classical
  intro k _ _ n
  refine ⟨fun f => ⟨unit_form f, ?_⟩, ?_⟩
  · rintro ⟨c, m, rfl⟩
    exact single_unit m c
  let F (a : Fin n → ℤ) : Multiplicative (Fin n → ℤ) →* AddMonoidAlgebra k ℤ :=
    { toFun := fun x => single (dot a x.toAdd) 1
      map_one' := by simp [dot, ← AddMonoidAlgebra.one_def]
      map_mul' := fun x y => by
        change single (dot a (x.toAdd + y.toAdd)) 1 = single (dot a x.toAdd) 1 * single (dot a y.toAdd) 1
        simp [dot, add_mul, Finset.sum_add_distrib] }
  let L := lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)
  let E (a : Fin n → ℤ) :
      {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
        (aug k ℤ).comp φ = aug k (Fin n → ℤ)} :=
    ⟨L (F a), by
      apply (lift k k (Fin n → ℤ)).symm.injective
      ext x
      simp [L, F, aug_single]⟩
  have eval (a x : Fin n → ℤ) : (E a).1 (single x 1) = single (dot a x) 1 := by
    simp [E, L, F]
  refine ⟨Equiv.ofBijective E ⟨?_, ?_⟩, fun a i => (eval a _).trans (by rw [dot_single])⟩
  · intro a b h
    funext i
    have h' := congrArg (fun p => p.1 (single (Pi.single i 1) 1)) h
    rw [eval, eval, dot_single, dot_single] at h'
    exact (monomial_inj (k := k)) h'
  · intro p
    have hex (x : Fin n → ℤ) : ∃ m, p.1 (single x 1) = single m 1 := by
      obtain ⟨c, m, hm⟩ := unit_form _ ((single_unit x (1 : kˣ)).map p.1)
      change p.1 (single x (1 : k)) = single m (c : k) at hm
      have h := DFunLike.congr_fun p.2 (single x 1)
      change aug k ℤ (p.1 (single x 1)) = _ at h
      rw [hm, aug_single, aug_single] at h
      exact ⟨m, by simpa [h] using hm⟩
    choose b hb using hex
    let B : (Fin n → ℤ) →+ ℤ :=
      { toFun := b
        map_zero' := monomial_inj (k := k) (by simpa [← AddMonoidAlgebra.one_def] using (hb 0).symm)
        map_add' := fun x y => monomial_inj (k := k) (by
          change single (b (x + y)) (1 : k) = single (b x + b y) 1
          calc
            _ = p.1 (single (x + y) 1) := (hb _).symm
            _ = p.1 (single x 1 * single y 1) := by simp
            _ = _ := by rw [map_mul, hb, hb]; simp) }
    refine ⟨fun i => b (Pi.single i 1), Subtype.ext (L.symm.injective ?_)⟩
    apply MonoidHom.ext
    intro x
    change (E _).1 (single x.toAdd 1) = p.1 (single x.toAdd 1)
    rw [eval, hb]
    congr 1
    change dot (fun i => B (Pi.single i 1)) x.toAdd = B x.toAdd
    conv_rhs => rw [← basis_sum x.toAdd]
    simp only [dot, map_sum, map_zsmul, Int.zsmul_eq_mul]
