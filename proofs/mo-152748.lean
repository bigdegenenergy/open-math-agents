import OMAStatements.S_mo_152748
import Mathlib.Analysis.CStarAlgebra.Basic

open OMA.S_mo_152748

namespace OMA.P_mo_152748

variable {B : Type} [NonUnitalCStarAlgebra B] {n : ℕ}

lemma single_mul (j : Fin n) (x : Fin n → B) (b : B) :
    x * singleAt j b = singleAt j (x j * b) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [singleAt]
  · simp [singleAt, h]

lemma mul_single (j : Fin n) (x : Fin n → B) (b : B) :
    singleAt j b * x = singleAt j (b * x j) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [singleAt]
  · simp [singleAt, h]

lemma rowMap {F : (Fin n → B) → Fin n → B} (h : StarMap F) (i j : Fin n) :
    StarMap (fun x => F (singleAt j x) i) := by
  have hc : Continuous (singleAt j : B → Fin n → B) := by
    apply continuous_pi
    intro k
    by_cases hk : k = j
    · simp only [singleAt, if_pos hk]
      change Continuous (id : B → B)
      exact continuous_id
    · simpa only [singleAt, if_neg hk] using (continuous_const : Continuous fun _ : B => (0 : B))
  have hz : singleAt j (0 : B) = 0 := by ext k; simp [singleAt]
  refine ⟨(continuous_apply i).comp (h.cont.comp hc), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hz, h.zero]
  · intro a b
    have he : singleAt j (a - b) = singleAt j a - singleAt j b := by
      ext k
      by_cases hk : k = j <;> simp [singleAt, hk]
    rw [he, h.sub]
    rfl
  · intro a b
    have he := congrFun (h.mul (singleAt j a) (singleAt j b)) i
    rw [single_mul] at he
    simpa only [show singleAt j a j = a by simp [singleAt], Pi.mul_apply] using he
  · intro a
    have he : singleAt j (star a) = star (singleAt j a) := by
      ext k
      by_cases hk : k = j <;> simp [singleAt, hk]
    rw [he, h.adj]
    rfl
  · intro c a
    have he : singleAt j (c • a) = c • singleAt j a := by
      ext k
      by_cases hk : k = j <;> simp [singleAt, hk]
    rw [he, h.scale]
    rfl

lemma nonzero_inj (hs : SimpleTarget B) {g : B → B} (hg : StarMap g)
    (hn : g ≠ fun _ => 0) : Function.Injective g := by
  have trivial : ∀ x, g x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hall := hs {x | g x = 0} (isClosed_singleton.preimage hg.cont) hg.zero
      (fun a ha b hb => by change g a = 0 at ha; change g b = 0 at hb
                           change g (a - b) = 0; rw [hg.sub, ha, hb, sub_zero])
      (fun c a ha => by change g a = 0 at ha
                        change g (c • a) = 0; rw [hg.scale, ha, smul_zero])
      (fun a ha => by change g a = 0 at ha
                      change g (star a) = 0; rw [hg.adj, ha, star_zero])
      (fun b a ha => by change g a = 0 at ha
                        change g (b * a) = 0; rw [hg.mul, ha, mul_zero])
      (fun b a ha => by change g a = 0 at ha
                        change g (a * b) = 0; rw [hg.mul, ha, zero_mul])
      ⟨x, hx, hne⟩
    exact hn (funext hall)
  intro x y h
  apply sub_eq_zero.mp
  exact trivial _ (by rw [hg.sub, h, sub_self])

lemma row_exclusive (hs : SimpleTarget B) {F : (Fin n → B) → Fin n → B}
    (hF : StarMap F) (sur : Function.Surjective F) (i j k : Fin n) (hjk : j ≠ k)
    (hj : (fun x => F (singleAt j x) i) ≠ fun _ => 0) :
    (fun x => F (singleAt k x) i) = fun _ => 0 := by
  let g := fun x : B => F (singleAt j x) i
  have hg : StarMap g := rowMap hF i j
  have left (b x : B) : ∃ y, b * g x = g y := by
    obtain ⟨z, hz⟩ := sur (singleAt i b)
    refine ⟨z j * x, ?_⟩
    have he := congrFun (hF.mul z (singleAt j x)) i
    simpa [single_mul, hz, singleAt, g] using he.symm
  have right (b x : B) : ∃ y, g x * b = g y := by
    obtain ⟨z, hz⟩ := sur (singleAt i b)
    refine ⟨x * z j, ?_⟩
    have he := congrFun (hF.mul (singleAt j x) z) i
    simpa [mul_single, hz, singleAt, g] using he.symm
  let I : Set B := {b | ∀ x, b * g x = 0 ∧ g x * b = 0}
  have hc : IsClosed I := by
    have he : I = ⋂ x : B, {b | b * g x = 0 ∧ g x * b = 0} := by
      ext b
      simp [I]
    rw [he]
    exact isClosed_iInter fun x =>
      (isClosed_eq (continuous_id.mul continuous_const) continuous_const).inter
        (isClosed_eq (continuous_const.mul continuous_id) continuous_const)
  have hz : (0 : B) ∈ I := fun x => by simp
  have hsub (a : B) (ha : a ∈ I) (b : B) (hb : b ∈ I) : a - b ∈ I :=
    fun x => by simp [sub_mul, mul_sub, (ha x).1, (ha x).2, (hb x).1, (hb x).2]
  have hscale (c : ℂ) (a : B) (ha : a ∈ I) : c • a ∈ I :=
    fun x => by simp [smul_mul_assoc, mul_smul_comm, (ha x).1, (ha x).2]
  have hadj (a : B) (ha : a ∈ I) : star a ∈ I := by
    intro x
    obtain ⟨h₁, h₂⟩ := ha (star x)
    rw [hg.adj] at h₁ h₂
    exact ⟨by simpa [star_mul] using congrArg star h₂,
      by simpa [star_mul] using congrArg star h₁⟩
  have hl (b a : B) (ha : a ∈ I) : b * a ∈ I := by
    intro x
    obtain ⟨y, hy⟩ := right b x
    exact ⟨by rw [mul_assoc, (ha x).1, mul_zero],
      by rw [← mul_assoc, hy, (ha y).2]⟩
  have hr (b a : B) (ha : a ∈ I) : a * b ∈ I := by
    intro x
    obtain ⟨y, hy⟩ := left b x
    exact ⟨by rw [mul_assoc, hy, (ha y).1],
      by rw [← mul_assoc, (ha x).2, zero_mul]⟩
  funext x
  let b := F (singleAt k x) i
  have hb : b ∈ I := by
    intro y
    have h₁ := congrFun (hF.mul (singleAt k x) (singleAt j y)) i
    have h₂ := congrFun (hF.mul (singleAt j y) (singleAt k x)) i
    have hzero : ∀ l : Fin n, singleAt l (0 : B) = 0 := by
      intro l
      ext m
      simp [singleAt]
    rw [single_mul] at h₁ h₂
    rw [show singleAt k x j = 0 by simp [singleAt, hjk], zero_mul, hzero, hF.zero] at h₁
    rw [show singleAt j y k = 0 by simp [singleAt, Ne.symm hjk], zero_mul, hzero, hF.zero] at h₂
    exact ⟨h₁.symm, h₂.symm⟩
  change b = 0
  by_contra hne
  have hall := hs I hc hz hsub hscale hadj hl hr ⟨b, hb, hne⟩
  apply hj
  funext y
  exact (CStarRing.star_mul_self_eq_zero_iff (g y)).mp ((hall (star (g y)) y).1)

def shear (i j : Fin n) (h : j ≠ i) : V n ≃+ V n where
  toFun x k := x k + if k = i then x j else 0
  invFun x k := x k - if k = i then x j else 0
  left_inv x := by
    funext k
    by_cases hk : k = i <;> simp [hk, h]
  right_inv x := by
    funext k
    by_cases hk : k = i <;> simp [hk, h]
  map_add' x y := by
    funext k
    by_cases hk : k = i <;> simp [hk, add_add_add_comm]

end OMA.P_mo_152748

open OMA.P_mo_152748

theorem OMA.solution : type_of% @OMA.S_mo_152748.main := by
  intro A B _ _ n hn hs K realizes ψ hψ _ hK ⟨β, hβ, hcomm, hcomp⟩
  have hid : IsAut (id : A → A) := by
    have h : StarMap (id : A → A) := ⟨continuous_id, rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    exact ⟨h, id, h, rfl, rfl⟩
  have dst_eq (f : A → A) (hf : IsAut f) (x : V n) : K.dst (β f) x = K.src f x := by
    have hl := K.post (β f) ψ (hβ f hf) hψ x
    have hr := K.pre ψ f hψ hf.1 x
    rw [hcomm f hf, hK] at hl
    rw [hK] at hr
    exact hl.symm.trans hr
  have row_ne (f : A → A) (hf : IsAut f) (i j : Fin n)
      (h : K.src f (singleAt j 1) i ≠ 0) :
      (fun x => β f (singleAt j x) i) ≠ fun _ => 0 := by
    intro he
    apply h
    rw [← dst_eq f hf, K.entry _ (hβ f hf), he, K.factor_zero]
  have hinj : Function.Injective (β id) := by
    intro x y he
    have hz : β id (x - y) = 0 := by rw [(hβ id hid).sub, he, sub_self]
    funext j
    have hj := nonzero_inj hs (rowMap (hβ id hid) j j)
      (row_ne id hid j j (by simp [K.src_id, singleAt]))
    have hm := congrFun ((hβ id hid).mul (x - y) (singleAt j (star ((x - y) j)))) j
    rw [hz, zero_mul, single_mul] at hm
    rw [← (hβ id hid).zero] at hm
    have hzero : singleAt j (0 : B) = 0 := by ext k; simp [singleAt]
    rw [← hzero] at hm
    have he' := hj hm
    exact sub_eq_zero.mp ((CStarRing.mul_star_self_eq_zero_iff _).mp he')
  have hbid : β id = id := by
    funext x
    exact hinj (congrFun (hcomp id id hid hid) x).symm
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro he
    exact Nat.one_ne_zero (congrArg Fin.val he)
  obtain ⟨f, hf, hsrc⟩ := realizes (shear i j hji)
  obtain ⟨g, hg, hgf, hfg⟩ := hf.2
  have hautg : IsAut g := ⟨hg, f, hf.1, hfg, hgf⟩
  have hsur : Function.Surjective (β f) := by
    intro x
    refine ⟨β g x, ?_⟩
    have h := hcomp f g hf hautg
    rw [hfg, hbid] at h
    exact (congrFun h x).symm
  have hii := row_ne f hf i i (by rw [hsrc]; simp [shear, singleAt, hji])
  have hij := row_ne f hf i j (by rw [hsrc]; simp [shear, singleAt, Ne.symm hji])
  exact hij (row_exclusive hs (hβ f hf) hsur i i j (Ne.symm hji) hii)
