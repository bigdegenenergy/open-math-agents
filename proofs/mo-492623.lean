import OMAStatements.S_mo_492623

open OMA.S_mo_492623
open Set Topology
open scoped unitInterval

namespace OMA.P_mo_492623

universe u

lemma glue_conj {B Y M : Type u} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace M] {i : B → Y} {p a : B ≃ₜ B} {q : Y → M} {e : Y ≃ₜ Y}
    (h : Glues i p q) (he : ∀ b, e (i b) = i (a b)) :
    Glues i (a * p * a⁻¹) (q ∘ e.symm) := by
  have hs (b : B) : e.symm (i b) = i (a.symm b) := by
    apply e.injective
    simp [he]
  refine ⟨h.1.comp e.symm.isQuotientMap, ?_, ?_, ?_⟩
  · intro b
    simp [h.2.1 (a.symm b)]
  · intro b hb
    exact h.2.2.1 (a.symm b) (a.injective (by simpa using hb))
  · intro x y
    change q (e.symm x) = q (e.symm y) ↔ _
    rw [h.2.2.2, e.symm.injective.eq_iff]
    constructor
    · rintro (hxy | ⟨b, hx, hy⟩)
      · exact Or.inl hxy
      · refine Or.inr ⟨a b, ?_, ?_⟩
        · simpa [he] using congrArg e hx
        · simpa [he] using congrArg e hy
    · rintro (hxy | ⟨b, rfl, rfl⟩)
      · exact Or.inl hxy
      · exact Or.inr ⟨a.symm b, hs b, by simp [hs]⟩

lemma glue_unique {B Y M : Type u} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace M] {i : B → Y} {p r : B ≃ₜ B} {q : Y → M}
    (hi : Function.Injective i) (hp : Glues i p q) (hr : Glues i r q) : p = r := by
  ext b
  have h := hr.2.2.2 (i b) (i (p b)) |>.mp
    (hp.2.2.2 _ _ |>.mpr (Or.inr ⟨b, rfl, rfl⟩))
  rcases h with h | ⟨c, hc, hd⟩
  · exact (hp.2.2.1 b (hi h).symm).elim
  · rw [← hi hc] at hd
    exact hi hd

lemma conj_eq {G : Type*} [Group G] (a c p : G) :
    a * p * a⁻¹ = c * p * c⁻¹ ↔ Commute (c⁻¹ * a) p := by
  change _ ↔ (c⁻¹ * a) * p = p * (c⁻¹ * a)
  constructor
  · intro h
    calc
      (c⁻¹ * a) * p = c⁻¹ * (a * p * a⁻¹) * a := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      a * p * a⁻¹ = c * ((c⁻¹ * a) * p) * a⁻¹ := by group
      _ = _ := by rw [h]; group

noncomputable def shear {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) (n : ℕ) :
    (X × Circle) ≃ₜ (X × Circle) where
  toFun x := (x.1, f x.1 ^ n * x.2)
  invFun x := (x.1, (f x.1 ^ n)⁻¹ * x.2)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma circle_degree (n m : ℕ) (H : C(I × Circle, Circle))
    (h0 : ∀ z, H (0, z) = z ^ n) (h1 : ∀ z, H (1, z) = z ^ m) : n = m := by
  let K : C(I × I, Circle) :=
    ⟨fun x => H (x.1, Circle.exp (2 * Real.pi * x.2.val)), by fun_prop⟩
  let L (k : ℕ) : C(I, ℝ) := ⟨fun s => k * (2 * Real.pi * s.val), by fun_prop⟩
  have hk : ∀ s, K (0, s) = Circle.exp (L n s) := by intro s; simp [K, L, h0]
  have hm : ∀ s, K (1, s) = Circle.exp (L m s) := by intro s; simp [K, L, h1]
  let cov := Circle.isCoveringMap_exp
  let A := cov.liftHomotopy K (L n) hk
  have ha (t s : I) : Circle.exp (A (t, s)) = K (t, s) :=
    congr_fun (cov.liftHomotopy_lifts K (L n) hk) (t, s)
  have hz (s : I) : A (0, s) = L n s := cov.liftHomotopy_zero K (L n) hk s
  have step (f g : I → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ s, Circle.exp (f s) = Circle.exp (g s)) : f 1 - g 1 = f 0 - g 0 :=
    cov.const_of_comp (hf.sub hg) (fun x y => by simp [hfg]) 1 0
  have ht := step (fun t => A (t, 1)) (fun t => A (t, 0)) (by fun_prop)
    (by fun_prop) (fun t => by rw [ha, ha]; simp [K])
  have hs := step (fun s => A (1, s)) (L m) (by fun_prop) (L m).continuous
    (fun s => (ha 1 s).trans (hm s))
  rw [hz, hz] at ht
  simp [L] at ht hs
  exact_mod_cast (show (n : ℝ) = m by nlinarith [Real.pi_pos])

end OMA.P_mo_492623

open OMA.P_mo_492623

theorem OMA.solution : type_of% @OMA.S_mo_492623.main := by
  classical
  constructor
  · intro B Y M _ _ _ i p q hi hp
    have orbit (r : B ≃ₜ B) : r ∈ Markings i q ↔ ∃ a, Extends i a ∧ r = a * p * a⁻¹ := by
      constructor
      · rintro ⟨e, a, he, hr⟩
        exact ⟨a, ⟨e, he⟩, glue_unique hi hr (glue_conj hp he)⟩
      · rintro ⟨a, ⟨e, he⟩, rfl⟩
        exact ⟨e, a, he, glue_conj hp he⟩
    refine ⟨?_, orbit, ?_⟩
    · intro N _ r t ht
      constructor
      · rintro ⟨f, e, a, he, hf⟩
        refine ⟨e, a, he, hp.1.comp e.symm.isQuotientMap, ht.2.1, ht.2.2.1, ?_⟩
        intro x y
        rw [← ht.2.2.2, ← f.injective.eq_iff]
        simp [Function.comp_apply, hf]
      · rintro ⟨e, a, he, hr⟩
        have fibers (x y : Y) : (q ∘ e.symm) x = (q ∘ e.symm) y ↔ t x = t y := by
          rw [hr.2.2.2, ht.2.2.2]
        let Q : C(Y, M) := ⟨q ∘ e.symm, hr.1.continuous⟩
        have hQ : IsQuotientMap Q := hr.1
        let T : C(Y, N) := ⟨t, ht.1.continuous⟩
        have hT : Function.FactorsThrough T Q := fun x y h => (fibers x y).mp h
        let f := hQ.lift T hT
        have hf (x : Y) : f ((q ∘ e.symm) x) = t x :=
          DFunLike.congr_fun (hQ.lift_comp T hT) x
        have hc : (f : M → N) ∘ (q ∘ e.symm) = t := funext hf
        have fq := (hr.1.of_comp_iff).mp (hc.symm ▸ ht.1)
        have fi : Function.Injective f := by
          intro x y h
          obtain ⟨x, rfl⟩ := hr.1.surjective x
          obtain ⟨y, rfl⟩ := hr.1.surjective y
          exact (fibers _ _).mpr ((hf x).symm.trans (h.trans (hf y)))
        have fh : IsHomeomorph (f : M → N) :=
          ⟨fq.continuous, fq.isCoinducing.isOpenMap_of_injective fi, fi, fq.surjective⟩
        exact ⟨fh.homeomorph f, e, a, he, fun y => by simpa using hf (e y)⟩
    · intro Γ _ φ
      let g (a : B ≃ₜ B) := φ a * φ p * (φ a)⁻¹
      have hg (a) (ha : Extends i a) : g a ∈ φ '' Markings i q :=
        ⟨_, (orbit _).mpr ⟨a, ha, rfl⟩, by simp [g]⟩
      have image_eq : φ '' Markings i q = g '' {a | Extends i a} := by
        ext x
        constructor
        · rintro ⟨r, hr, rfl⟩
          obtain ⟨a, ha, rfl⟩ := (orbit r).mp hr
          exact ⟨a, ha, by simp [g]⟩
        · rintro ⟨a, ha, rfl⟩
          exact hg a ha
      rw [image_eq]
      constructor
      · intro hh
        have pick (x : g '' {a | Extends i a}) : ∃ a, Extends i a ∧ g a = x.val := x.property
        choose c he hc using pick
        letI := hh.to_subtype
        refine ⟨range c, finite_range c, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          exact he x
        · intro a ha
          let x : g '' {a | Extends i a} := ⟨g a, a, ha, rfl⟩
          exact ⟨c x, mem_range_self x, (conj_eq _ _ _).mp (hc x).symm⟩
      · rintro ⟨s, hs, _, h⟩
        apply (hs.image g).subset
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨c, hcs, hc⟩ := h a ha
        exact ⟨c, hcs, ((conj_eq _ _ _).mpr hc).symm⟩
  · intro D F W Z M _ _ _ _ _ j l p q hp
    rintro ⟨u, v, huv, hv⟩
    let a (n : ℕ) := (shear (u.comp j) n).sumCongr (Homeomorph.refl W)
    let e (n : ℕ) := (shear u n).sumCongr (Homeomorph.refl Z)
    have he (n) (b) : e n (pairedInclusion j l b) = pairedInclusion j l (a n b) := by
      cases b <;> rfl
    let r (n : ℕ) := a n * p * (a n)⁻¹
    refine ⟨r, fun n => ⟨e n, a n, he n, glue_conj hp (he n)⟩, ?_⟩
    intro n m hnm
    rintro ⟨H, h0, h1⟩
    let k : Circle → (D × Circle) ⊕ W := fun z => p (.inl (v z, 1))
    let proj : ((D × Circle) ⊕ W) → Circle := Sum.elim Prod.snd (fun _ => 1)
    have ck : Continuous k := by dsimp [k]; fun_prop
    have cp : Continuous proj := continuous_sum_dom.mpr ⟨continuous_snd, continuous_const⟩
    have eval (i : ℕ) (z : Circle) : proj (r i (k z)) = z ^ i := by
      obtain ⟨w, hw⟩ := hv z
      have fix : (a i).symm (k z) = k z := by
        change _ = k z
        rw [show k z = .inr w from hw]
        rfl
      simp only [r, Homeomorph.mul_apply, Homeomorph.inv_apply, fix]
      change proj (a i (p (p (.inl (v z, 1))))) = _
      rw [hp.2.1]
      change u (j (v z)) ^ i * 1 = _
      simp [huv]
    exact hnm (circle_degree n m ⟨fun x => proj (H (x.1, k x.2)), by fun_prop⟩
      (fun z => (congrArg proj (h0 (k z))).trans (eval n z))
      (fun z => (congrArg proj (h1 (k z))).trans (eval m z)))
