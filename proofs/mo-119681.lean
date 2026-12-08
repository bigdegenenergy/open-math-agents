import OMAStatements.S_mo_119681

open OMA.S_mo_119681

namespace OMA.P_mo_119681

lemma discrete_pro {p : ℕ} (hp : p.Prime) (Q : Type*) [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] [Finite Q] (hQ : ∃ k, Nat.card Q = p ^ k) :
    IsProPGroup p Q := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro N _ _
  obtain ⟨k, hk⟩ := hQ
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ N.index_dvd_card)
  exact ⟨l, hl⟩

noncomputable def act {Q : Type*} [Group Q] (A : Subgroup Q) :
    Q →* MulAut (Q ⧸ A → Q) where
  toFun q :=
    { toFun := fun f c => f (q⁻¹ • c)
      invFun := fun f c => f (q • c)
      left_inv := by intro f; funext c; simp [smul_smul]
      right_inv := by intro f; funext c; simp [smul_smul]
      map_mul' := by intros; rfl }
  map_one' := by ext f c; simp
  map_mul' := by intro a b; ext f c; simp [mul_smul]

noncomputable def mark {Q : Type*} [Group Q] (A : Subgroup Q) (a : Q) (c : Q ⧸ A) : Q := by
  classical
  exact if c = QuotientGroup.mk 1 then a else 1

lemma fixes {Q : Type*} [Group Q] (A : Subgroup Q) {a : Q} (ha : a ∈ A) :
    a • (QuotientGroup.mk 1 : Q ⧸ A) = QuotientGroup.mk 1 := by
  change (QuotientGroup.mk (a * 1) : Q ⧸ A) = QuotientGroup.mk 1
  simpa [QuotientGroup.eq] using A.inv_mem ha

noncomputable def special {Q : Type*} [Group Q] (A : Subgroup Q) :
    A →* SemidirectProduct (Q ⧸ A → Q) Q (act A) where
  toFun a := ⟨mark A a, a⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext c
      change mark A 1 c = 1
      simp [mark]
    · rfl
  map_mul' := by
    intro a b
    apply SemidirectProduct.ext
    · funext c
      change mark A (a.val * b.val) c = mark A a c * mark A b (a.val⁻¹ • c)
      have he : (a.val⁻¹ • c = QuotientGroup.mk 1) ↔ c = QuotientGroup.mk 1 := by
        constructor
        · intro h
          have h' := congrArg (fun d : Q ⧸ A => a.val • d) h
          simpa [smul_smul, fixes A a.property] using h'
        · intro h
          rw [h]
          exact fixes A (A.inv_mem a.property)
      simp only [mark, he]
      split <;> simp_all
    · rfl

lemma obstruction {Q : Type*} [Group Q] (A : Subgroup Q) (a : A) (ha : a.val ≠ 1)
    (w : SemidirectProduct (Q ⧸ A → Q) Q (act A))
    (hc : special A a * w = w * special A a) : w.right ∈ A := by
  classical
  let c : Q ⧸ A := w.right • QuotientGroup.mk 1
  have hr := congrArg SemidirectProduct.right hc
  change a.val * w.right = w.right * a.val at hr
  have hf : a.val⁻¹ • c = c := by
    change a.val⁻¹ • (w.right • (QuotientGroup.mk 1 : Q ⧸ A)) = w.right • QuotientGroup.mk 1
    rw [← mul_smul, show a.val⁻¹ * w.right = w.right * a.val⁻¹ by
      calc
        _ = a.val⁻¹ * (w.right * a.val) * a.val⁻¹ := by group
        _ = _ := by rw [← hr]; group,
      mul_smul, fixes A (A.inv_mem a.property)]
  have he := congrArg (fun z => z.left c) hc
  change mark A a c * w.left (a.val⁻¹ • c) =
    w.left c * mark A a (w.right⁻¹ • c) at he
  rw [hf, show w.right⁻¹ • c = QuotientGroup.mk 1 by simp [c, smul_smul]] at he
  by_contra hn
  have hne : c ≠ QuotientGroup.mk 1 := by
    intro h
    change (QuotientGroup.mk (w.right * 1) : Q ⧸ A) = QuotientGroup.mk 1 at h
    exact hn (by simpa [QuotientGroup.eq] using h)
  apply ha
  simpa [mark, hne] using he.symm

end OMA.P_mo_119681

open OMA.P_mo_119681

theorem OMA.solution : type_of% @OMA.S_mo_119681.main := by
  classical
  intro p hp n Gs _ _ hGs G _ _ hG incl hfree i g hg
  letI := hG.1
  letI := hG.2.1
  letI := hG.2.2.1
  letI := hG.2.2.2.1
  let ψ : ∀ j, Gs j →* Gs i := fun j => if h : j = i then h ▸ MonoidHom.id (Gs i) else 1
  have hψ : ∀ j, Continuous (ψ j) := by
    intro j
    by_cases h : j = i
    · subst j; simpa [ψ] using (continuous_id : Continuous (id : Gs i → Gs i))
    · simp only [ψ, dif_neg h]
      exact (continuous_const : Continuous (fun _ : Gs j => (1 : Gs i)))
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := hfree.2 (Gs i) (hGs i) ψ hψ
  have hinj : Function.Injective (incl i) := by
    apply Function.LeftInverse.injective (g := r)
    intro a
    have h := DFunLike.congr_fun (hr' i) a
    simpa [ψ] using h
  ext x
  simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map]
  constructor
  · intro hx
    have hm : x ∈ (incl i).range := by
      by_contra hn
      letI := (hGs i).2.1
      have hc : IsClosed (Set.range (fun a : Gs i => x * incl i a)) :=
        (isCompact_range (continuous_const.mul (hfree.1 i))).isClosed
      let U := ((Set.range (fun a : Gs i => x * incl i a)) ∪ {incl i g})ᶜ
      have hu : IsOpen U := (hc.union isClosed_singleton).isOpen_compl
      have hu1 : (1 : G) ∈ U := by
        rintro (⟨a, ha⟩ | ha)
        · apply hn
          exact ⟨a⁻¹, by rw [map_inv]; exact (eq_inv_iff_mul_eq_one.mpr ha).symm⟩
        · exact hg (hinj (by simpa using ha.symm))
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hu hu1
      let Q := G ⧸ N.toSubgroup
      let q : G →* Q := QuotientGroup.mk' N.toSubgroup
      letI : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen
      obtain ⟨k, hk⟩ := hG.2.2.2.2 N.toSubgroup N.isOpen inferInstance
      have hcard : Nat.card Q = p ^ k := hk
      letI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
      have hq : Continuous q := QuotientGroup.continuous_mk
      let A := (q.comp (incl i)).range
      have hgq : q (incl i g) ≠ 1 := fun h => (hN ((QuotientGroup.eq_one_iff _).mp h)) (Or.inr rfl)
      have hxq : q x ∉ A := by
        rintro ⟨a, ha⟩
        have h : q (x * incl i a⁻¹) = 1 := by simp [q] at ha ⊢; rw [ha]; simp
        exact (hN ((QuotientGroup.eq_one_iff _).mp h)) (Or.inl ⟨a⁻¹, rfl⟩)
      let W := SemidirectProduct (Q ⧸ A → Q) Q (act A)
      letI : TopologicalSpace W := ⊥
      letI : DiscreteTopology W := ⟨rfl⟩
      letI : Finite W := Finite.of_equiv _ (SemidirectProduct.equivProd (φ := act A)).symm
      have hwcard : Nat.card W = p ^ (k * Nat.card (Q ⧸ A) + k) := by
        rw [Nat.card_congr (SemidirectProduct.equivProd (φ := act A)), Nat.card_prod, Nat.card_fun, hcard, ← pow_mul, ← pow_add]
      let f : ∀ j, Gs j →* W := fun j =>
        if h : j = i then h ▸ (special A).comp (q.comp (incl i)).rangeRestrict
        else SemidirectProduct.inr.comp (q.comp (incl j))
      have hf : ∀ j, Continuous (f j) := by
        intro j
        by_cases h : j = i
        · subst j
          simp only [f, dif_pos rfl]
          change Continuous (fun a : Gs i => (⟨mark A (q (incl i a)), q (incl i a)⟩ : W))
          exact (continuous_of_discreteTopology (f := fun a : Q => (⟨mark A a, a⟩ : W))).comp (hq.comp (hfree.1 i))
        · simpa [f, h] using (continuous_of_discreteTopology (f := (SemidirectProduct.inr : Q →* W))).comp (hq.comp (hfree.1 j))
      obtain ⟨F, ⟨hF, hF'⟩, _⟩ := hfree.2 W (discrete_pro hp W ⟨_, hwcard⟩) f hf
      have heq : SemidirectProduct.rightHom.comp F = q := by
        obtain ⟨m, _, hm⟩ := hfree.2 Q (discrete_pro hp Q ⟨_, hcard⟩)
          (fun j => q.comp (incl j)) (fun j => hq.comp (hfree.1 j))
        have hproj : Continuous (SemidirectProduct.rightHom : W →* Q) := continuous_of_discreteTopology
        apply (hm _ ⟨hproj.comp hF, ?_⟩).trans
          (hm _ ⟨hq, fun _ => rfl⟩).symm
        intro j
        rw [MonoidHom.comp_assoc, hF']
        by_cases h : j = i
        · subst j; simp only [f, dif_pos rfl]; rfl
        · simp only [f, dif_neg h]; rfl
      have hgF : F (incl i g) = special A ((q.comp (incl i)).rangeRestrict g) := by
        simpa [f] using DFunLike.congr_fun (hF' i) g
      have hcomm := congrArg F hx
      simp only [map_mul, hgF] at hcomm
      exact hxq (by
        have h := obstruction A ((q.comp (incl i)).rangeRestrict g) hgq (F x) hcomm.symm
        have he := DFunLike.congr_fun heq x
        change (F x).right = q x at he
        rwa [← he])
    obtain ⟨a, rfl⟩ := hm
    exact ⟨a, hinj (by simpa only [map_mul] using hx), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    simpa only [map_mul] using congrArg (incl i) ha
