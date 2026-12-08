import OMAStatements.S_mo_392979

open OMA.S_mo_392979

namespace OMA.P_mo_392979

abbrev GL₂ (E : Type*) [Field E] := Matrix.GeneralLinearGroup (Fin 2) E

noncomputable def mkPGL {E : Type*} [Field E] : GL₂ E →* PGL₂ E :=
  QuotientGroup.mk' (Subgroup.center (GL₂ E))

lemma mkPGL_surjective {E : Type*} [Field E] : Function.Surjective (mkPGL (E := E)) :=
  QuotientGroup.mk'_surjective _

def mkGL {E : Type*} [Field E] (a b c d : E) (h : a * d - b * c ≠ 0) : GL₂ E :=
  let Δ := a * d - b * c
  { val := !![a, b; c, d]
    inv := !![d / Δ, -b / Δ; -c / Δ, a / Δ]
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [show Δ ≠ 0 from h]; simp only [Δ]; ring)
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [show Δ ≠ 0 from h]; simp only [Δ]; ring) }

@[simp]
lemma mkGL_val {E : Type*} [Field E] (a b c d : E) (h : a * d - b * c ≠ 0) :
    ((mkGL a b c d h : GL₂ E) : Matrix (Fin 2) (Fin 2) E) = !![a, b; c, d] := rfl

lemma mkPGL_eq_iff {E : Type*} [Field E] {A B : GL₂ E} :
    mkPGL A = mkPGL B ↔ ∃ c : E, c ≠ 0 ∧ (B : Matrix (Fin 2) (Fin 2) E) = c • (A : Matrix (Fin 2) (Fin 2) E) := by
  change QuotientGroup.mk' (Subgroup.center (GL₂ E)) A = QuotientGroup.mk' _ B ↔ _
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z, hz, hAB⟩
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    rcases hz with ⟨u, rfl⟩
    refine ⟨u.1, u.ne_zero, ?_⟩
    have hval : (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u).1 = B.1 :=
      congrArg (fun M : GL₂ E => M.1) hAB
    ext i j
    have hij := congrFun (congrFun hval i) j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar] at hij ⊢ <;>
      linear_combination -hij
  · rintro ⟨c, hc, hBA⟩
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc), ?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨Units.mk0 c hc, rfl⟩
    · apply Units.ext
      ext i j
      have hij := congrFun (congrFun hBA i) j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar] at hij ⊢ <;>
        linear_combination -hij

lemma mkPGL_eq_one_iff {E : Type*} [Field E] {A : GL₂ E} :
    mkPGL A = 1 ↔ ∃ c : E, c ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) E) = c • (1 : Matrix (Fin 2) (Fin 2) E) := by
  rw [show (1 : PGL₂ E) = mkPGL 1 from rfl, eq_comm, mkPGL_eq_iff]
  simp

noncomputable def mapPGL {F K : Type*} [Field F] [Field K] (i : F →+* K) : PGL₂ F →* PGL₂ K :=
  QuotientGroup.lift (Subgroup.center (GL₂ F))
    (mkPGL.comp (Matrix.GeneralLinearGroup.map i))
    (fun A hA => by
      change mkPGL (Matrix.GeneralLinearGroup.map i A) = 1
      rw [mkPGL_eq_one_iff]
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
      rcases hA with ⟨u, rfl⟩
      refine ⟨i u.1, map_ne_zero_iff i i.injective |>.mpr u.ne_zero, ?_⟩
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map])

@[simp]
lemma mapPGL_mkPGL {F K : Type*} [Field F] [Field K] (i : F →+* K) (A : GL₂ F) :
    mapPGL i (mkPGL A) = mkPGL (Matrix.GeneralLinearGroup.map i A) := rfl

lemma mapPGL_range {F K : Type*} [Field F] [Field K] (i : F →+* K) :
    (mapPGL i).range = subfieldPGL₂ i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rcases mkPGL_surjective y with ⟨A, rfl⟩
    exact ⟨A, rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨mkPGL A, rfl⟩

lemma mapPGL_injective {F K : Type*} [Field F] [Field K] (i : F →+* K) :
    Function.Injective (mapPGL i) := by
  rw [injective_iff_map_eq_one]
  intro y hy
  rcases mkPGL_surjective y with ⟨A, rfl⟩
  rw [mapPGL_mkPGL, mkPGL_eq_one_iff] at hy
  rcases hy with ⟨c, hc, hA⟩
  rw [mkPGL_eq_one_iff]
  have h00 : i (A.1 0 0) = c := by
    simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hA 0) 0
  have h01 : i (A.1 0 1) = 0 := by
    simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hA 0) 1
  have h10 : i (A.1 1 0) = 0 := by
    simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hA 1) 0
  have h11 : i (A.1 1 1) = c := by
    simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hA 1) 1
  have hA00 : A.1 0 0 ≠ 0 := by
    intro h0
    apply hc
    rw [← h00, h0, map_zero]
  refine ⟨A.1 0 0, hA00, ?_⟩
  ext r s
  fin_cases r <;> fin_cases s
  · simp
  · simp [i.injective (h01.trans (map_zero i).symm)]
  · simp [i.injective (h10.trans (map_zero i).symm)]
  · simp [i.injective (h11.trans h00.symm)]

lemma det_ne_zero_of_GL {E : Type*} [Field E] (A : GL₂ E) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 ≠ 0 := by
  have h : A.1.det ≠ 0 := by
    have hu : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
    exact hu.ne_zero
  simpa [Matrix.det_fin_two] using h

lemma card_GL₂ (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (GL₂ F) = (Fintype.card F * Fintype.card F - 1) * (Fintype.card F * (Fintype.card F - 1)) := by
  let q := Fintype.card F
  let S : Finset (F × F × F × F) :=
    Finset.univ.filter fun p => p.1 * p.2.2.2 - p.2.1 * p.2.2.1 ≠ 0
  have heq : Fintype.card (GL₂ F) = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1), by
          simp [S, det_ne_zero_of_GL A]⟩
        invFun := fun p => mkGL p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 (Finset.mem_filter.mp p.2).2
        left_inv := fun A => by
          apply Units.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        right_inv := fun p => by
          apply Subtype.ext
          simp }
  rw [heq]
  let NZ : Finset (F × F) := Finset.univ.filter fun ab => ab ≠ (0, 0)
  have hNZ : NZ.card = q * q - 1 := by
    have h1 : NZ = Finset.univ.erase (0, 0) := by
      ext x; simp [NZ]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod]
  have hS : S.card = ∑ ab ∈ NZ, (Finset.univ.filter fun cd : F × F => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0).card := by
    have hbi : S = NZ.biUnion fun ab =>
        (Finset.univ.filter fun cd : F × F => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0).map
          ⟨fun cd => (ab.1, ab.2, cd.1, cd.2), fun _ _ h => by
            rcases Prod.mk.inj h with ⟨_, h1⟩
            rcases Prod.mk.inj h1 with ⟨_, h2⟩
            exact h2⟩ := by
      ext ⟨a, b, c, d⟩
      simp only [S, NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk, ne_eq]
      constructor
      · intro h
        refine ⟨(a, b), ?_, (c, d), h, rfl⟩
        intro hab
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        simp at h
      · rintro ⟨⟨a', b'⟩, _, ⟨c', d'⟩, h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact h
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro ab _
      rw [Finset.card_map]
    · intro ab₁ _ ab₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨cd₁, _, rfl⟩
      rcases hx2 with ⟨cd₂, _, h⟩
      apply hne
      injection h with h1 h2
      injection h2 with h3 _
      exact Prod.ext h1.symm h3.symm
  rw [hS]
  have hfib : ∀ ab ∈ NZ,
      (Finset.univ.filter fun cd : F × F => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0).card = q * (q - 1) := by
    intro ⟨a, b⟩ hab
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hab
    by_cases ha : a ≠ 0
    · have hcard : (Finset.univ.filter fun cd : F × F => a * cd.2 - b * cd.1 ≠ 0).card =
          ∑ c : F, (Finset.univ.filter fun d : F => d ≠ a⁻¹ * (b * c)).card := by
        have hbi : (Finset.univ.filter fun cd : F × F => a * cd.2 - b * cd.1 ≠ 0) =
            Finset.univ.biUnion fun c : F =>
              (Finset.univ.filter fun d : F => d ≠ a⁻¹ * (b * c)).map
                ⟨fun d => (c, d), fun _ _ h => (Prod.mk.inj h).2⟩ := by
          ext ⟨c, d⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq, ne_eq]
          constructor
          · intro h
            refine ⟨c, d, ?_, rfl⟩
            intro hd
            apply h
            rw [hd, mul_inv_cancel_left₀ ha, sub_self]
          · rintro ⟨c', d', hd, hcd⟩ h0
            rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
            apply hd
            have h1 : a * d' = b * c' := sub_eq_zero.mp h0
            rw [← h1, inv_mul_cancel_left₀ ha]
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro c _; rw [Finset.card_map]
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
      rw [hcard]
      have hsub : ∀ c : F, (Finset.univ.filter fun d : F => d ≠ a⁻¹ * (b * c)).card = q - 1 := by
        intro c
        have : (Finset.univ.filter fun d : F => d ≠ a⁻¹ * (b * c)) =
            Finset.univ.erase (a⁻¹ * (b * c)) := by ext d; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp [hsub, q]
    · push Not at ha
      have hb : b ≠ 0 := by
        intro hb0; exact hab (Prod.ext ha hb0)
      have heq2 : (Finset.univ.filter fun cd : F × F => a * cd.2 - b * cd.1 ≠ 0) =
          (Finset.univ.erase (0 : F)) ×ˢ (Finset.univ : Finset F) := by
        ext ⟨c, d⟩
        simp [ha, hb]
      rw [heq2, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, mul_comm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hNZ]

lemma card_center_GL₂ (F : Type*) [Field F] [Finite F] :
    Nat.card (Subgroup.center (GL₂ F)) = Nat.card F - 1 := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have e : Fˣ ≃ Subgroup.center (GL₂ F) :=
    Equiv.ofBijective
      (fun u => ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, by
        rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨u, rfl⟩⟩)
      ⟨fun u₁ u₂ h => by
        have hv : (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁).1 =
            (Matrix.GeneralLinearGroup.scalar (Fin 2) u₂).1 :=
          congrArg (fun z : Subgroup.center (GL₂ F) => z.1.1) h
        have h00 := congrFun (congrFun hv 0) 0
        exact Units.ext (by simpa [Matrix.GeneralLinearGroup.scalar] using h00),
       fun z => by
        have hz : z.1 ∈ (Matrix.GeneralLinearGroup.scalar (Fin 2)).range :=
          (SetLike.ext_iff.mp Matrix.GeneralLinearGroup.center_eq_range_scalar z.1).mp z.2
        rcases hz with ⟨u, hu⟩
        exact ⟨u, Subtype.ext hu⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

lemma card_PGL₂ (F : Type*) [Field F] [Finite F] :
    Nat.card (PGL₂ F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hlag : Nat.card (Subgroup.center (GL₂ F)) * Nat.card (PGL₂ F) = Nat.card (GL₂ F) := by
    have h := Subgroup.card_mul_index (Subgroup.center (GL₂ F))
    rw [Subgroup.index_eq_card] at h
    exact h
  rw [card_center_GL₂, Nat.card_eq_fintype_card (α := GL₂ F), card_GL₂, ← Nat.card_eq_fintype_card] at hlag
  have hq : 1 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hpos : 0 < Nat.card F - 1 := by omega
  have hrhs : (Nat.card F * Nat.card F - 1) * (Nat.card F * (Nat.card F - 1)) =
      (Nat.card F - 1) * (Nat.card F * (Nat.card F ^ 2 - 1)) := by
    rw [sq]
    ring
  rw [hrhs] at hlag
  exact Nat.eq_of_mul_eq_mul_left hpos hlag

lemma card_subfieldPGL₂ {F K : Type*} [Field F] [Field K] [Finite F] (i : F →+* K) :
    Nat.card (subfieldPGL₂ i) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  rw [← mapPGL_range i]
  have e : PGL₂ F ≃* (mapPGL i).range := MulEquiv.ofBijective (mapPGL i).rangeRestrict
    ⟨fun a b h => mapPGL_injective i (congrArg Subtype.val h), (mapPGL i).rangeRestrict_surjective⟩
  rw [← Nat.card_congr e.toEquiv, card_PGL₂]

lemma card_subgroupOf_eq_inf {G : Type*} [Group G] (N H : Subgroup G) :
    Nat.card (N.subgroupOf H) = Nat.card (N ⊓ H : Subgroup G) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma relIndex_eq_div {G : Type*} [Group G] [Finite G] (L H : Subgroup G) (hLH : L ≤ H) :
    L.relIndex H = Nat.card H / Nat.card L := by
  have h1 : Nat.card (L.subgroupOf H) * L.relIndex H = Nat.card H :=
    Subgroup.card_mul_index (L.subgroupOf H)
  have h2 : Nat.card (L.subgroupOf H) = Nat.card L := by
    rw [card_subgroupOf_eq_inf, inf_eq_left.mpr hLH]
  rw [h2] at h1
  have hpos : 0 < Nat.card L := Nat.card_pos
  rw [← h1, Nat.mul_div_cancel_left _ hpos]

lemma normalizer_map_conj {G : Type*} [Group G] (L : Subgroup G) (h : G) :
    Subgroup.normalizer ((L.map (MulAut.conj h).toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.normalizer (L : Set G)).map (MulAut.conj h).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_normalizer_iff, SetLike.mem_coe, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    intro y
    have hxy := hx (h * y * h⁻¹)
    constructor
    · intro hy
      have h1 : ∃ a ∈ L, h * a * h⁻¹ = h * y * h⁻¹ := ⟨y, hy, rfl⟩
      rcases hxy.mp h1 with ⟨a, haL, ha⟩
      have : h⁻¹ * x * h * y * (h⁻¹ * x * h)⁻¹ = a := by
        have := congrArg (fun z => h⁻¹ * z * h) ha
        simpa [mul_assoc] using this.symm
      rw [this]
      exact haL
    · intro hy
      have h1 : ∃ a ∈ L, h * a * h⁻¹ = x * (h * y * h⁻¹) * x⁻¹ :=
        ⟨h⁻¹ * x * h * y * (h⁻¹ * x * h)⁻¹, hy, by group⟩
      rcases hxy.mpr h1 with ⟨a, haL, ha⟩
      have : y = a := by
        have := congrArg (fun z => h⁻¹ * z * h) ha
        simpa [mul_assoc] using this.symm
      rw [this]
      exact haL
  · rintro ⟨g, hg, rfl⟩ y
    constructor
    · rintro ⟨a, haL, rfl⟩
      refine ⟨g * a * g⁻¹, (hg a).mp haL, by group⟩
    · rintro ⟨a, haL, ha⟩
      refine ⟨g⁻¹ * a * g, ?_, ?_⟩
      · have hga := (hg (g⁻¹ * a * g)).mpr (by simpa [mul_assoc] using haL)
        exact hga
      · have := congrArg (fun z => h * g⁻¹ * h⁻¹ * z * (h * g⁻¹ * h⁻¹)⁻¹) ha
        simpa [mul_assoc] using this

lemma conj_invariance {G : Type*} [Group G] [Finite G] (H L : Subgroup G) (hLH : L ≤ H)
    (h : G) (hh : h ∈ H) :
    let L' := L.map (MulAut.conj h).toMonoidHom
    let N := Subgroup.normalizer (L : Set G)
    let N' := Subgroup.normalizer (L' : Set G)
    Nat.card N' = Nat.card N ∧
    Nat.card (N'.subgroupOf H) = Nat.card (N.subgroupOf H) ∧
    L'.relIndex H = L.relIndex H := by
  intro L' N N'
  have hN' : N' = N.map (MulAut.conj h).toMonoidHom := normalizer_map_conj L h
  have hcardN : Nat.card N' = Nat.card N := by
    rw [hN']
    exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj h) N).symm.toEquiv
  have hcardNH : Nat.card (N'.subgroupOf H) = Nat.card (N.subgroupOf H) := by
    rw [card_subgroupOf_eq_inf, card_subgroupOf_eq_inf, hN']
    have hinf : N.map (MulAut.conj h).toMonoidHom ⊓ H = (N ⊓ H).map (MulAut.conj h).toMonoidHom := by
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨⟨a, haN, rfl⟩, hxH⟩
        refine ⟨a, ⟨haN, ?_⟩, rfl⟩
        have : a = h⁻¹ * (h * a * h⁻¹) * h := by group
        rw [this]
        exact H.mul_mem (H.mul_mem (H.inv_mem hh) hxH) hh
      · rintro ⟨a, ⟨haN, haH⟩, rfl⟩
        exact ⟨⟨a, haN, rfl⟩, H.mul_mem (H.mul_mem hh haH) (H.inv_mem hh)⟩
    rw [hinf]
    exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj h) (N ⊓ H)).symm.toEquiv
  have hL'H : L' ≤ H := by
    rintro x ⟨a, haL, rfl⟩
    exact H.mul_mem (H.mul_mem hh (hLH haL)) (H.inv_mem hh)
  have hrel : L'.relIndex H = L.relIndex H := by
    rw [relIndex_eq_div L' H hL'H, relIndex_eq_div L H hLH]
    have hcardL : Nat.card L' = Nat.card L :=
      Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj h) L).symm.toEquiv
    rw [hcardL]
  exact ⟨hcardN, hcardNH, hrel⟩

-- Helper: Cayley-Hamilton for 2x2 matrices
lemma cayley_hamilton_two {E : Type*} [Field E] (A : Matrix (Fin 2) (Fin 2) E) :
    let t := A 0 0 + A 1 1
    let d := A 0 0 * A 1 1 - A 0 1 * A 1 0
    A * A - t • A + d • 1 = 0 := by
  intro t d
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, t, d] <;> ring

-- Helper: power of 1 + N when N^2 = 0
lemma one_add_pow_of_sq_zero {E : Type*} [Field E] (N : Matrix (Fin 2) (Fin 2) E)
    (hN : N * N = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : E) • N := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hN, smul_zero, add_zero,
      add_assoc, Nat.cast_succ, add_smul, one_smul]

-- Helper: quadratic form has no nontrivial zeros when quadratic has no roots
lemma quad_form_ne_zero {E : Type*} [Field E] {t d : E}
    (hno : ∀ lam : E, lam ^ 2 - t * lam + d ≠ 0) {x y : E} (hxy : x ≠ 0 ∨ y ≠ 0) :
    x ^ 2 + t * x * y + d * y ^ 2 ≠ 0 := by
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    simpa using pow_ne_zero 2 hx
  · intro h0
    apply hno (-x / y)
    have : (-x / y) ^ 2 - t * (-x / y) + d = (x ^ 2 + t * x * y + d * y ^ 2) / y ^ 2 := by
      field_simp [hy]
      ring
    rw [this, h0, zero_div]

-- Subgroup of GL₂ E of the form x • 1 + y • A when char poly of A has no root in E
def centralizerGL {E : Type*} [Field E] (A : GL₂ E)
    (hno : ∀ lam : E, lam ^ 2 - (A.1 0 0 + A.1 1 1) * lam +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) ≠ 0) : Subgroup (GL₂ E) where
  carrier := { M : GL₂ E | ∃ x y : E, M.1 = x • (1 : Matrix (Fin 2) (Fin 2) E) + y • A.1 }
  mul_mem' := by
    rintro M₁ M₂ ⟨x₁, y₁, h₁⟩ ⟨x₂, y₂, h₂⟩
    let t := A.1 0 0 + A.1 1 1
    let d := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0
    have hch : A.1 * A.1 = t • A.1 - d • (1 : Matrix (Fin 2) (Fin 2) E) := by
      have h := cayley_hamilton_two A.1
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      linear_combination hij
    refine ⟨x₁ * x₂ - d * y₁ * y₂, x₁ * y₂ + y₁ * x₂ + t * y₁ * y₂, ?_⟩
    change M₁.1 * M₂.1 = _
    rw [h₁, h₂]
    ext i j
    have hij := congrFun (congrFun hch i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply] at hij ⊢
    rw [hij]
    ring
  one_mem' := ⟨1, 0, by simp⟩
  inv_mem' := by
    rintro M ⟨x, y, hM⟩
    let t := A.1 0 0 + A.1 1 1
    let d := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : M.1 = 0 := by rw [hM, h.1, h.2]; simp
      have hdet := det_ne_zero_of_GL M
      rw [h0] at hdet
      simp at hdet
    have hΔ : x ^ 2 + t * x * y + d * y ^ 2 ≠ 0 := quad_form_ne_zero hno hxy
    have hch : A.1 * A.1 = t • A.1 - d • (1 : Matrix (Fin 2) (Fin 2) E) := by
      have h := cayley_hamilton_two A.1
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      linear_combination hij
    let Δ := x ^ 2 + t * x * y + d * y ^ 2
    refine ⟨(x + t * y) / Δ, -y / Δ, ?_⟩
    have hmul : M.1 * (((x + t * y) / Δ) • (1 : Matrix (Fin 2) (Fin 2) E) + (-y / Δ) • A.1) = 1 := by
      rw [hM]
      ext i j
      have hij := congrFun (congrFun hch i) j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.sub_apply] at hij ⊢
      rw [hij]
      fin_cases i <;> fin_cases j <;> simp <;>
        (field_simp [show Δ ≠ 0 from hΔ]; simp only [Δ]; ring)
    have hinv : M.inv = ((x + t * y) / Δ) • (1 : Matrix (Fin 2) (Fin 2) E) + (-y / Δ) • A.1 := by
      calc M.inv = M.inv * 1 := (Matrix.mul_one _).symm
        _ = M.inv * (M.1 * (((x + t * y) / Δ) • 1 + (-y / Δ) • A.1)) := by rw [hmul]
        _ = (M.inv * M.1) * (((x + t * y) / Δ) • 1 + (-y / Δ) • A.1) := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * (((x + t * y) / Δ) • 1 + (-y / Δ) • A.1) := by rw [M.inv_val]
        _ = ((x + t * y) / Δ) • 1 + (-y / Δ) • A.1 := Matrix.one_mul _
    exact hinv

lemma not_scalar_of_no_root {E : Type*} [Field E] (A : GL₂ E)
    (hno : ∀ lam : E, lam ^ 2 - (A.1 0 0 + A.1 1 1) * lam +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) ≠ 0) :
    ∀ c : E, A.1 ≠ c • (1 : Matrix (Fin 2) (Fin 2) E) := by
  intro c hc
  apply hno c
  have h00 : A.1 0 0 = c := by simpa using congrFun (congrFun hc 0) 0
  have h01 : A.1 0 1 = 0 := by simpa using congrFun (congrFun hc 0) 1
  have h10 : A.1 1 0 = 0 := by simpa using congrFun (congrFun hc 1) 0
  have h11 : A.1 1 1 = c := by simpa using congrFun (congrFun hc 1) 1
  rw [h00, h01, h10, h11]
  ring

lemma card_centralizerPGL {E : Type*} [Field E] [Finite E] (A : GL₂ E)
    (hno : ∀ lam : E, lam ^ 2 - (A.1 0 0 + A.1 1 1) * lam +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) ≠ 0) :
    Nat.card ((centralizerGL A hno).map mkPGL) = Nat.card E + 1 := by
  classical
  haveI : Fintype E := Fintype.ofFinite E
  let U := centralizerGL A hno
  let t := A.1 0 0 + A.1 1 1
  let d := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0
  have hdet_xy : ∀ x y : E,
      ((x • (1 : Matrix (Fin 2) (Fin 2) E) + y • A.1) 0 0 *
        (x • (1 : Matrix (Fin 2) (Fin 2) E) + y • A.1) 1 1 -
       (x • (1 : Matrix (Fin 2) (Fin 2) E) + y • A.1) 0 1 *
        (x • (1 : Matrix (Fin 2) (Fin 2) E) + y • A.1) 1 0) =
      x ^ 2 + t * x * y + d * y ^ 2 := by
    intro x y
    simp [t, d]
    ring
  have hinj : ∀ x₁ y₁ x₂ y₂ : E,
      x₁ • (1 : Matrix (Fin 2) (Fin 2) E) + y₁ • A.1 =
      x₂ • (1 : Matrix (Fin 2) (Fin 2) E) + y₂ • A.1 → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h
    by_cases hy : y₁ = y₂
    · subst hy
      have h1 : x₁ • (1 : Matrix (Fin 2) (Fin 2) E) = x₂ • 1 := by
        ext i j
        have := congrFun (congrFun h i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
        linear_combination this
      have h00 := congrFun (congrFun h1 0) 0
      simp at h00
      exact ⟨h00, rfl⟩
    · exfalso
      have hne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy
      apply not_scalar_of_no_root A hno ((x₂ - x₁) / (y₁ - y₂))
      ext i j
      have := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
      have hmul : (y₁ - y₂) * A.1 i j = (x₂ - x₁) * (1 : Matrix (Fin 2) (Fin 2) E) i j := by
        linear_combination this
      field_simp [hne]
      linear_combination hmul
  have hcardU : Nat.card U = Nat.card E ^ 2 - 1 := by
    let NZ := { p : E × E // p ≠ (0, 0) }
    have e : NZ ≃ U :=
      Equiv.ofBijective
        (fun p =>
          let x := p.1.1
          let y := p.1.2
          have hxy : x ≠ 0 ∨ y ≠ 0 := by
            by_contra h; push Not at h; exact p.2 (Prod.ext h.1 h.2)
          have hdet : (x + y * A.1 0 0) * (x + y * A.1 1 1) - (y * A.1 0 1) * (y * A.1 1 0) ≠ 0 := by
            have := hdet_xy x y
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
              smul_eq_mul, mul_one, mul_zero, zero_add] at this
            rw [this]
            exact quad_form_ne_zero hno hxy
          ⟨mkGL (x + y * A.1 0 0) (y * A.1 0 1) (y * A.1 1 0) (x + y * A.1 1 1) hdet,
            ⟨x, y, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩)
        ⟨fun p₁ p₂ h => by
          have hval : p₁.1.1 • (1 : Matrix (Fin 2) (Fin 2) E) + p₁.1.2 • A.1 =
              p₂.1.1 • (1 : Matrix (Fin 2) (Fin 2) E) + p₂.1.2 • A.1 := by
            have hm := congrArg (fun M : U => M.1.1) h
            ext i j
            have hij := congrFun (congrFun hm i) j
            fin_cases i <;> fin_cases j <;> simpa using hij
          have h2 := hinj _ _ _ _ hval
          exact Subtype.ext (Prod.ext h2.1 h2.2),
         fun ⟨M, x, y, hM⟩ => by
          have hne : (x, y) ≠ (0, 0) := by
            intro h0
            rcases Prod.mk.inj h0 with ⟨hx, hy⟩
            have hM0 : M.1 = 0 := by rw [hM, hx, hy]; simp
            have hd := det_ne_zero_of_GL M
            rw [hM0] at hd
            simp at hd
          refine ⟨⟨(x, y), hne⟩, Subtype.ext (Units.ext ?_)⟩
          dsimp
          rw [hM]
          ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    have hNZ : Fintype.card NZ = Fintype.card E * Fintype.card E - 1 := by
      have : Fintype.card NZ = (Finset.univ.erase ((0, 0) : E × E)).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun p => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
            invFun := fun p => ⟨p.1, (Finset.mem_erase.mp p.2).1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod]
    rw [hNZ, Nat.card_eq_fintype_card, sq]
  have hZle : Subgroup.center (GL₂ E) ≤ U := by
    intro z hz
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    rcases hz with ⟨u, rfl⟩
    refine ⟨u.1, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]
  have hker : (mkPGL (E := E)).ker = Subgroup.center (GL₂ E) := QuotientGroup.ker_mk' _
  have hrel : Nat.card (Subgroup.center (GL₂ E)) * Nat.card (U.map mkPGL) = Nat.card U := by
    have h1 := Subgroup.relIndex_ker (mkPGL (E := E)) (K := U)
    rw [hker] at h1
    rw [← h1]
    have h2 := Subgroup.card_mul_index ((Subgroup.center (GL₂ E)).subgroupOf U)
    rw [card_subgroupOf_eq_inf, inf_eq_left.mpr hZle] at h2
    exact h2
  rw [card_center_GL₂, hcardU] at hrel
  have hq : 1 < Nat.card E := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hpos : 0 < Nat.card E - 1 := by omega
  have hfact : Nat.card E ^ 2 - 1 = (Nat.card E - 1) * (Nat.card E + 1) := by
    zify [hq.le, show 1 ≤ Nat.card E ^ 2 by nlinarith]
    ring
  rw [hfact] at hrel
  exact Nat.eq_of_mul_eq_mul_left hpos hrel

-- Eigenvalue diagonalization when char poly has two distinct roots in F
lemma exists_conj_diag_of_distinct_roots {F : Type*} [Field F] (A : GL₂ F)
    (lam₁ lam₂ : F) (hne : lam₁ ≠ lam₂)
    (hsum : lam₁ + lam₂ = A.1 0 0 + A.1 1 1)
    (hprod : lam₁ * lam₂ = A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) :
    ∃ P : GL₂ F, (P⁻¹ * A * P).1 = !![lam₁, 0; 0, lam₂] := by
  have heig : ∀ lam : F, lam ^ 2 - (A.1 0 0 + A.1 1 1) * lam +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) = 0 →
      ∃ v : Fin 2 → F, (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧
        A.1 0 0 * v 0 + A.1 0 1 * v 1 = lam * v 0 ∧
        A.1 1 0 * v 0 + A.1 1 1 * v 1 = lam * v 1 := by
    intro lam hlam
    by_cases h01 : A.1 0 1 ≠ 0
    · refine ⟨![A.1 0 1, lam - A.1 0 0], Or.inl h01, ?_, ?_⟩
      · simp; ring
      · simp; linear_combination -hlam
    · push Not at h01
      by_cases h10 : A.1 1 0 ≠ 0
      · refine ⟨![lam - A.1 1 1, A.1 1 0], Or.inr h10, ?_, ?_⟩
        · change A.1 0 0 * (lam - A.1 1 1) + A.1 0 1 * A.1 1 0 = lam * (lam - A.1 1 1)
          rw [h01] at hlam ⊢
          linear_combination -hlam
        · simp; ring
      · push Not at h10
        rw [h01, h10] at hlam
        have hfac2 : (lam - A.1 0 0) * (lam - A.1 1 1) = 0 := by linear_combination hlam
        rcases mul_eq_zero.mp hfac2 with h0 | h1
        · refine ⟨![1, 0], Or.inl one_ne_zero, ?_, ?_⟩
          · simp [h01]; linear_combination -h0
          · simp [h10]
        · refine ⟨![0, 1], Or.inr one_ne_zero, ?_, ?_⟩
          · simp [h01]
          · simp [h10]; linear_combination -h1
  have hlam₁ : lam₁ ^ 2 - (A.1 0 0 + A.1 1 1) * lam₁ +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) = 0 := by
    rw [← hsum, ← hprod]; ring
  have hlam₂ : lam₂ ^ 2 - (A.1 0 0 + A.1 1 1) * lam₂ +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) = 0 := by
    rw [← hsum, ← hprod]; ring
  rcases heig lam₁ hlam₁ with ⟨v₁, hv₁, h10, h11⟩
  rcases heig lam₂ hlam₂ with ⟨v₂, hv₂, h20, h21⟩
  have hdetP : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 := by
    intro h0
    by_cases h : v₁ 0 ≠ 0
    · have hrel : v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1 := by
        field_simp [h]; linear_combination h0
      have heq0 : lam₂ * v₂ 0 = lam₁ * v₂ 0 := by
        calc lam₂ * v₂ 0 = A.1 0 0 * v₂ 0 + A.1 0 1 * v₂ 1 := h20.symm
          _ = (v₂ 0 / v₁ 0) * (A.1 0 0 * v₁ 0 + A.1 0 1 * v₁ 1) := by rw [hrel]; field_simp [h]
          _ = (v₂ 0 / v₁ 0) * (lam₁ * v₁ 0) := by rw [h10]
          _ = lam₁ * v₂ 0 := by field_simp [h]
      have heq1 : lam₂ * v₂ 1 = lam₁ * v₂ 1 := by
        calc lam₂ * v₂ 1 = A.1 1 0 * v₂ 0 + A.1 1 1 * v₂ 1 := h21.symm
          _ = (v₂ 0 / v₁ 0) * (A.1 1 0 * v₁ 0 + A.1 1 1 * v₁ 1) := by rw [hrel]; field_simp [h]
          _ = (v₂ 0 / v₁ 0) * (lam₁ * v₁ 1) := by rw [h11]
          _ = lam₁ * v₂ 1 := by rw [hrel]; ring
      rcases hv₂ with hv20 | hv21
      · exact hne (mul_right_cancel₀ hv20 heq0).symm
      · exact hne (mul_right_cancel₀ hv21 heq1).symm
    · push Not at h
      have hv11 : v₁ 1 ≠ 0 := hv₁.resolve_left (by simp [h])
      have hv20 : v₂ 0 = 0 := by
        rw [h, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hv11
      have hv21 : v₂ 1 ≠ 0 := hv₂.resolve_left (by simp [hv20])
      have hA11 : A.1 1 1 = lam₁ := by
        rw [h, mul_zero, zero_add] at h11
        exact mul_right_cancel₀ hv11 h11
      rw [hv20, mul_zero, zero_add, hA11] at h21
      exact hne (mul_right_cancel₀ hv21 h21.symm).symm
  let P : GL₂ F := mkGL (v₁ 0) (v₂ 0) (v₁ 1) (v₂ 1) hdetP
  refine ⟨P, ?_⟩
  have hAP : A.1 * P.1 = P.1 * !![lam₁, 0; 0, lam₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h10
    · linear_combination h20
    · linear_combination h11
    · linear_combination h21
  calc (P⁻¹ * A * P).1 = P.inv * (A.1 * P.1) := by simp [Matrix.mul_assoc]
    _ = P.inv * (P.1 * !![lam₁, 0; 0, lam₂]) := by rw [hAP]
    _ = (P.inv * P.1) * !![lam₁, 0; 0, lam₂] := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * !![lam₁, 0; 0, lam₂] := by rw [P.inv_val]
    _ = !![lam₁, 0; 0, lam₂] := Matrix.one_mul _

-- Unipotent element in PGL₂ F has order dividing p = ringChar F
lemma pow_char_eq_one_of_repeated_root {F : Type*} [Field F] [Finite F] (A : GL₂ F)
    (lam : F) (hsum : lam + lam = A.1 0 0 + A.1 1 1)
    (hprod : lam * lam = A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) :
    (mkPGL A) ^ (ringChar F) = 1 := by
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hd := det_ne_zero_of_GL A
    rw [← hprod, h0, mul_zero] at hd
    exact hd rfl
  let N : Matrix (Fin 2) (Fin 2) F := lam⁻¹ • A.1 - 1
  have hN2 : N * N = 0 := by
    have hch := cayley_hamilton_two A.1
    rw [← hsum, ← hprod] at hch
    ext i j
    have hij := congrFun (congrFun hch i) j
    simp only [N, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    field_simp [hlam_ne]
    linear_combination hij
  have hA : A.1 = lam • (1 + N) := by
    ext i j
    simp only [N, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hlam_ne]
    ring
  have hpow : (A ^ (ringChar F)).1 = (lam ^ (ringChar F)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : (A ^ (ringChar F)).1 = A.1 ^ (ringChar F) := rfl
    rw [h1, hA, smul_pow, one_add_pow_of_sq_zero N hN2 (ringChar F), CharP.cast_eq_zero,
      zero_smul, add_zero]
  rw [← map_pow, mkPGL_eq_one_iff]
  exact ⟨lam ^ ringChar F, pow_ne_zero _ hlam_ne, hpow⟩

-- Companion matrix conjugation when char poly has no root in F
lemma exists_conj_companion {F : Type*} [Field F] (A : GL₂ F)
    (hno : ∀ lam : F, lam ^ 2 - (A.1 0 0 + A.1 1 1) * lam +
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) ≠ 0) :
    let t := A.1 0 0 + A.1 1 1
    let d := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0
    ∃ P : GL₂ F, (P⁻¹ * A * P).1 = !![0, -d; 1, t] := by
  intro t d
  have h10 : A.1 1 0 ≠ 0 := by
    intro h0
    apply hno (A.1 0 0)
    rw [h0]
    ring
  have hdetP : 1 * A.1 1 0 - A.1 0 0 * 0 ≠ 0 := by simpa using h10
  let P : GL₂ F := mkGL 1 (A.1 0 0) 0 (A.1 1 0) hdetP
  refine ⟨P, ?_⟩
  have hAP : A.1 * P.1 = P.1 * !![0, -d; 1, t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, t, d, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  calc (P⁻¹ * A * P).1 = P.inv * (A.1 * P.1) := by simp [Matrix.mul_assoc]
    _ = P.inv * (P.1 * !![0, -d; 1, t]) := by rw [hAP]
    _ = (P.inv * P.1) * !![0, -d; 1, t] := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * !![0, -d; 1, t] := by rw [P.inv_val]
    _ = !![0, -d; 1, t] := Matrix.one_mul _

-- Quadratic with no root in F still has no root in K when |K| = |F|^3
lemma no_root_in_cubic_ext {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (i : F →+* K) (hK : Nat.card K = Nat.card F ^ 3) {t d : F}
    (hno : ∀ lam : F, lam ^ 2 - t * lam + d ≠ 0) :
    ∀ lam : K, lam ^ 2 - i t * lam + i d ≠ 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  intro lam hlam
  let E : Subfield K :=
    { carrier := { z : K | ∃ x y : F, z = i x + i y * lam }
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ * x₂ - d * y₁ * y₂, x₁ * y₂ + y₁ * x₂ + t * y₁ * y₂, ?_⟩
        have hlam2 : lam ^ 2 = i t * lam - i d := by linear_combination hlam
        simp only [map_sub, map_add, map_mul]
        linear_combination (i y₁ * i y₂) * hlam2
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
        simp only [map_add]; ring
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, y, rfl⟩
        refine ⟨-x, -y, ?_⟩
        simp only [map_neg]; ring
      inv_mem' := by
        rintro _ ⟨x, y, rfl⟩
        by_cases hxy : x = 0 ∧ y = 0
        · rw [hxy.1, hxy.2]; simp; exact ⟨0, 0, by simp⟩
        · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
          have hΔ : x ^ 2 + t * x * y + d * y ^ 2 ≠ 0 := quad_form_ne_zero hno hxy'
          let Δ := x ^ 2 + t * x * y + d * y ^ 2
          refine ⟨(x + t * y) / Δ, -y / Δ, ?_⟩
          have hiΔ : i Δ ≠ 0 := (map_ne_zero_iff i i.injective).mpr hΔ
          have hprod : (i x + i y * lam) * (i ((x + t * y) / Δ) + i (-y / Δ) * lam) = 1 := by
            have hlam2 : lam ^ 2 = i t * lam - i d := by linear_combination hlam
            simp only [map_div₀, map_add, map_mul, map_neg]
            field_simp [hiΔ]
            simp only [Δ, map_add, map_mul, map_pow]
            linear_combination -(i y * i y) * hlam2
          have hne0 : i x + i y * lam ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
          exact inv_eq_of_mul_eq_one_right hprod }
  have hinj : Function.Injective (fun p : F × F => (⟨i p.1 + i p.2 * lam, ⟨p.1, p.2, rfl⟩⟩ : E)) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hval : i x₁ + i y₁ * lam = i x₂ + i y₂ * lam := congrArg Subtype.val h
    by_cases hy : y₁ = y₂
    · subst hy
      have hx : i x₁ = i x₂ := by linear_combination hval
      exact Prod.ext (i.injective hx) rfl
    · exfalso
      have hne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hy
      have hine : i y₁ - i y₂ ≠ 0 := by
        rw [← map_sub]
        exact (map_ne_zero_iff i i.injective).mpr hne
      have hlam_eq : lam = i ((x₂ - x₁) / (y₁ - y₂)) := by
        rw [map_div₀, map_sub, map_sub]
        field_simp [hine]
        linear_combination hval
      apply hno ((x₂ - x₁) / (y₁ - y₂))
      apply i.injective
      simp only [map_add, map_sub, map_mul, map_pow, map_zero]
      rw [← hlam_eq]
      exact hlam
  have hsurj : Function.Surjective (fun p : F × F => (⟨i p.1 + i p.2 * lam, ⟨p.1, p.2, rfl⟩⟩ : E)) := by
    rintro ⟨_, x, y, rfl⟩
    exact ⟨(x, y), rfl⟩
  have hcardE : Fintype.card E = Fintype.card F ^ 2 := by
    rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_prod, sq]
  have hcardK : Fintype.card K = Fintype.card E ^ Module.finrank E K :=
    Module.card_eq_pow_finrank (K := E) (V := K)
  rw [hcardE, ← pow_mul] at hcardK
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hK
  rw [hK] at hcardK
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hexp : 3 = 2 * Module.finrank E K := Nat.pow_right_injective h1 hcardK
  omega

-- Case 1: L cyclic of order q₀ - 1
noncomputable def diagSubgroup {F K : Type*} [Field F] [Field K] (i : F →+* K) :
    Subgroup (PGL₂ K) where
  carrier := { x : PGL₂ K | ∃ (a : F) (ha : a ≠ 0),
    x = mkPGL (mkGL (i a) 0 0 1 (by simpa [map_ne_zero_iff i i.injective] using ha)) }
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [← map_mul, mkPGL_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    ext r s
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  one_mem' := ⟨1, one_ne_zero, by
    rw [eq_comm, mkPGL_eq_one_iff]
    exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [← map_inv, mkPGL_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    have hia : i a ≠ 0 := (map_ne_zero_iff i i.injective).mpr ha
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [mkGL] <;> field_simp [hia]

lemma card_diagSubgroup {F K : Type*} [Field F] [Field K] [Finite F] (i : F →+* K) :
    Nat.card (diagSubgroup i) = Nat.card F - 1 := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have e : Fˣ ≃ diagSubgroup i :=
    Equiv.ofBijective
      (fun a => ⟨mkPGL (mkGL (i a.1) 0 0 1 (by simpa [map_ne_zero_iff i i.injective] using a.ne_zero)),
        ⟨a.1, a.ne_zero, rfl⟩⟩)
      ⟨fun a₁ a₂ h => by
        have heq := congrArg Subtype.val h
        rw [mkPGL_eq_iff] at heq
        rcases heq with ⟨c, _, hM⟩
        have h11 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 1
        have h00 : i a₂.1 = c * i a₁.1 := by simpa using congrFun (congrFun hM 0) 0
        rw [← h11, one_mul] at h00
        exact Units.ext (i.injective h00.symm),
       fun ⟨_, a, ha, rfl⟩ => ⟨Units.mk0 a ha, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

noncomputable def monomialSubgroup (K : Type*) [Field K] : Subgroup (PGL₂ K) where
  carrier := { x : PGL₂ K | ∃ (u : K) (hu : u ≠ 0),
    x = mkPGL (mkGL u 0 0 1 (by simpa using hu)) ∨
    x = mkPGL (mkGL 0 u 1 0 (by simpa using hu)) }
  mul_mem' := by
    rintro _ _ ⟨u, hu, hx | hx⟩ ⟨v, hv, hy | hy⟩
    · refine ⟨u * v, mul_ne_zero hu hv, Or.inl ?_⟩
      rw [hx, hy, ← map_mul, mkPGL_eq_iff]
      exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩
    · refine ⟨u * v, mul_ne_zero hu hv, Or.inr ?_⟩
      rw [hx, hy, ← map_mul, mkPGL_eq_iff]
      exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩
    · refine ⟨u / v, div_ne_zero hu hv, Or.inr ?_⟩
      rw [hx, hy, ← map_mul, mkPGL_eq_iff]
      refine ⟨v⁻¹, inv_ne_zero hv, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp <;> field_simp [hv]
    · refine ⟨u / v, div_ne_zero hu hv, Or.inl ?_⟩
      rw [hx, hy, ← map_mul, mkPGL_eq_iff]
      refine ⟨v⁻¹, inv_ne_zero hv, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp <;> field_simp [hv]
  one_mem' := ⟨1, one_ne_zero, Or.inl (by
    rw [eq_comm, mkPGL_eq_one_iff]
    exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩)⟩
  inv_mem' := by
    rintro _ ⟨u, hu, hx | hx⟩
    · refine ⟨u⁻¹, inv_ne_zero hu, Or.inl ?_⟩
      rw [hx, ← map_inv, mkPGL_eq_iff]
      exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [mkGL]; field_simp [hu]⟩
    · refine ⟨u, hu, Or.inr ?_⟩
      rw [hx, ← map_inv, mkPGL_eq_iff]
      refine ⟨u, hu, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp [mkGL] <;> field_simp [hu]

lemma normalizer_diagSubgroup {F K : Type*} [Field F] [Field K] [Finite F]
    (i : F →+* K) (hF : 3 < Nat.card F) :
    Subgroup.normalizer ((diagSubgroup i : Subgroup (PGL₂ K)) : Set (PGL₂ K)) =
      monomialSubgroup K := by
  classical
  have : Fintype F := Fintype.ofFinite F
  ext x
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hx
    rcases mkPGL_surjective x with ⟨B, rfl⟩
    have hex_a : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
      have hlt : 2 < Fintype.card F := by rw [← Nat.card_eq_fintype_card]; omega
      have hcard2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [Finset.card_univ]; omega : ({0, 1} : Finset F).card < Finset.univ.card)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.2.1, ha.2.2⟩
    rcases hex_a with ⟨a, ha0, ha1⟩
    let Da : GL₂ K := mkGL (i a) 0 0 1 (by simpa [map_ne_zero_iff i i.injective] using ha0)
    have hDa : mkPGL Da ∈ diagSubgroup i := ⟨a, ha0, rfl⟩
    have hconj := (hx (mkPGL Da)).mp hDa
    rcases hconj with ⟨b, hb0, hb⟩
    rw [← map_mul, ← map_inv, ← map_mul, mkPGL_eq_iff] at hb
    rcases hb with ⟨c, hc0, hM⟩
    have hmul : (mkGL (i b) 0 0 1 (by simpa [map_ne_zero_iff i i.injective] using hb0) : GL₂ K).1 * B.1 =
        c • (B.1 * Da.1) := by
      have h1 := congrArg (fun M => M * B.1) hM
      simpa [Matrix.mul_assoc, Matrix.smul_mul] using h1
    have h00 : i b * B.1 0 0 = c * (B.1 0 0 * i a) := by
      simpa [Da, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 0
    have h01 : i b * B.1 0 1 = c * B.1 0 1 := by
      simpa [Da, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 1
    have h10 : B.1 1 0 = c * (B.1 1 0 * i a) := by
      simpa [Da, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
    have h11 : B.1 1 1 = c * B.1 1 1 := by
      simpa [Da, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 1
    have hia1 : i a ≠ 1 := by
      intro h1; exact ha1 (i.injective (h1.trans (map_one i).symm))
    have hdetB := det_ne_zero_of_GL B
    by_cases hp : B.1 0 0 ≠ 0
    · have hib : i b = c * i a := by
        apply mul_right_cancel₀ hp
        linear_combination h00
      have hr : B.1 0 1 = 0 := by
        rw [hib] at h01
        have : c * (i a - 1) * B.1 0 1 = 0 := by linear_combination h01
        have hc1 : c * (i a - 1) ≠ 0 := mul_ne_zero hc0 (sub_ne_zero.mpr hia1)
        exact (mul_eq_zero.mp this).resolve_left hc1
      have hw : B.1 1 1 ≠ 0 := by
        intro hw0; rw [hr, hw0] at hdetB; simp at hdetB
      have hc1 : c = 1 := by
        apply mul_right_cancel₀ hw
        linear_combination -h11
      have hs : B.1 1 0 = 0 := by
        rw [hc1, one_mul] at h10
        have : B.1 1 0 * (i a - 1) = 0 := by linear_combination -h10
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hia1)
      refine ⟨B.1 0 0 / B.1 1 1, div_ne_zero hp hw, Or.inl ?_⟩
      rw [eq_comm, mkPGL_eq_iff]
      refine ⟨B.1 1 1, hw, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp [hr, hs]
      field_simp [hw]
    · push Not at hp
      have hrs : B.1 0 1 ≠ 0 ∧ B.1 1 0 ≠ 0 := by
        rw [hp, zero_mul, zero_sub, neg_ne_zero] at hdetB
        exact mul_ne_zero_iff.mp hdetB
      have hc_ia : c * i a = 1 := by
        apply mul_right_cancel₀ hrs.2
        linear_combination -h10
      have hc_ne1 : c ≠ 1 := by
        intro hc1; rw [hc1, one_mul] at hc_ia; exact hia1 hc_ia
      have hw : B.1 1 1 = 0 := by
        have : (c - 1) * B.1 1 1 = 0 := by linear_combination -h11
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc_ne1)
      refine ⟨B.1 0 1 / B.1 1 0, div_ne_zero hrs.1 hrs.2, Or.inr ?_⟩
      rw [eq_comm, mkPGL_eq_iff]
      refine ⟨B.1 1 0, hrs.2, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp [hp, hw]
      field_simp [hrs.2]
  · intro hx y
    have hconj_mem : ∀ z ∈ monomialSubgroup K, ∀ w ∈ diagSubgroup i, z * w * z⁻¹ ∈ diagSubgroup i := by
      rintro _ ⟨u, hu, rfl | rfl⟩ _ ⟨a, ha, rfl⟩
      · refine ⟨a, ha, ?_⟩
        rw [← map_mul, ← map_inv, ← map_mul, mkPGL_eq_iff]
        refine ⟨1, one_ne_zero, ?_⟩
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [mkGL] <;> field_simp [hu]
      · refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        rw [← map_mul, ← map_inv, ← map_mul, mkPGL_eq_iff]
        have hia : i a ≠ 0 := (map_ne_zero_iff i i.injective).mpr ha
        refine ⟨(i a)⁻¹, inv_ne_zero hia, ?_⟩
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [mkGL] <;> field_simp [hu, hia]
    constructor
    · intro hy; exact hconj_mem x hx y hy
    · intro hy
      have h1 := hconj_mem x⁻¹ ((monomialSubgroup K).inv_mem hx) (x * y * x⁻¹) hy
      simpa [mul_assoc] using h1

lemma card_monomialSubgroup (K : Type*) [Field K] [Finite K] :
    Nat.card (monomialSubgroup K) = 2 * (Nat.card K - 1) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have e : (Kˣ ⊕ Kˣ) ≃ monomialSubgroup K :=
    Equiv.ofBijective
      (fun s => match s with
        | Sum.inl u => ⟨mkPGL (mkGL u.1 0 0 1 (by simp [u.ne_zero])), ⟨u.1, u.ne_zero, Or.inl rfl⟩⟩
        | Sum.inr u => ⟨mkPGL (mkGL 0 u.1 1 0 (by simp [u.ne_zero])), ⟨u.1, u.ne_zero, Or.inr rfl⟩⟩)
      ⟨fun s₁ s₂ h => by
        have heq := congrArg Subtype.val h
        cases s₁ with
        | inl u₁ =>
          cases s₂ with
          | inl u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, _, hM⟩
            have h11 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 1
            have h00 : u₂.1 = c * u₁.1 := by simpa using congrFun (congrFun hM 0) 0
            rw [← h11, one_mul] at h00
            exact congrArg Sum.inl (Units.ext h00.symm)
          | inr u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, hc, hM⟩
            have h11 : (0 : K) = c := by simpa using congrFun (congrFun hM 1) 1
            exact absurd h11.symm hc
        | inr u₁ =>
          cases s₂ with
          | inl u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, _, hM⟩
            have h11 : (1 : K) = 0 := by simpa using congrFun (congrFun hM 1) 1
            exact absurd h11 one_ne_zero
          | inr u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, _, hM⟩
            have h10 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 0
            have h01 : u₂.1 = c * u₁.1 := by simpa using congrFun (congrFun hM 0) 1
            rw [← h10, one_mul] at h01
            exact congrArg Sum.inr (Units.ext h01.symm),
       fun ⟨_, u, hu, h⟩ =>
        h.elim (fun h1 => ⟨Sum.inl (Units.mk0 u hu), Subtype.ext h1.symm⟩)
               (fun h2 => ⟨Sum.inr (Units.mk0 u hu), Subtype.ext h2.symm⟩)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_units,
    Nat.card_eq_fintype_card, two_mul]

lemma card_monomialSubgroup_inf {F K : Type*} [Field F] [Field K] [Finite F] (i : F →+* K) :
    Nat.card ((monomialSubgroup K).subgroupOf (subfieldPGL₂ i)) = 2 * (Nat.card F - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [card_subgroupOf_eq_inf]
  have e : (Fˣ ⊕ Fˣ) ≃ (monomialSubgroup K ⊓ subfieldPGL₂ i : Subgroup (PGL₂ K)) :=
    Equiv.ofBijective
      (fun s => match s with
        | Sum.inl u =>
          ⟨mkPGL (mkGL (i u.1) 0 0 1 (by simp [map_ne_zero_iff i i.injective, u.ne_zero])),
            ⟨⟨i u.1, (map_ne_zero_iff i i.injective).mpr u.ne_zero, Or.inl rfl⟩,
             by rw [← mapPGL_range]; refine ⟨mkPGL (mkGL u.1 0 0 1 (by simp [u.ne_zero])), ?_⟩
                rw [mapPGL_mkPGL, mkPGL_eq_iff]
                exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.GeneralLinearGroup.map]⟩⟩⟩
        | Sum.inr u =>
          ⟨mkPGL (mkGL 0 (i u.1) 1 0 (by simp [u.ne_zero])),
            ⟨⟨i u.1, (map_ne_zero_iff i i.injective).mpr u.ne_zero, Or.inr rfl⟩,
             by rw [← mapPGL_range]; refine ⟨mkPGL (mkGL 0 u.1 1 0 (by simp [u.ne_zero])), ?_⟩
                rw [mapPGL_mkPGL, mkPGL_eq_iff]
                exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.GeneralLinearGroup.map]⟩⟩⟩)
      ⟨fun s₁ s₂ h => by
        have heq := congrArg Subtype.val h
        cases s₁ with
        | inl u₁ =>
          cases s₂ with
          | inl u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, _, hM⟩
            have h11 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 1
            have h00 : i u₂.1 = c * i u₁.1 := by simpa using congrFun (congrFun hM 0) 0
            rw [← h11, one_mul] at h00
            exact congrArg Sum.inl (Units.ext (i.injective h00.symm))
          | inr u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, hc, hM⟩
            have h11 : (0 : K) = c := by simpa using congrFun (congrFun hM 1) 1
            exact absurd h11.symm hc
        | inr u₁ =>
          cases s₂ with
          | inl u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, _, hM⟩
            have h11 : (1 : K) = 0 := by simpa using congrFun (congrFun hM 1) 1
            exact absurd h11 one_ne_zero
          | inr u₂ =>
            rw [mkPGL_eq_iff] at heq; rcases heq with ⟨c, _, hM⟩
            have h10 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 0
            have h01 : i u₂.1 = c * i u₁.1 := by simpa using congrFun (congrFun hM 0) 1
            rw [← h10, one_mul] at h01
            exact congrArg Sum.inr (Units.ext (i.injective h01.symm)),
       fun x => by
        have hxH : x.1 ∈ (mapPGL i).range := (SetLike.ext_iff.mp (mapPGL_range i) x.1).mpr x.2.2
        rcases hxH with ⟨y₀, hy₀⟩
        rcases mkPGL_surjective y₀ with ⟨B, rfl⟩
        rcases x.2.1 with ⟨u, hu, hx1 | hx2⟩
        · rw [hx1, mapPGL_mkPGL, mkPGL_eq_iff] at hy₀
          rcases hy₀ with ⟨c, _, hM⟩
          have h11 : (1 : K) = c * i (B.1 1 1) := by simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hM 1) 1
          have h00 : u = c * i (B.1 0 0) := by simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hM 0) 0
          have hB11 : B.1 1 1 ≠ 0 := by
            intro h0; rw [h0, map_zero, mul_zero] at h11; exact one_ne_zero h11
          have hB00 : B.1 0 0 ≠ 0 := by
            intro h0; rw [h0, map_zero, mul_zero] at h00; exact hu h00
          have hu_eq : u = i (B.1 0 0 / B.1 1 1) := by
            rw [map_div₀]
            have hne : i (B.1 1 1) ≠ 0 := (map_ne_zero_iff i i.injective).mpr hB11
            have hc_eq : c = (i (B.1 1 1))⁻¹ := by field_simp [hne]; linear_combination -h11
            rw [h00, hc_eq, div_eq_inv_mul]
          refine ⟨Sum.inl (Units.mk0 (B.1 0 0 / B.1 1 1) (div_ne_zero hB00 hB11)), Subtype.ext ?_⟩
          dsimp
          rw [hx1, mkPGL_eq_iff]
          exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [hu_eq]⟩
        · rw [hx2, mapPGL_mkPGL, mkPGL_eq_iff] at hy₀
          rcases hy₀ with ⟨c, _, hM⟩
          have h10 : (1 : K) = c * i (B.1 1 0) := by simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hM 1) 0
          have h01 : u = c * i (B.1 0 1) := by simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hM 0) 1
          have hB10 : B.1 1 0 ≠ 0 := by
            intro h0; rw [h0, map_zero, mul_zero] at h10; exact one_ne_zero h10
          have hB01 : B.1 0 1 ≠ 0 := by
            intro h0; rw [h0, map_zero, mul_zero] at h01; exact hu h01
          have hu_eq : u = i (B.1 0 1 / B.1 1 0) := by
            rw [map_div₀]
            have hne : i (B.1 1 0) ≠ 0 := (map_ne_zero_iff i i.injective).mpr hB10
            have hc_eq : c = (i (B.1 1 0))⁻¹ := by field_simp [hne]; linear_combination -h10
            rw [h01, hc_eq, div_eq_inv_mul]
          refine ⟨Sum.inr (Units.mk0 (B.1 0 1 / B.1 1 0) (div_ne_zero hB01 hB10)), Subtype.ext ?_⟩
          dsimp
          rw [hx2, mkPGL_eq_iff]
          exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [hu_eq]⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_units,
    Nat.card_eq_fintype_card, two_mul]

lemma case_split_torus {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (i : F →+* K) (hF : 3 < Nat.card F) (hK : Nat.card K = Nat.card F ^ 3)
    (L : Subgroup (PGL₂ K)) (hLH : L ≤ subfieldPGL₂ i)
    (hcyc : IsCyclic L) (hcardL : Nat.card L = Nat.card F - 1) :
    let H := subfieldPGL₂ i
    let N := Subgroup.normalizer (L : Set (PGL₂ K))
    Nat.card N / Nat.card (N.subgroupOf H) - 1 = L.relIndex H := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  let H := subfieldPGL₂ i
  let L₀ : Subgroup (PGL₂ F) := L.comap (mapPGL i)
  have eL : L₀ ≃* L :=
    MulEquiv.ofBijective
      ({ toFun := fun x => ⟨mapPGL i x.1, x.2⟩
         map_one' := Subtype.ext (map_one (mapPGL i))
         map_mul' := fun a b => Subtype.ext (map_mul (mapPGL i) a.1 b.1) } : L₀ →* L)
      ⟨fun a b h => Subtype.ext (mapPGL_injective i (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ => by
         have hxH : x ∈ (mapPGL i).range := by rw [mapPGL_range]; exact hLH hx
         rcases hxH with ⟨y, rfl⟩
         exact ⟨⟨y, hx⟩, rfl⟩⟩
  have hcardL₀ : Nat.card L₀ = Nat.card F - 1 := by
    rw [Nat.card_congr eL.toEquiv, hcardL]
  have hcyc₀ : IsCyclic L₀ := isCyclic_of_surjective eL.symm.toMonoidHom eL.symm.surjective
  obtain ⟨⟨g₀, hg₀L⟩, hg₀gen⟩ := hcyc₀.exists_generator
  have hord : orderOf g₀ = Nat.card F - 1 := by
    have h1 : orderOf (⟨g₀, hg₀L⟩ : L₀) = Nat.card L₀ := orderOf_eq_card_of_forall_mem_zpowers hg₀gen
    rw [Subgroup.orderOf_mk] at h1
    rw [h1, hcardL₀]
  rcases mkPGL_surjective g₀ with ⟨A, rfl⟩
  let t := A.1 0 0 + A.1 1 1
  let d := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0
  have hex_root : ∃ lam : F, lam ^ 2 - t * lam + d = 0 := by
    by_contra hno
    push Not at hno
    have hmem : mkPGL A ∈ (centralizerGL A hno).map mkPGL :=
      ⟨A, ⟨0, 1, by simp⟩, rfl⟩
    have hdvd : orderOf (mkPGL A) ∣ Nat.card ((centralizerGL A hno).map mkPGL) := by
      have h1 := orderOf_dvd_natCard (⟨mkPGL A, hmem⟩ : (centralizerGL A hno).map mkPGL)
      rwa [Subgroup.orderOf_mk] at h1
    rw [hord, card_centralizerPGL A hno] at hdvd
    have hdvd2 : Nat.card F - 1 ∣ 2 := by
      have h2 : Nat.card F + 1 = (Nat.card F - 1) + 2 := by omega
      rw [h2] at hdvd
      exact (Nat.dvd_add_right (dvd_refl _)).mp hdvd
    have hle : Nat.card F - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  rcases hex_root with ⟨lam₁, hlam₁⟩
  let lam₂ := t - lam₁
  have hsum : lam₁ + lam₂ = t := by simp [lam₂]
  have hprod : lam₁ * lam₂ = d := by simp [lam₂]; linear_combination -hlam₁
  have hne : lam₁ ≠ lam₂ := by
    intro heq
    rw [← heq] at hsum hprod
    have hpow := pow_char_eq_one_of_repeated_root A lam₁ hsum hprod
    have hdvd : orderOf (mkPGL A) ∣ ringChar F := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    obtain ⟨n, hp, hcardF⟩ := FiniteField.card F (ringChar F)
    have hp_dvd : ringChar F ∣ Nat.card F := by
      rw [Nat.card_eq_fintype_card, hcardF]
      exact dvd_pow_self _ (PNat.ne_zero n)
    have hdvdF : Nat.card F - 1 ∣ Nat.card F := dvd_trans hdvd hp_dvd
    have hdvd1 : Nat.card F - 1 ∣ 1 := by
      have h2 : Nat.card F = (Nat.card F - 1) + 1 := by omega
      rw [h2] at hdvdF
      exact (Nat.dvd_add_right (dvd_refl _)).mp hdvdF
    have hle : Nat.card F - 1 ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  obtain ⟨P, hPAP⟩ := exists_conj_diag_of_distinct_roots A lam₁ lam₂ hne hsum hprod
  let h : PGL₂ K := mapPGL i (mkPGL P⁻¹)
  have hhH : h ∈ H := by dsimp only [H]; rw [← mapPGL_range]; exact ⟨mkPGL P⁻¹, rfl⟩
  let L' := L.map (MulAut.conj h).toMonoidHom
  have hinv := conj_invariance H L hLH h hhH
  dsimp only
  rw [← hinv.1, ← hinv.2.1, ← hinv.2.2]
  change Nat.card (Subgroup.normalizer (L' : Set (PGL₂ K))) /
      Nat.card ((Subgroup.normalizer (L' : Set (PGL₂ K))).subgroupOf H) - 1 = L'.relIndex H
  have hL'leTF : L' ≤ diagSubgroup i := by
    rintro x ⟨y, hyL, rfl⟩
    have hyH : y ∈ (mapPGL i).range := by rw [mapPGL_range]; exact hLH hyL
    rcases hyH with ⟨y₀, rfl⟩
    obtain ⟨k, hk⟩ := hg₀gen ⟨y₀, hyL⟩
    have hy₀ : y₀ = (mkPGL A) ^ k := (congrArg Subtype.val hk).symm
    have hconj_gen : h * mapPGL i (mkPGL A) * h⁻¹ ∈ diagSubgroup i := by
      have hlam₂_ne : lam₂ ≠ 0 := by
        intro h0
        have hd : d ≠ 0 := det_ne_zero_of_GL A
        rw [← hprod, h0, mul_zero] at hd; exact hd rfl
      have hlam₁_ne : lam₁ ≠ 0 := by
        intro h0
        have hd : d ≠ 0 := det_ne_zero_of_GL A
        rw [← hprod, h0, zero_mul] at hd; exact hd rfl
      refine ⟨lam₁ / lam₂, div_ne_zero hlam₁_ne hlam₂_ne, ?_⟩
      have hmap : (Matrix.GeneralLinearGroup.map i (P⁻¹ * A * P)).1 = !![i lam₁, 0; 0, i lam₂] := by
        change (P⁻¹ * A * P).1.map i = _
        rw [hPAP]
        ext r s; fin_cases r <;> fin_cases s <;> simp
      have hconj_eq : h * mapPGL i (mkPGL A) * h⁻¹ = mkPGL (Matrix.GeneralLinearGroup.map i (P⁻¹ * A * P)) := by
        simp [h, map_mul, map_inv]
      rw [hconj_eq, mkPGL_eq_iff]
      refine ⟨(i lam₂)⁻¹, inv_ne_zero ((map_ne_zero_iff i i.injective).mpr hlam₂_ne), ?_⟩
      rw [hmap]
      ext r s; fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv]
      · ring
      · exact (inv_mul_cancel₀ ((map_ne_zero_iff i i.injective).mpr hlam₂_ne)).symm
    have hconj_y : (MulAut.conj h) (mapPGL i y₀) = (h * mapPGL i (mkPGL A) * h⁻¹) ^ k := by
      rw [hy₀, map_zpow, map_zpow]
      rfl
    rw [MulEquiv.coe_toMonoidHom, hconj_y]
    exact (diagSubgroup i).zpow_mem hconj_gen k
  have hcardL' : Nat.card L' = Nat.card F - 1 :=
    (Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj h) L).symm.toEquiv).trans hcardL
  have hL'eqTF : L' = diagSubgroup i := by
    apply Subgroup.eq_of_le_of_card_ge hL'leTF
    rw [hcardL', card_diagSubgroup]
  have hTFleH : diagSubgroup i ≤ H := by
    rw [← hL'eqTF]
    rintro x ⟨a, haL, rfl⟩
    exact H.mul_mem (H.mul_mem hhH (hLH haL)) (H.inv_mem hhH)
  rw [hL'eqTF, normalizer_diagSubgroup i hF, card_monomialSubgroup, card_monomialSubgroup_inf,
    relIndex_eq_div (diagSubgroup i) H hTFleH, card_subfieldPGL₂, card_diagSubgroup, hK]
  set q := Nat.card F
  have hq3 : 2 * (q ^ 3 - 1) = 2 * (q - 1) * (q ^ 2 + q + 1) := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 3 q (by omega)]
    ring
  have hq2 : q * (q ^ 2 - 1) = (q - 1) * (q * (q + 1)) := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]
    ring
  rw [hq3, Nat.mul_div_cancel_left _ (by omega), hq2, Nat.mul_div_cancel_left _ (by omega),
    Nat.add_sub_cancel]
  ring

-- Case 2: L cyclic of order q₀ + 1
set_option maxHeartbeats 800000 in
lemma case_nonsplit_torus {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (i : F →+* K) (hF : 3 < Nat.card F) (hK : Nat.card K = Nat.card F ^ 3)
    (L : Subgroup (PGL₂ K)) (hLH : L ≤ subfieldPGL₂ i)
    (hcyc : IsCyclic L) (hcardL : Nat.card L = Nat.card F + 1) :
    let H := subfieldPGL₂ i
    let N := Subgroup.normalizer (L : Set (PGL₂ K))
    Nat.card N / Nat.card (N.subgroupOf H) - 1 = L.relIndex H := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  let H := subfieldPGL₂ i
  let L₀ : Subgroup (PGL₂ F) := L.comap (mapPGL i)
  have eL : L₀ ≃* L :=
    MulEquiv.ofBijective
      ({ toFun := fun x => ⟨mapPGL i x.1, x.2⟩
         map_one' := Subtype.ext (map_one (mapPGL i))
         map_mul' := fun a b => Subtype.ext (map_mul (mapPGL i) a.1 b.1) } : L₀ →* L)
      ⟨fun a b h => Subtype.ext (mapPGL_injective i (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ => by
         have hxH : x ∈ (mapPGL i).range := by rw [mapPGL_range]; exact hLH hx
         rcases hxH with ⟨y, rfl⟩
         exact ⟨⟨y, hx⟩, rfl⟩⟩
  have hcardL₀ : Nat.card L₀ = Nat.card F + 1 := by
    rw [Nat.card_congr eL.toEquiv, hcardL]
  have hcyc₀ : IsCyclic L₀ := isCyclic_of_surjective eL.symm.toMonoidHom eL.symm.surjective
  obtain ⟨⟨g₀, hg₀L⟩, hg₀gen⟩ := hcyc₀.exists_generator
  have hord : orderOf g₀ = Nat.card F + 1 := by
    have h1 : orderOf (⟨g₀, hg₀L⟩ : L₀) = Nat.card L₀ := orderOf_eq_card_of_forall_mem_zpowers hg₀gen
    rw [Subgroup.orderOf_mk] at h1
    rw [h1, hcardL₀]
  rcases mkPGL_surjective g₀ with ⟨A, rfl⟩
  let t := A.1 0 0 + A.1 1 1
  let d := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0
  have hd_ne : d ≠ 0 := det_ne_zero_of_GL A
  have hnoF : ∀ lam : F, lam ^ 2 - t * lam + d ≠ 0 := by
    intro lam₁ hlam₁
    let lam₂ := t - lam₁
    have hsum : lam₁ + lam₂ = t := by simp [lam₂]
    have hprod : lam₁ * lam₂ = d := by simp [lam₂]; linear_combination -hlam₁
    by_cases hne : lam₁ = lam₂
    · rw [← hne] at hsum hprod
      have hpow := pow_char_eq_one_of_repeated_root A lam₁ hsum hprod
      have hdvd : orderOf (mkPGL A) ∣ ringChar F := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdvd
      obtain ⟨n, hp, hcardF⟩ := FiniteField.card F (ringChar F)
      have hp_dvd : ringChar F ∣ Nat.card F := by
        rw [Nat.card_eq_fintype_card, hcardF]
        exact dvd_pow_self _ (PNat.ne_zero n)
      have hdvdF : Nat.card F + 1 ∣ Nat.card F := dvd_trans hdvd hp_dvd
      have hle : Nat.card F + 1 ≤ Nat.card F := Nat.le_of_dvd (by omega) hdvdF
      omega
    · obtain ⟨P, hPAP⟩ := exists_conj_diag_of_distinct_roots A lam₁ lam₂ hne hsum hprod
      have hlam₁_ne : lam₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact hd_ne hprod.symm
      have hlam₂_ne : lam₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact hd_ne hprod.symm
      have hpow1 : (P⁻¹ * A * P) ^ (Nat.card F - 1) = 1 := by
        apply Units.ext
        have h1 : ((P⁻¹ * A * P) ^ (Nat.card F - 1)).1 = (P⁻¹ * A * P).1 ^ (Nat.card F - 1) := rfl
        rw [h1, hPAP]
        have hdiag_pow : ∀ n : ℕ, (!![lam₁, 0; 0, lam₂] : Matrix (Fin 2) (Fin 2) F) ^ n =
            !![lam₁ ^ n, 0; 0, lam₂ ^ n] := by
          intro n; induction n with
          | zero => ext r s; fin_cases r <;> fin_cases s <;> simp
          | succ k ih =>
            rw [pow_succ, ih]
            ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        rw [hdiag_pow]
        have hfl1 : lam₁ ^ (Nat.card F - 1) = 1 := by
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one lam₁ hlam₁_ne
        have hfl2 : lam₂ ^ (Nat.card F - 1) = 1 := by
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one lam₂ hlam₂_ne
        rw [hfl1, hfl2]
        ext r s; fin_cases r <;> fin_cases s <;> simp
      have hApow : A ^ (Nat.card F - 1) = 1 := by
        have hconj : P⁻¹ * A ^ (Nat.card F - 1) * P = 1 := by
          have h1 : (P⁻¹ * A * P⁻¹⁻¹) ^ (Nat.card F - 1) = P⁻¹ * A ^ (Nat.card F - 1) * P⁻¹⁻¹ :=
            conj_pow
          rw [inv_inv] at h1
          exact h1.symm.trans hpow1
        calc A ^ (Nat.card F - 1) = P * (P⁻¹ * A ^ (Nat.card F - 1) * P) * P⁻¹ := by group
          _ = P * 1 * P⁻¹ := by rw [hconj]
          _ = 1 := by group
      have hmkpow : (mkPGL A) ^ (Nat.card F - 1) = 1 := by rw [← map_pow, hApow, map_one]
      have hdvd : orderOf (mkPGL A) ∣ Nat.card F - 1 := orderOf_dvd_of_pow_eq_one hmkpow
      rw [hord] at hdvd
      have hle : Nat.card F + 1 ≤ Nat.card F - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
  -- Conjugate A to its companion matrix A₀ = !![0, -d; 1, t]
  obtain ⟨P, hPAP⟩ := exists_conj_companion A hnoF
  let h : PGL₂ K := mapPGL i (mkPGL P⁻¹)
  have hhH : h ∈ H := by dsimp only [H]; rw [← mapPGL_range]; exact ⟨mkPGL P⁻¹, rfl⟩
  let L' := L.map (MulAut.conj h).toMonoidHom
  have hinv := conj_invariance H L hLH h hhH
  dsimp only
  rw [← hinv.1, ← hinv.2.1, ← hinv.2.2]
  change Nat.card (Subgroup.normalizer (L' : Set (PGL₂ K))) /
      Nat.card ((Subgroup.normalizer (L' : Set (PGL₂ K))).subgroupOf H) - 1 = L'.relIndex H
  have hL'H : L' ≤ H := by
    rintro x ⟨a, haL, rfl⟩
    exact H.mul_mem (H.mul_mem hhH (hLH haL)) (H.inv_mem hhH)
  let A₀ : GL₂ F := mkGL 0 (-d) 1 t (by simpa using hd_ne)
  let AK : GL₂ K := mkGL 0 (-i d) 1 (i t) (by simpa [map_ne_zero_iff i i.injective] using hd_ne)
  have hA₀_eq : P⁻¹ * A * P = A₀ := Units.ext hPAP
  have hAK_eq : Matrix.GeneralLinearGroup.map i A₀ = AK := by
    apply Units.ext
    ext r s; fin_cases r <;> fin_cases s <;> simp [A₀, AK, Matrix.GeneralLinearGroup.map]
  have hAK_conj : mkPGL AK = h * mapPGL i (mkPGL A) * h⁻¹ := by
    rw [← hAK_eq, ← mapPGL_mkPGL, ← hA₀_eq]
    simp [h]
  have hL'_eq : L' = Subgroup.zpowers (mkPGL AK) := by
    ext x
    constructor
    · rintro ⟨y, hyL, rfl⟩
      have hyH : y ∈ (mapPGL i).range := by rw [mapPGL_range]; exact hLH hyL
      rcases hyH with ⟨y₀, rfl⟩
      obtain ⟨k, hk⟩ := hg₀gen ⟨y₀, hyL⟩
      have hy₀ : y₀ = (mkPGL A) ^ k := (congrArg Subtype.val hk).symm
      refine ⟨k, ?_⟩
      change (mkPGL AK) ^ k = h * mapPGL i y₀ * h⁻¹
      rw [hy₀, hAK_conj, map_zpow, conj_zpow]
    · rintro ⟨k, rfl⟩
      refine ⟨(mapPGL i (mkPGL A)) ^ k, L.zpow_mem (by exact hg₀L) k, ?_⟩
      change h * (mapPGL i (mkPGL A)) ^ k * h⁻¹ = (mkPGL AK) ^ k
      rw [hAK_conj, conj_zpow]
  have hordAK : orderOf (mkPGL AK) = Nat.card F + 1 := by
    have h1 : mkPGL AK = (MulAut.conj h) (mapPGL i (mkPGL A)) := hAK_conj
    rw [h1, MulEquiv.orderOf_eq, orderOf_injective (mapPGL i) (mapPGL_injective i), hord]
  -- Quadratic has no root in K
  have hnoK : ∀ lam : K, lam ^ 2 - (AK.1 0 0 + AK.1 1 1) * lam +
      (AK.1 0 0 * AK.1 1 1 - AK.1 0 1 * AK.1 1 0) ≠ 0 := by
    intro lam
    have := no_root_in_cubic_ext i hK hnoF lam
    simpa [AK] using this
  let UK := centralizerGL AK hnoK
  let TK := UK.map mkPGL
  have hcardTK : Nat.card TK = Nat.card K + 1 := card_centralizerPGL AK hnoK
  -- Involution J_K = !![1, i t; 0, -1]
  have hdetJ : (1 : K) * (-1) - i t * 0 ≠ 0 := by simp
  let JK : GL₂ K := mkGL 1 (i t) 0 (-1) hdetJ
  have hJ2 : JK * JK = 1 := by
    apply Units.ext
    ext r s; fin_cases r <;> fin_cases s <;> simp [JK, Matrix.mul_apply, Fin.sum_univ_two]
  have hJinv : JK⁻¹ = JK := inv_eq_of_mul_eq_one_right hJ2
  have hJ_conj_val : (JK * AK * JK⁻¹).1 = (i t) • (1 : Matrix (Fin 2) (Fin 2) K) - AK.1 := by
    rw [hJinv]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [JK, AK, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ_conj_PGL : mkPGL JK * mkPGL AK * (mkPGL JK)⁻¹ = (mkPGL AK)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, mkPGL_eq_iff]
    refine ⟨(i d)⁻¹, inv_ne_zero ((map_ne_zero_iff i i.injective).mpr hd_ne), ?_⟩
    rw [hJ_conj_val]
    have hid : i d ≠ 0 := (map_ne_zero_iff i i.injective).mpr hd_ne
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [AK, mkGL] <;> field_simp [hid]
  have hJ_not_TK : mkPGL JK ∉ TK := by
    rintro ⟨M, ⟨x, y, hM⟩, hMJ⟩
    have hcomm : mkPGL JK * mkPGL AK = mkPGL AK * mkPGL JK := by
      rw [← hMJ, ← map_mul, ← map_mul]
      congr 1; apply Units.ext
      change M.1 * AK.1 = AK.1 * M.1
      rw [hM]
      simp [Matrix.add_mul, Matrix.mul_add]
    have hinv_eq : (mkPGL AK)⁻¹ = mkPGL AK := by
      rw [← hJ_conj_PGL, hcomm, mul_inv_cancel_right]
    have hsq : (mkPGL AK) ^ 2 = 1 := by
      calc (mkPGL AK) ^ 2 = mkPGL AK * mkPGL AK := sq _
        _ = mkPGL AK * (mkPGL AK)⁻¹ := by rw [hinv_eq]
        _ = 1 := mul_inv_cancel _
    have hdvd : orderOf (mkPGL AK) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [hordAK] at hdvd
    have hle : Nat.card F + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  -- Characterize N_G(L') = TK ∪ (mkPGL JK) • TK
  have hN_mem : ∀ g : PGL₂ K, g ∈ Subgroup.normalizer (L' : Set (PGL₂ K)) ↔
      g ∈ TK ∨ (mkPGL JK)⁻¹ * g ∈ TK := by
    intro g
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hg
      rcases mkPGL_surjective g with ⟨M, rfl⟩
      have hmemL : mkPGL (M * AK * M⁻¹) ∈ L' := by
        have h1 : mkPGL AK ∈ L' := by rw [hL'_eq]; exact Subgroup.mem_zpowers _
        have h2 := (hg (mkPGL AK)).mp h1
        simpa [map_mul, map_inv] using h2
      rw [hL'_eq] at hmemL
      have hmemTK : mkPGL (M * AK * M⁻¹) ∈ TK := by
        rcases hmemL with ⟨k, hk⟩
        rw [← hk]
        exact TK.zpow_mem ⟨AK, ⟨0, 1, by simp⟩, rfl⟩ k
      rcases hmemTK with ⟨C, hCU, hCeq⟩
      rw [mkPGL_eq_iff] at hCeq
      rcases hCeq with ⟨c, hc0, hCval⟩
      rcases hCU with ⟨x₀, y₀, hC0⟩
      let B : Matrix (Fin 2) (Fin 2) K := (M * AK * M⁻¹).1
      have hB_in : ∃ x y : K, B = x • (1 : Matrix (Fin 2) (Fin 2) K) + y • AK.1 := by
        refine ⟨c * x₀, c * y₀, ?_⟩
        change (M * AK * M⁻¹).1 = _
        rw [hCval, hC0, smul_add, smul_smul, smul_smul]
      rcases hB_in with ⟨x, y, hBxy⟩
      have hBch : B * B - (i t) • B + (i d) • 1 = 0 := by
        have hch : AK.1 * AK.1 - (i t) • AK.1 + (i d) • 1 = 0 := by
          simpa [AK] using cayley_hamilton_two AK.1
        have hBM : B = M.1 * AK.1 * M.inv := by simp [B, Matrix.mul_assoc]
        rw [hBM]
        calc (M.1 * AK.1 * M.inv) * (M.1 * AK.1 * M.inv) - (i t) • (M.1 * AK.1 * M.inv) + (i d) • 1
            = M.1 * (AK.1 * AK.1 - (i t) • AK.1 + (i d) • 1) * M.inv := by
              simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
              have h1 : M.inv * (M.1 * (AK.1 * M.inv)) = AK.1 * M.inv := by
                rw [← Matrix.mul_assoc M.inv M.1, M.inv_val, Matrix.one_mul]
              rw [h1, M.val_inv]
          _ = M.1 * 0 * M.inv := by rw [hch]
          _ = 0 := by simp
      have hfac : (B - AK.1) * (B - ((i t) • 1 - AK.1)) = 0 := by
        have hch : AK.1 * AK.1 - (i t) • AK.1 + (i d) • 1 = 0 := by
          simpa [AK] using cayley_hamilton_two AK.1
        have hcomm : B * AK.1 = AK.1 * B := by
          rw [hBxy]
          simp [Matrix.add_mul, Matrix.mul_add]
        calc (B - AK.1) * (B - ((i t) • 1 - AK.1))
            = B * B - (i t) • B + B * AK.1 - AK.1 * B + (i t) • AK.1 - AK.1 * AK.1 := by
              simp [Matrix.sub_mul, Matrix.mul_sub, smul_sub]; abel
          _ = B * B - (i t) • B + (i d) • 1 - (AK.1 * AK.1 - (i t) • AK.1 + (i d) • 1) := by
              rw [hcomm]; abel
          _ = 0 - 0 := by rw [hBch, hch]
          _ = 0 := sub_self 0
      have hdet_zero : (B - AK.1).det = 0 ∨ (B - ((i t) • 1 - AK.1)).det = 0 := by
        have h0 : ((B - AK.1) * (B - ((i t) • 1 - AK.1))).det = 0 := by rw [hfac, Matrix.det_zero]
        rw [Matrix.det_mul] at h0
        exact mul_eq_zero.mp h0
      have hC_det_zero : ∀ u v : K, (u • (1 : Matrix (Fin 2) (Fin 2) K) + v • AK.1).det = 0 →
          u = 0 ∧ v = 0 := by
        intro u v hdet0
        by_contra hne0
        have huv : u ≠ 0 ∨ v ≠ 0 := by tauto
        have hq := quad_form_ne_zero (by simpa [AK] using hnoK) huv
        apply hq
        rw [Matrix.det_fin_two] at hdet0
        simp [AK] at hdet0
        linear_combination hdet0
      have hB_cases : B = AK.1 ∨ B = (i t) • 1 - AK.1 := by
        rcases hdet_zero with h1 | h2
        · left
          have heq : B - AK.1 = x • 1 + (y - 1) • AK.1 := by rw [hBxy]; ext r s; simp; ring
          rw [heq] at h1
          rcases hC_det_zero x (y - 1) h1 with ⟨hx0, hy1⟩
          rw [hBxy, hx0, sub_eq_zero.mp hy1]; simp
        · right
          have heq : B - ((i t) • 1 - AK.1) = (x - i t) • 1 + (y + 1) • AK.1 := by
            rw [hBxy]; ext r s; simp; ring
          rw [heq] at h2
          rcases hC_det_zero (x - i t) (y + 1) h2 with ⟨hx, hy⟩
          rw [hBxy, sub_eq_zero.mp hx, eq_neg_of_add_eq_zero_left hy]
          ext r s; simp; ring
      have hcomm_mem : ∀ R : GL₂ K, R.1 * AK.1 = AK.1 * R.1 → R ∈ UK := by
        intro R hR
        have h00 : R.1 0 1 = -i d * R.1 1 0 := by
          have := congrFun (congrFun hR 0) 0
          simpa [AK, Matrix.mul_apply, Fin.sum_univ_two] using this
        have h10 : R.1 1 1 = R.1 0 0 + i t * R.1 1 0 := by
          have := congrFun (congrFun hR 1) 0
          simpa [AK, Matrix.mul_apply, Fin.sum_univ_two] using this
        refine ⟨R.1 0 0, R.1 1 0, ?_⟩
        ext r s; fin_cases r <;> fin_cases s <;> simp [AK, h00, h10] <;> ring
      rcases hB_cases with hB1 | hB2
      · left
        have hMA : M.1 * AK.1 = AK.1 * M.1 := by
          have h1 : (M * AK * M⁻¹).1 = AK.1 := hB1
          calc M.1 * AK.1 = (M.1 * AK.1 * M.inv) * M.1 := by rw [Matrix.mul_assoc, M.inv_val, Matrix.mul_one]
            _ = AK.1 * M.1 := by rw [show M.1 * AK.1 * M.inv = (M * AK * M⁻¹).1 from by simp [Matrix.mul_assoc], h1]
        exact ⟨M, hcomm_mem M hMA, rfl⟩
      · right
        have hJMA : (JK⁻¹ * M).1 * AK.1 = AK.1 * (JK⁻¹ * M).1 := by
          have h1 : M * AK * M⁻¹ = JK * AK * JK⁻¹ := Units.ext (hB2.trans hJ_conj_val.symm)
          have h2 : (JK⁻¹ * M) * AK = AK * (JK⁻¹ * M) := by
            calc JK⁻¹ * M * AK = JK⁻¹ * (M * AK * M⁻¹) * M := by group
              _ = JK⁻¹ * (JK * AK * JK⁻¹) * M := by rw [h1]
              _ = AK * (JK⁻¹ * M) := by group
          exact congrArg (fun X : GL₂ K => X.1) h2
        rw [← map_inv, ← map_mul]
        exact ⟨JK⁻¹ * M, hcomm_mem (JK⁻¹ * M) hJMA, rfl⟩
    · intro hcase
      have hTK_norm : ∀ z ∈ TK, ∀ w ∈ L', z * w * z⁻¹ ∈ L' := by
        rintro _ ⟨C, ⟨x, y, hC⟩, rfl⟩ _ hw
        rw [hL'_eq] at hw ⊢
        rcases hw with ⟨k, rfl⟩
        have hcomm : mkPGL C * mkPGL AK = mkPGL AK * mkPGL C := by
          rw [← map_mul, ← map_mul]
          congr 1; apply Units.ext
          change C.1 * AK.1 = AK.1 * C.1
          rw [hC]; simp [Matrix.add_mul, Matrix.mul_add]
        have hcomm_zpow : mkPGL C * (mkPGL AK) ^ k = (mkPGL AK) ^ k * mkPGL C :=
          Commute.zpow_right hcomm k
        refine ⟨k, ?_⟩
        rw [hcomm_zpow, mul_inv_cancel_right]
      have hJ_norm : ∀ w ∈ L', mkPGL JK * w * (mkPGL JK)⁻¹ ∈ L' := by
        intro w hw
        rw [hL'_eq] at hw ⊢
        rcases hw with ⟨k, rfl⟩
        refine ⟨-k, ?_⟩
        calc (mkPGL AK) ^ (-k) = ((mkPGL AK)⁻¹) ^ k := by rw [inv_zpow, zpow_neg]
          _ = (mkPGL JK * mkPGL AK * (mkPGL JK)⁻¹) ^ k := by rw [hJ_conj_PGL]
          _ = mkPGL JK * (mkPGL AK) ^ k * (mkPGL JK)⁻¹ := conj_zpow
      have hg_norm : ∀ w ∈ L', g * w * g⁻¹ ∈ L' := by
        rcases hcase with hgTK | hgJ
        · exact hTK_norm g hgTK
        · intro w hw
          have h1 : g = mkPGL JK * ((mkPGL JK)⁻¹ * g) := by group
          rw [h1]
          have h2 := hTK_norm _ hgJ w hw
          have h3 := hJ_norm _ h2
          simpa [mul_assoc] using h3
      intro w
      constructor
      · exact hg_norm w
      · intro hw
        rcases hcase with hgTK | hgJ
        · have h1 := hTK_norm g⁻¹ (TK.inv_mem hgTK) (g * w * g⁻¹) hw
          simpa [mul_assoc] using h1
        · have h1 : g⁻¹ = ((mkPGL JK)⁻¹ * g)⁻¹ * (mkPGL JK)⁻¹ := by group
          have h2 : mkPGL JK * (g * w * g⁻¹) * (mkPGL JK)⁻¹ ∈ L' := hJ_norm _ hw
          have h3 : ((mkPGL JK)⁻¹ * g)⁻¹ * (mkPGL JK * (g * w * g⁻¹) * (mkPGL JK)⁻¹) *
              (((mkPGL JK)⁻¹ * g)⁻¹)⁻¹ ∈ L' := hTK_norm _ (TK.inv_mem hgJ) _ h2
          have hJ2PGL : mkPGL JK * mkPGL JK = 1 := by rw [← map_mul, hJ2, map_one]
          have hJinvPGL : (mkPGL JK)⁻¹ = mkPGL JK := inv_eq_of_mul_eq_one_right hJ2PGL
          have heq : ((mkPGL JK)⁻¹ * g)⁻¹ * (mkPGL JK * (g * w * g⁻¹) * (mkPGL JK)⁻¹) *
              (((mkPGL JK)⁻¹ * g)⁻¹)⁻¹ = w := by
            calc ((mkPGL JK)⁻¹ * g)⁻¹ * (mkPGL JK * (g * w * g⁻¹) * (mkPGL JK)⁻¹) *
                  (((mkPGL JK)⁻¹ * g)⁻¹)⁻¹
                = g⁻¹ * (mkPGL JK * mkPGL JK) * (g * w * g⁻¹) * ((mkPGL JK)⁻¹ * (mkPGL JK)⁻¹) * g := by group
              _ = g⁻¹ * 1 * (g * w * g⁻¹) * 1 * g := by rw [hJinvPGL, hJ2PGL]
              _ = w := by group
          rwa [heq] at h3
  -- Cardinality of N_G(L') = 2 * |TK| = 2 * (|K| + 1)
  have hcardN : Nat.card (Subgroup.normalizer (L' : Set (PGL₂ K))) = 2 * (Nat.card K + 1) := by
    let N := Subgroup.normalizer (L' : Set (PGL₂ K))
    have e : (TK ⊕ TK) ≃ N :=
      { toFun := fun s => match s with
          | Sum.inl z => ⟨z.1, (hN_mem z.1).mpr (Or.inl z.2)⟩
          | Sum.inr z => ⟨mkPGL JK * z.1, (hN_mem _).mpr (Or.inr (by simpa using z.2))⟩
        invFun := fun x =>
          if hx : x.1 ∈ TK then Sum.inl ⟨x.1, hx⟩
          else Sum.inr ⟨(mkPGL JK)⁻¹ * x.1, ((hN_mem x.1).mp x.2).resolve_left hx⟩
        left_inv := fun s => by
          cases s with
          | inl z => simp [z.2]
          | inr z =>
            have hnot : mkPGL JK * z.1 ∉ TK := by
              intro hmem
              apply hJ_not_TK
              have : mkPGL JK = (mkPGL JK * z.1) * z.1⁻¹ := by group
              rw [this]; exact TK.mul_mem hmem (TK.inv_mem z.2)
            simp [hnot]
        right_inv := fun x => by
          apply Subtype.ext; dsimp
          split_ifs with hx
          · rfl
          · group }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
      hcardTK, two_mul]
  -- Now cardinality of N_G(L') ⊓ H = 2 * (|F| + 1)
  have hnoA₀ : ∀ lam : F, lam ^ 2 - (A₀.1 0 0 + A₀.1 1 1) * lam +
      (A₀.1 0 0 * A₀.1 1 1 - A₀.1 0 1 * A₀.1 1 0) ≠ 0 := by
    intro lam; simpa [A₀] using hnoF lam
  let TF' := ((centralizerGL A₀ hnoA₀).map mkPGL).map (mapPGL i)
  have hcardTF' : Nat.card TF' = Nat.card F + 1 := by
    have e : ((centralizerGL A₀ hnoA₀).map mkPGL) ≃ TF' :=
      Equiv.ofBijective
        (fun x => ⟨mapPGL i x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun a b h => Subtype.ext (mapPGL_injective i (congrArg Subtype.val h)),
         fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← Nat.card_congr e, card_centralizerPGL A₀ hnoA₀]
  have hTK_inf_H : TK ⊓ H = TF' := by
    ext x
    constructor
    · rintro ⟨⟨M, ⟨x₀, y₀, hM⟩, rfl⟩, hxH⟩
      dsimp only [H] at hxH
      rw [← mapPGL_range] at hxH
      rcases hxH with ⟨yF, hyF⟩
      rcases mkPGL_surjective yF with ⟨B, rfl⟩
      rw [mapPGL_mkPGL, mkPGL_eq_iff] at hyF
      rcases hyF with ⟨c, hc0, hBM⟩
      have h10 : y₀ = c * i (B.1 1 0) := by
        have := congrFun (congrFun hBM 1) 0
        have hM10 := congrFun (congrFun hM 1) 0
        simp [AK, Matrix.GeneralLinearGroup.map] at this hM10
        linear_combination this - hM10
      have h00 : x₀ = c * i (B.1 0 0) := by
        have := congrFun (congrFun hBM 0) 0
        have hM00 := congrFun (congrFun hM 0) 0
        simp [AK, Matrix.GeneralLinearGroup.map] at this hM00
        linear_combination this - hM00
      have h01 : -i d * y₀ = c * i (B.1 0 1) := by
        have := congrFun (congrFun hBM 0) 1
        have hM01 := congrFun (congrFun hM 0) 1
        simp [AK, Matrix.GeneralLinearGroup.map] at this hM01
        linear_combination this - hM01
      have h11 : x₀ + i t * y₀ = c * i (B.1 1 1) := by
        have := congrFun (congrFun hBM 1) 1
        have hM11 := congrFun (congrFun hM 1) 1
        simp [AK, Matrix.GeneralLinearGroup.map] at this hM11
        linear_combination this - hM11
      have hB_in : B ∈ centralizerGL A₀ hnoA₀ := by
        refine ⟨B.1 0 0, B.1 1 0, ?_⟩
        ext r s; fin_cases r <;> fin_cases s <;> simp [A₀]
        · apply i.injective
          simp only [map_mul, map_neg]
          apply mul_left_cancel₀ hc0
          linear_combination h01.symm - i d * h10
        · apply i.injective
          simp only [map_add, map_mul]
          apply mul_left_cancel₀ hc0
          linear_combination h11.symm + h00 + i t * h10
      refine ⟨mkPGL B, ⟨B, hB_in, rfl⟩, ?_⟩
      rw [mapPGL_mkPGL, mkPGL_eq_iff]
      exact ⟨c, hc0, hBM⟩
    · rintro ⟨_, ⟨B, ⟨x₀, y₀, hB⟩, rfl⟩, rfl⟩
      constructor
      · rw [mapPGL_mkPGL]
        refine ⟨Matrix.GeneralLinearGroup.map i B, ⟨i x₀, i y₀, ?_⟩, rfl⟩
        ext r s
        fin_cases r <;> fin_cases s <;>
          simp [Matrix.GeneralLinearGroup.map, AK, A₀, hB]
      · dsimp only [H]; rw [← mapPGL_range]; exact ⟨mkPGL B, rfl⟩
  have hJK_in_H : mkPGL JK ∈ H := by
    dsimp only [H]
    rw [← mapPGL_range]
    refine ⟨mkPGL (mkGL 1 t 0 (-1) (by simp)), ?_⟩
    rw [mapPGL_mkPGL, mkPGL_eq_iff]
    exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [JK, Matrix.GeneralLinearGroup.map]⟩
  have hcardNH : Nat.card ((Subgroup.normalizer (L' : Set (PGL₂ K))).subgroupOf H) = 2 * (Nat.card F + 1) := by
    rw [card_subgroupOf_eq_inf]
    let N := Subgroup.normalizer (L' : Set (PGL₂ K))
    have e : (TF' ⊕ TF') ≃ (N ⊓ H : Subgroup (PGL₂ K)) :=
      { toFun := fun s => match s with
          | Sum.inl z =>
            have hz : z.1 ∈ TK ⊓ H := by rw [hTK_inf_H]; exact z.2
            ⟨z.1, (hN_mem z.1).mpr (Or.inl hz.1), hz.2⟩
          | Sum.inr z =>
            have hz : z.1 ∈ TK ⊓ H := by rw [hTK_inf_H]; exact z.2
            ⟨mkPGL JK * z.1, (hN_mem _).mpr (Or.inr (by simpa using hz.1)), H.mul_mem hJK_in_H hz.2⟩
        invFun := fun x =>
          if hx : x.1 ∈ TK then Sum.inl ⟨x.1, by rw [← hTK_inf_H]; exact ⟨hx, x.2.2⟩⟩
          else Sum.inr ⟨(mkPGL JK)⁻¹ * x.1, by
            rw [← hTK_inf_H]
            exact ⟨((hN_mem x.1).mp x.2.1).resolve_left hx, H.mul_mem (H.inv_mem hJK_in_H) x.2.2⟩⟩
        left_inv := fun s => by
          cases s with
          | inl z =>
            have hz : z.1 ∈ TK := ((SetLike.ext_iff.mp hTK_inf_H z.1).mpr z.2).1
            simp [hz]
          | inr z =>
            have hz : z.1 ∈ TK := ((SetLike.ext_iff.mp hTK_inf_H z.1).mpr z.2).1
            have hnot : mkPGL JK * z.1 ∉ TK := by
              intro hmem
              apply hJ_not_TK
              have : mkPGL JK = (mkPGL JK * z.1) * z.1⁻¹ := by group
              rw [this]; exact TK.mul_mem hmem (TK.inv_mem hz)
            simp [hnot]
        right_inv := fun x => by
          apply Subtype.ext; dsimp
          split_ifs with hx
          · rfl
          · group }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
      hcardTF', two_mul]
  have hcardL' : Nat.card L' = Nat.card F + 1 := by
    exact (Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj h) L).symm.toEquiv).trans hcardL
  rw [hcardN, hcardNH, relIndex_eq_div L' H hL'H, card_subfieldPGL₂, hcardL', hK]
  set q := Nat.card F
  have hq3 : 2 * (q ^ 3 + 1) = 2 * (q + 1) * (q ^ 2 - q + 1) := by
    zify [show q ≤ q ^ 2 by nlinarith]
    ring
  have hq2 : q * (q ^ 2 - 1) = (q + 1) * (q * (q - 1)) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hq3, Nat.mul_div_cancel_left _ (by omega), hq2, Nat.mul_div_cancel_left _ (by omega),
    Nat.add_sub_cancel]
  zify [show q ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]
  ring

-- Case 3: L ≃* Multiplicative F
set_option maxHeartbeats 800000 in
lemma case_unipotent {F K : Type*} [Field F] [Field K] [Finite F] [Finite K]
    (i : F →+* K) (hF : 3 < Nat.card F) (hK : Nat.card K = Nat.card F ^ 3)
    (L : Subgroup (PGL₂ K)) (hLH : L ≤ subfieldPGL₂ i)
    (huni : Nonempty (L ≃* Multiplicative F)) :
    let H := subfieldPGL₂ i
    let N := Subgroup.normalizer (L : Set (PGL₂ K))
    Nat.card N / Nat.card (N.subgroupOf H) - 1 = L.relIndex H := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  let H := subfieldPGL₂ i
  rcases huni with ⟨eUni⟩
  have hcardL : Nat.card L = Nat.card F := by
    rw [Nat.card_congr eUni.toEquiv, Nat.card_congr Multiplicative.toAdd]
  let L₀ : Subgroup (PGL₂ F) := L.comap (mapPGL i)
  have eL : L₀ ≃* L :=
    MulEquiv.ofBijective
      ({ toFun := fun x => ⟨mapPGL i x.1, x.2⟩
         map_one' := Subtype.ext (map_one (mapPGL i))
         map_mul' := fun a b => Subtype.ext (map_mul (mapPGL i) a.1 b.1) } : L₀ →* L)
      ⟨fun a b h => Subtype.ext (mapPGL_injective i (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ => by
         have hxH : x ∈ (mapPGL i).range := by rw [mapPGL_range]; exact hLH hx
         rcases hxH with ⟨y, rfl⟩
         exact ⟨⟨y, hx⟩, rfl⟩⟩
  have hcardL₀ : Nat.card L₀ = Nat.card F := by
    rw [Nat.card_congr eL.toEquiv, hcardL]
  -- Upper unitriangular subgroup U_F ≤ PGL₂ F
  let UF : Subgroup (PGL₂ F) :=
    { carrier := { x : PGL₂ F | ∃ t : F, x = mkPGL (mkGL 1 t 0 1 (by simp)) }
      mul_mem' := by
        rintro _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
        refine ⟨t + s, ?_⟩
        rw [← map_mul, mkPGL_eq_iff]
        exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp; ring⟩
      one_mem' := ⟨0, by
        rw [eq_comm, mkPGL_eq_one_iff]
        exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩⟩
      inv_mem' := by
        rintro _ ⟨t, rfl⟩
        refine ⟨-t, ?_⟩
        rw [← map_inv, mkPGL_eq_iff]
        exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [mkGL]⟩ }
  have hcardUF : Nat.card UF = Nat.card F := by
    have e : F ≃ UF :=
      { toFun := fun t => ⟨mkPGL (mkGL 1 t 0 1 (by simp)), ⟨t, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := fun t => by
          dsimp
          have hspec := Classical.choose_spec (⟨t, rfl⟩ : ∃ s : F, mkPGL (mkGL 1 t 0 1 (by simp)) = mkPGL (mkGL 1 s 0 1 (by simp)))
          rw [mkPGL_eq_iff] at hspec
          rcases hspec with ⟨c, _, hM⟩
          have h00 : (1 : F) = c := by simpa using congrFun (congrFun hM 0) 0
          have h01 := congrFun (congrFun hM 0) 1
          simp [← h00] at h01
          exact h01
        right_inv := fun x => Subtype.ext (Classical.choose_spec x.2).symm }
    exact (Nat.card_congr e).symm
  -- Both L₀ and UF are Sylow p-subgroups of PGL₂ F
  obtain ⟨n, hp_prime, hcardF_pow⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp_prime⟩
  have hfac : (Nat.card (PGL₂ F)).factorization (ringChar F) = n := by
    rw [card_PGL₂, Nat.card_eq_fintype_card, hcardF_pow]
    have hcop : Nat.Coprime (ringChar F) ((ringChar F ^ (n : ℕ)) ^ 2 - 1) := by
      have hp_pos : 0 < (ringChar F ^ (n : ℕ)) ^ 2 := by
        have := hp_prime.pos
        positivity
      rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
      intro hdvd
      have hdvd_pow : ringChar F ∣ (ringChar F ^ (n : ℕ)) ^ 2 :=
        dvd_pow (dvd_pow_self _ (PNat.ne_zero n)) (by decide)
      have hdvd1 : ringChar F ∣ 1 := by
        have h2 : (ringChar F ^ (n : ℕ)) ^ 2 = ((ringChar F ^ (n : ℕ)) ^ 2 - 1) + 1 := by omega
        rw [h2] at hdvd_pow
        exact (Nat.dvd_add_right hdvd).mp hdvd_pow
      exact hp_prime.not_dvd_one hdvd1
    rw [Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero)
        (by have := hp_prime.two_le; have hn : 1 ≤ (n : ℕ) := n.pos
            have h2 : 2 ≤ ringChar F ^ (n : ℕ) := le_trans this (Nat.le_self_pow (PNat.ne_zero n) _)
            have h4 : 4 ≤ (ringChar F ^ (n : ℕ)) ^ 2 := by nlinarith
            omega)]
    simp only [Finsupp.coe_add, Pi.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same]
    have hzero : ((ringChar F ^ (n : ℕ)) ^ 2 - 1).factorization (ringChar F) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.Prime.coprime_iff_not_dvd hp_prime |>.mp hcop)
    omega
  have hpow_eq : (ringChar F) ^ (Nat.card (PGL₂ F)).factorization (ringChar F) = Nat.card F := by
    rw [hfac, Nat.card_eq_fintype_card, hcardF_pow]
  let SL₀ : Sylow (ringChar F) (PGL₂ F) := Sylow.ofCard L₀ (hcardL₀.trans hpow_eq.symm)
  let SUF : Sylow (ringChar F) (PGL₂ F) := Sylow.ofCard UF (hcardUF.trans hpow_eq.symm)
  obtain ⟨h₀, hh₀⟩ := MulAction.exists_smul_eq (PGL₂ F) SL₀ SUF
  have hconjL₀ : L₀.map (MulAut.conj h₀).toMonoidHom = UF := by
    have := congrArg (fun S : Sylow (ringChar F) (PGL₂ F) => (S : Subgroup (PGL₂ F))) hh₀
    rw [Sylow.coe_subgroup_smul] at this
    exact this
  -- Conjugate L by mapPGL i h₀ ∈ H
  let h : PGL₂ K := mapPGL i h₀
  have hhH : h ∈ H := by dsimp only [H]; rw [← mapPGL_range]; exact ⟨h₀, rfl⟩
  let L' := L.map (MulAut.conj h).toMonoidHom
  have hinv := conj_invariance H L hLH h hhH
  dsimp only
  rw [← hinv.1, ← hinv.2.1, ← hinv.2.2]
  have hL'H : L' ≤ H := by
    rintro x ⟨a, haL, rfl⟩
    exact H.mul_mem (H.mul_mem hhH (hLH haL)) (H.inv_mem hhH)
  -- U_FK = { mkPGL !![1, i t; 0, 1] | t : F }
  let UFK : Subgroup (PGL₂ K) := UF.map (mapPGL i)
  have hL'_eq : L' = UFK := by
    have hmapL₀ : L₀.map (mapPGL i) = L := by
      ext x
      simp only [L₀, Subgroup.mem_map, Subgroup.mem_comap]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hxH : x ∈ (mapPGL i).range := by rw [mapPGL_range]; exact hLH hx
        rcases hxH with ⟨y, rfl⟩
        exact ⟨y, hx, rfl⟩
    dsimp only [L', UFK]
    rw [← hconjL₀, ← hmapL₀]
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨h₀ * y * h₀⁻¹, ⟨y, hy, rfl⟩, by simp [h]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨mapPGL i y, ⟨y, hy, rfl⟩, by simp [h]⟩
  change Nat.card (Subgroup.normalizer (L' : Set (PGL₂ K))) /
      Nat.card ((Subgroup.normalizer (L' : Set (PGL₂ K))).subgroupOf H) - 1 = L'.relIndex H
  rw [hL'_eq]
  have hUFK_mem : ∀ x : PGL₂ K, x ∈ UFK ↔ ∃ t : F, x = mkPGL (mkGL 1 (i t) 0 1 (by simp)) := by
    intro x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      rw [mapPGL_mkPGL, mkPGL_eq_iff]
      exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.GeneralLinearGroup.map]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨mkPGL (mkGL 1 t 0 1 (by simp)), ⟨t, rfl⟩, ?_⟩
      rw [mapPGL_mkPGL, mkPGL_eq_iff]
      exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.GeneralLinearGroup.map]⟩
  -- B_FK = { mkPGL !![i a, b; 0, 1] | a : Fˣ, b : K }
  let BFK : Subgroup (PGL₂ K) :=
    { carrier := { x : PGL₂ K | ∃ (a : F) (ha : a ≠ 0) (b : K),
        x = mkPGL (mkGL (i a) b 0 1 (by simpa [map_ne_zero_iff i i.injective] using ha)) }
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, rfl⟩ ⟨a₂, ha₂, b₂, rfl⟩
        refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, i a₁ * b₂ + b₁, ?_⟩
        rw [← map_mul, mkPGL_eq_iff]
        exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩
      one_mem' := ⟨1, one_ne_zero, 0, by
        rw [eq_comm, mkPGL_eq_one_iff]
        exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp⟩⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, -(i a)⁻¹ * b, ?_⟩
        rw [← map_inv, mkPGL_eq_iff]
        have hia : i a ≠ 0 := (map_ne_zero_iff i i.injective).mpr ha
        exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [mkGL] <;> field_simp [hia]⟩ }
  have hN_eq : Subgroup.normalizer (UFK : Set (PGL₂ K)) = BFK := by
    ext x
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hx
      rcases mkPGL_surjective x with ⟨M, rfl⟩
      let U1 : GL₂ K := mkGL 1 1 0 1 (by simp)
      have hU1 : mkPGL U1 ∈ UFK := (hUFK_mem _).mpr ⟨1, by simp [U1]⟩
      have hconj := (hx (mkPGL U1)).mp hU1
      rcases (hUFK_mem _).mp hconj with ⟨u, hu⟩
      rw [← map_mul, ← map_inv, ← map_mul, mkPGL_eq_iff] at hu
      rcases hu with ⟨c, hc0, hM⟩
      have hmul : (mkGL 1 (i u) 0 1 (by simp) : GL₂ K).1 * M.1 = c • (M.1 * U1.1) := by
        have h1 := congrArg (fun X => X * M.1) hM
        simpa [Matrix.mul_assoc, Matrix.smul_mul] using h1
      have h10 : M.1 1 0 = c * M.1 1 0 := by
        simpa [U1, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
      have h11 : M.1 1 1 = c * (M.1 1 0 + M.1 1 1) := by
        simpa [U1, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 1
      have h01 : M.1 0 1 + i u * M.1 1 1 = c * (M.1 0 0 + M.1 0 1) := by
        simpa [U1, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 1
      have hs : M.1 1 0 = 0 := by
        by_contra hs0
        have hc1 : c = 1 := by
          apply mul_right_cancel₀ hs0
          linear_combination -h10
        rw [hc1, one_mul] at h11
        exact hs0 (by linear_combination -h11)
      have hdetM := det_ne_zero_of_GL M
      rw [hs, mul_zero, sub_zero] at hdetM
      rcases mul_ne_zero_iff.mp hdetM with ⟨hp, hw⟩
      have hc1 : c = 1 := by
        rw [hs, zero_add] at h11
        apply mul_right_cancel₀ hw
        linear_combination -h11
      rw [hc1, one_mul] at h01
      have hpu : M.1 0 0 = i u * M.1 1 1 := by linear_combination -h01
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_mul] at hpu; exact hp hpu
      refine ⟨u, hu0, M.1 0 1 / M.1 1 1, ?_⟩
      rw [eq_comm, mkPGL_eq_iff]
      refine ⟨M.1 1 1, hw, ?_⟩
      ext r s
      fin_cases r <;> fin_cases s
      · simp only [mkGL_val, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        change M.1 0 0 = M.1 1 1 * i u
        rw [hpu, mul_comm]
      · simp only [mkGL_val, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        change M.1 0 1 = M.1 1 1 * (M.1 0 1 / M.1 1 1)
        exact (mul_div_cancel₀ _ hw).symm
      · simp only [mkGL_val, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        change M.1 1 0 = M.1 1 1 * 0
        rw [hs, mul_zero]
      · simp only [mkGL_val, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        change M.1 1 1 = M.1 1 1 * 1
        rw [mul_one]
    · intro hx y
      have hconj_mem : ∀ z ∈ BFK, ∀ w ∈ UFK, z * w * z⁻¹ ∈ UFK := by
        rintro _ ⟨a, ha, b, rfl⟩ _ hw
        rcases (hUFK_mem _).mp hw with ⟨t, rfl⟩
        rw [hUFK_mem]
        refine ⟨a * t, ?_⟩
        rw [← map_mul, ← map_inv, ← map_mul, mkPGL_eq_iff]
        have hia : i a ≠ 0 := (map_ne_zero_iff i i.injective).mpr ha
        exact ⟨1, one_ne_zero, by
          ext r s; fin_cases r <;> fin_cases s <;>
            simp [mkGL] <;> field_simp [hia]
          ring⟩
      constructor
      · intro hy; exact hconj_mem x hx y hy
      · intro hy
        have h1 := hconj_mem x⁻¹ (BFK.inv_mem hx) (x * y * x⁻¹) hy
        simpa [mul_assoc] using h1
  rw [hN_eq]
  have hcardBFK : Nat.card BFK = (Nat.card F - 1) * Nat.card K := by
    have e : (Fˣ × K) ≃ BFK :=
      Equiv.ofBijective
        (fun p => ⟨mkPGL (mkGL (i p.1.1) p.2 0 1 (by simp [map_ne_zero_iff i i.injective, p.1.ne_zero])),
          ⟨p.1.1, p.1.ne_zero, p.2, rfl⟩⟩)
        ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          have heq := congrArg Subtype.val h
          rw [mkPGL_eq_iff] at heq
          rcases heq with ⟨c, _, hM⟩
          have h11 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 1
          have h00 : i a₂.1 = c * i a₁.1 := by simpa using congrFun (congrFun hM 0) 0
          have h01 : b₂ = c * b₁ := by simpa using congrFun (congrFun hM 0) 1
          rw [← h11, one_mul] at h00 h01
          exact Prod.ext (Units.ext (i.injective h00.symm)) h01.symm,
         fun ⟨_, a, ha, b, rfl⟩ => ⟨(Units.mk0 a ha, b), rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_units,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcardBFKH : Nat.card (BFK.subgroupOf H) = (Nat.card F - 1) * Nat.card F := by
    rw [card_subgroupOf_eq_inf]
    have e : (Fˣ × F) ≃ (BFK ⊓ H : Subgroup (PGL₂ K)) :=
      Equiv.ofBijective
        (fun p =>
          ⟨mkPGL (mkGL (i p.1.1) (i p.2) 0 1 (by simp [map_ne_zero_iff i i.injective, p.1.ne_zero])),
            ⟨⟨p.1.1, p.1.ne_zero, i p.2, rfl⟩,
             by dsimp only [H]; rw [← mapPGL_range]; refine ⟨mkPGL (mkGL p.1.1 p.2 0 1 (by simp [p.1.ne_zero])), ?_⟩
                rw [mapPGL_mkPGL, mkPGL_eq_iff]
                exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.GeneralLinearGroup.map]⟩⟩⟩)
        ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          have heq := congrArg Subtype.val h
          rw [mkPGL_eq_iff] at heq
          rcases heq with ⟨c, _, hM⟩
          have h11 : (1 : K) = c := by simpa using congrFun (congrFun hM 1) 1
          have h00 : i a₂.1 = c * i a₁.1 := by simpa using congrFun (congrFun hM 0) 0
          have h01 : i b₂ = c * i b₁ := by simpa using congrFun (congrFun hM 0) 1
          rw [← h11, one_mul] at h00 h01
          exact Prod.ext (Units.ext (i.injective h00.symm)) (i.injective h01.symm),
         fun x => by
          have hxH : x.1 ∈ subfieldPGL₂ i := x.2.2
          rw [← mapPGL_range] at hxH
          rcases hxH with ⟨y₀, hy₀⟩
          rcases mkPGL_surjective y₀ with ⟨B, rfl⟩
          rcases x.2.1 with ⟨a, ha, b, hxb⟩
          rw [hxb, mapPGL_mkPGL, mkPGL_eq_iff] at hy₀
          rcases hy₀ with ⟨c, _, hM⟩
          have h11 : (1 : K) = c * i (B.1 1 1) := by simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hM 1) 1
          have h01 : b = c * i (B.1 0 1) := by simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hM 0) 1
          have hB11 : B.1 1 1 ≠ 0 := by
            intro h0; rw [h0, map_zero, mul_zero] at h11; exact one_ne_zero h11
          have hb_eq : b = i (B.1 0 1 / B.1 1 1) := by
            rw [map_div₀]
            have hne : i (B.1 1 1) ≠ 0 := (map_ne_zero_iff i i.injective).mpr hB11
            have hc_eq : c = (i (B.1 1 1))⁻¹ := by field_simp [hne]; linear_combination -h11
            rw [h01, hc_eq, div_eq_inv_mul]
          refine ⟨(Units.mk0 a ha, B.1 0 1 / B.1 1 1), Subtype.ext ?_⟩
          dsimp
          rw [hxb, mkPGL_eq_iff]
          exact ⟨1, one_ne_zero, by ext r s; fin_cases r <;> fin_cases s <;> simp [hb_eq]⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_units,
      Nat.card_eq_fintype_card]
  have hUFKleH : UFK ≤ H := by rw [← hL'_eq]; exact hL'H
  have hcardUFK : Nat.card UFK = Nat.card F := by
    rw [← hL'_eq]
    dsimp only [L']
    exact (Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj h) L).symm.toEquiv).trans hcardL
  rw [hcardBFK, hcardBFKH, relIndex_eq_div UFK H hUFKleH, card_subfieldPGL₂, hcardUFK, hK]
  set q := Nat.card F
  have hq3 : (q - 1) * q ^ 3 = (q - 1) * q * q ^ 2 := by ring
  rw [hq3, Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega)),
    Nat.mul_div_cancel_left _ (by omega)]

end OMA.P_mo_392979

theorem OMA.solution : type_of% @OMA.S_mo_392979.main := by
  intro F K _ _ _ _ i hF hK H L hLH htype
  rcases htype with ⟨hcyc, hcard⟩ | ⟨hcyc, hcard⟩ | huni
  · exact OMA.P_mo_392979.case_split_torus i hF hK L hLH hcyc hcard
  · exact OMA.P_mo_392979.case_nonsplit_torus i hF hK L hLH hcyc hcard
  · exact OMA.P_mo_392979.case_unipotent i hF hK L hLH huni
