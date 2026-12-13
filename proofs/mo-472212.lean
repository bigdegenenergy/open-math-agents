import OMAStatements.S_mo_472212

open OMA.S_mo_472212

namespace OMA.P_mo_472212

variable {G : Type} [Group G] (H : Subgroup G)

abbrev N := Subgroup.normalizer (H : Set G)

def rightMap (a : N H) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun x => x * (a : G)) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [mul_inv_rev, mul_assoc, ← mul_assoc x⁻¹ y]
    simpa only [mul_assoc] using (Subgroup.mem_normalizer_iff''.mp a.property _).mp h)

def rightPerm (a : N H) : Equiv.Perm (G ⧸ H) where
  toFun := rightMap H a⁻¹
  invFun := rightMap H a
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change QuotientGroup.mk (x * (a : G)⁻¹ * (a : G)) = (QuotientGroup.mk x : G ⧸ H)
      rw [mul_assoc, inv_mul_cancel, mul_one]
  right_inv x := by
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change QuotientGroup.mk (x * (a : G) * (a : G)⁻¹) = (QuotientGroup.mk x : G ⧸ H)
      rw [mul_assoc, mul_inv_cancel, mul_one]

def rightHom : N H →* equivAut G H where
  toFun a := ⟨rightPerm H a, by
    intro g x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change QuotientGroup.mk ((g * x) * (a : G)⁻¹) =
        (QuotientGroup.mk (g * (x * (a : G)⁻¹)) : G ⧸ H)
      rw [mul_assoc]⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change QuotientGroup.mk (x * (1 : G)⁻¹) = (QuotientGroup.mk x : G ⧸ H)
      rw [inv_one, mul_one]
  map_mul' a b := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change QuotientGroup.mk (x * ((a : G) * (b : G))⁻¹) =
        (QuotientGroup.mk (x * (b : G)⁻¹ * (a : G)⁻¹) : G ⧸ H)
      rw [mul_inv_rev, mul_assoc]

lemma rightHom_at_one (a : N H) :
    (rightHom H a).val (QuotientGroup.mk 1) = QuotientGroup.mk (a : G)⁻¹ := by
  change QuotientGroup.mk (1 * (a : G)⁻¹) = (QuotientGroup.mk (a : G)⁻¹ : G ⧸ H)
  rw [one_mul]

lemma ext_at_one {σ τ : equivAut G H}
    (h : σ.val (QuotientGroup.mk 1) = τ.val (QuotientGroup.mk 1)) : σ = τ := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ x =>
    have hx : x • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk x := by
      change QuotientGroup.mk (x * 1) = (QuotientGroup.mk x : G ⧸ H)
      rw [mul_one]
    rw [← hx]
    exact (σ.property x _).trans ((congrArg (x • ·) h).trans (τ.property x _).symm)

lemma surj (σ : equivAut G H) : ∃ a, rightHom H a = σ := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (σ.val (QuotientGroup.mk 1))
  have fixed : ∀ g : G, g • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 ↔
      g • (QuotientGroup.mk n : G ⧸ H) = QuotientGroup.mk n := by
    intro g
    rw [hn, ← σ.property g]
    exact σ.val.injective.eq_iff.symm
  have hnN : n ∈ N H := by
    apply Subgroup.mem_normalizer_iff''.mpr
    intro g
    have hb : g ∈ H ↔ g • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := by
      change g ∈ H ↔ g ∈ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ H)
      rw [MulAction.stabilizer_quotient]
    rw [hb, fixed]
    change (QuotientGroup.mk (g * n) : G ⧸ H) = QuotientGroup.mk n ↔ _
    rw [eq_comm (a := (QuotientGroup.mk (g * n) : G ⧸ H)), QuotientGroup.eq, mul_assoc]
  let a : N H := ⟨n, hnN⟩
  refine ⟨a⁻¹, ext_at_one H ?_⟩
  rw [rightHom_at_one]
  change QuotientGroup.mk n⁻¹⁻¹ = _
  simpa only [inv_inv] using hn

end OMA.P_mo_472212

open OMA.P_mo_472212

theorem OMA.solution : type_of% @OMA.S_mo_472212.main := by
  intro G _ H
  let K := H.subgroupOf (N H)
  letI : K.Normal := Subgroup.normal_in_normalizer
  have hker : K ≤ (rightHom H).ker := by
    intro a ha
    change rightHom H a = 1
    apply ext_at_one H
    rw [rightHom_at_one]
    change (QuotientGroup.mk (a : G)⁻¹ : G ⧸ H) = QuotientGroup.mk 1
    symm
    apply QuotientGroup.eq.mpr
    simpa only [inv_one, one_mul] using H.inv_mem (show (a : G) ∈ H from ha)
  let f := QuotientGroup.lift K (rightHom H) hker
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change rightHom H a = rightHom H b at hxy
    have h := congrArg (fun σ : equivAut G H => σ.val (QuotientGroup.mk 1)) hxy
    change (rightHom H a).val (QuotientGroup.mk 1) =
      (rightHom H b).val (QuotientGroup.mk 1) at h
    rw [rightHom_at_one, rightHom_at_one] at h
    have hi : (QuotientGroup.mk a⁻¹ : N H ⧸ K) = QuotientGroup.mk b⁻¹ := by
      apply QuotientGroup.eq.mpr
      have hm : ((a : G)⁻¹)⁻¹ * (b : G)⁻¹ ∈ H := QuotientGroup.eq.mp h
      exact hm
    exact inv_injective hi
  have hsurj : Function.Surjective f := by
    intro σ
    obtain ⟨a, ha⟩ := surj H σ
    exact ⟨QuotientGroup.mk a, ha⟩
  exact ⟨(MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩
