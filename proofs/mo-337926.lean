import OMAStatements.S_mo_337926

open OMA.S_mo_337926 Metric

namespace OMA.P_mo_337926

noncomputable section

universe u
variable {G : Type u} [Group G]

lemma diagonal_eq {ω : Associator G} {n : ℕ} (M : ModuleData G ω n)
    (g : G) (f : Fin n → ℂ) (i : Fin n) :
    diagonal M g f i = f (M.action g⁻¹ i) := by
  unfold diagonal
  rw [mul_right_comm]
  simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

def pullback {X : Type*} (p : Equiv.Perm X) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f i := f (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma indicator_eq {n : ℕ} (p : G →* Equiv.Perm (Fin n)) (g : G) (i j : Fin n) :
    (if p g i = j then (1 : ℂ) else 0) = if i = p g⁻¹ j then 1 else 0 := by
  have h : p g i = j ↔ i = p g⁻¹ j := by
    rw [map_inv]
    exact (p g).eq_symm_apply.symm
  exact if_congr h rfl rfl

lemma realized_iff {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    Realized (untwisted G) ρ ↔ PermutedBasis ρ := by
  constructor
  · rintro ⟨n, M, e, he⟩
    let b : Module.Basis (Fin n) ℂ V := Module.Basis.ofEquivFun e
    have hb : b.equivFun = e := Module.Basis.equivFun_ofEquivFun e
    refine ⟨n, b, M.action, fun g i => e.injective (funext fun j => ?_)⟩
    rw [he, diagonal_eq, ← hb, Module.Basis.equivFun_self, Module.Basis.equivFun_self]
    exact (indicator_eq M.action g i j).symm
  · rintro ⟨n, b, p, hb⟩
    let M : ModuleData G (untwisted G) n :=
      { action := p
        compare := fun _ _ _ => 1
        one_left := fun _ _ => rfl
        one_right := fun _ _ => rfl
        pentagon := by simp [untwisted] }
    refine ⟨n, M, b.equivFun, fun g v j => ?_⟩
    rw [diagonal_eq]
    have hmaps : b.equivFun.toLinearMap.comp (ρ g) =
        (pullback (p g⁻¹)).comp b.equivFun.toLinearMap := by
      apply b.ext
      intro i
      funext j
      change b.equivFun (ρ g (b i)) j = b.equivFun (b i) (p g⁻¹ j)
      rw [hb g i, Module.Basis.equivFun_self, Module.Basis.equivFun_self]
      exact indicator_eq p g i j
    exact congrArg (fun f : V →ₗ[ℂ] (Fin n → ℂ) => f v j) hmaps

def regularFunctions (G : Type u) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g := pullback (Equiv.mulLeft g⁻¹)
  map_one' := LinearMap.ext fun f => funext fun x => by
    change f ((1 : G)⁻¹ * x) = f x
    simp
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

def augmentation (G : Type u) [Group G] [Fintype G] : Submodule ℂ (G → ℂ) :=
  (∑ x : G, LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) x).ker

lemma mem_augmentation [Fintype G] (f : G → ℂ) :
    f ∈ augmentation G ↔ ∑ x, f x = 0 := by
  simp [augmentation, LinearMap.sum_apply]

def augmentationRep (G : Type u) [Group G] [Fintype G] :
    Representation ℂ G (augmentation G) :=
  (regularFunctions G).subrepresentation (augmentation G) fun g f hf => by
    change (regularFunctions G g) f ∈ augmentation G
    rw [mem_augmentation] at hf ⊢
    change (∑ x, f (Equiv.mulLeft g⁻¹ x)) = 0
    rwa [Equiv.sum_comp]

lemma augmentation_fixed_eq_zero [Fintype G] (v : augmentation G)
    (hv : ∀ g, augmentationRep G g v = v) : v = 0 := by
  have constant (x : G) : (v : G → ℂ) x = (v : G → ℂ) 1 := by
    have h := congrArg (fun z : augmentation G => (z : G → ℂ) 1) (hv x⁻¹)
    change (v : G → ℂ) ((x⁻¹)⁻¹ * 1) = (v : G → ℂ) 1 at h
    simpa using h
  have hsum : (∑ x, (v : G → ℂ) x) = 0 := (mem_augmentation _).mp v.property
  have hconstant : (∑ _x : G, (v : G → ℂ) 1) = 0 := by
    rw [← Finset.sum_congr rfl (fun x _ => constant x)]
    exact hsum
  have hz : (v : G → ℂ) 1 = 0 := by
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul : (Fintype.card G : ℂ) * (v : G → ℂ) 1 = 0 := by
      simpa [nsmul_eq_mul] using hconstant
    exact (mul_eq_zero.mp hmul).resolve_left hcard
  apply Subtype.ext
  exact funext fun x => (constant x).trans hz

lemma augmentation_not_realized [Fintype G] (a : G) (ha : a ≠ 1) :
    ¬ Realized (untwisted G) (augmentationRep G) := by
  classical
  let f : G → ℂ := Pi.single a 1 - Pi.single 1 1
  have hf : f ∈ augmentation G := by
    rw [mem_augmentation]
    simp [f, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  let w : augmentation G := ⟨f, hf⟩
  have hw : w ≠ 0 := by
    intro h
    have hcoord := congrArg (fun z : augmentation G => (z : G → ℂ) a) h
    change f a = 0 at hcoord
    simp [f, Pi.sub_apply, Pi.single_apply, ha, Ne.symm ha] at hcoord
  rintro ⟨n, M, e, he⟩
  let v := e.symm (fun _ : Fin n => (1 : ℂ))
  have hcoord : e v = fun _ => 1 := e.apply_symm_apply _
  have hv (g : G) : augmentationRep G g v = v := by
    apply e.injective
    funext i
    rw [he, diagonal_eq, hcoord]
  have hzero := augmentation_fixed_eq_zero v hv
  have hconst : (fun _ : Fin n => (1 : ℂ)) = 0 := by
    rw [← hcoord, hzero, map_zero]
  apply hw
  apply e.injective
  rw [map_zero]
  funext i
  exact (one_ne_zero (congrFun hconst i)).elim

def phaseValue (z : ℂˣ) : Circle :=
  ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr z.ne_zero)])⟩

def phase : ℂˣ →* Circle where
  toFun := phaseValue
  map_one' := Circle.ext (by change (1 : ℂ) / (‖(1 : ℂ)‖ : ℂ) = 1; simp)
  map_mul' z w := by
    apply Circle.ext
    change ((z * w : ℂˣ) : ℂ) / (‖((z * w : ℂˣ) : ℂ)‖ : ℂ) =
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
    simp only [Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

lemma phase_toUnits (x : Circle) : phase (Circle.toUnits x) = x := by
  apply Circle.ext
  change (x : ℂ) / (‖(x : ℂ)‖ : ℂ) = x
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

lemma rankOne_iff (ω : Associator G) : Nonempty (ModuleData G ω 1) ↔ IsCoboundary ω := by
  constructor
  · rintro ⟨M⟩
    refine ⟨fun g h => phase (M.compare g h 0), ?_, ?_, ?_⟩
    · intro h
      change phase (M.compare 1 h 0) = 1
      rw [M.one_left, map_one]
    · intro g
      change phase (M.compare g 1 0) = 1
      rw [M.one_right, map_one]
    · intro g h k
      have hM := M.pentagon g h k 0
      rw [Subsingleton.elim (M.action k 0) 0] at hM
      simpa only [map_mul, phase_toUnits] using congrArg phase hM
  · rintro ⟨c, hleft, hright, hc⟩
    refine ⟨{ action := 1
              compare := fun g h _ => Circle.toUnits (c g h)
              one_left := fun h _ => by rw [hleft, map_one]
              one_right := fun g _ => by rw [hright, map_one]
              pentagon := fun g h k _ => ?_ }⟩
    simpa only [map_mul] using congrArg Circle.toUnits (hc g h k)

lemma all_realized_iff (G : Type u) [Group G] [Finite G] :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Realized (untwisted G) ρ) ↔ Subsingleton G := by
  classical
  constructor
  · intro h
    by_contra hG
    obtain ⟨a, ha⟩ : ∃ a : G, a ≠ 1 := by
      by_contra! hOne
      exact hG ⟨fun x y => (hOne x).trans (hOne y).symm⟩
    let _ := Fintype.ofFinite G
    exact augmentation_not_realized a ha (h (augmentation G) (augmentationRep G))
  · intro hG V _ _ _ ρ
    let _ := hG
    apply (realized_iff ρ).mpr
    refine ⟨_, Module.finBasis ℂ V, 1, fun g i => ?_⟩
    simp [Subsingleton.elim g (1 : G)]

end

end OMA.P_mo_337926

theorem OMA.solution : type_of% @OMA.S_mo_337926.main := by
  intro G _ _
  exact ⟨fun _ _ _ _ ρ => OMA.P_mo_337926.realized_iff ρ,
    OMA.P_mo_337926.all_realized_iff G,
    fun ω => ⟨OMA.P_mo_337926.rankOne_iff ω, fun _ => OMA.P_mo_337926.diagonal_eq⟩⟩
