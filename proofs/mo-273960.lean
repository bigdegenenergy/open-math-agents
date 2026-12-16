import OMAStatements.S_mo_273960
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

open OMA.S_mo_273960

namespace OMA.P_mo_273960

lemma perf_fwd {G : Type} [Group G] (hP : IsPerfect G) {A : Type} [AddCommGroup A] (f : G → A)
    (hf : ∀ x y : G, f (x * y) = f x + f y) (g : G) : f g = 0 := by
  have h1 : f 1 = 0 := by
    have := hf 1 1
    rw [mul_one] at this
    simpa using this
  have hinv : ∀ x : G, f x⁻¹ = - f x := by
    intro x
    have := hf x x⁻¹
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have hg := hP g
  induction hg with
  | one => exact h1
  | comm x y => rw [hf, hf, hf, hinv, hinv]; abel
  | mul _ _ ha hb => rw [hf, ha, hb, add_zero]
  | inv _ ha => rw [hinv, ha, neg_zero]

lemma perf_bwd {G : Type} [Group G]
    (h : ∀ (A : Type) [AddCommGroup A] (f : G → A),
      (∀ x y : G, f (x * y) = f x + f y) → ∀ g : G, f g = 0) : IsPerfect G := by
  intro g
  let N : Subgroup G :=
    { carrier := {g | InCommSubgroup g}, one_mem' := InCommSubgroup.one,
      mul_mem' := fun ha hb => InCommSubgroup.mul ha hb, inv_mem' := fun ha => InCommSubgroup.inv ha }
  have hle : commutator G ≤ N := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    show InCommSubgroup _
    rw [commutatorElement_def]
    exact InCommSubgroup.comm x y
  have h0 := h (Additive (Abelianization G)) (fun x => Additive.ofMul (Abelianization.of x))
    (fun x y => by rw [map_mul]; rfl) g
  have hm : g ∈ commutator G := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact h0
  exact hle hm

section Ext
variable {A X Y : Type} [AddCommGroup A] [Group X] [Group Y] (e : CentralExtension A X Y)

lemma ι_zero : e.ι 0 = 1 := by
  have := e.ι_add 0 0
  rw [add_zero] at this
  calc e.ι 0 = (e.ι 0)⁻¹ * (e.ι 0 * e.ι 0) := by group
    _ = 1 := by rw [← this, inv_mul_cancel]

lemma π_ι (a : A) : e.π (e.ι a) = 1 := (e.exact _).mpr ⟨a, rfl⟩

noncomputable def σ (y : Y) : X := Function.surjInv e.π_surj y

lemma πσ (y : Y) : e.π (σ e y) = y := Function.surjInv_eq _ _

lemma rex (x : X) : ∃ a, e.ι a = (σ e (e.π x))⁻¹ * x :=
  (e.exact _).mp (by rw [map_mul, map_inv, πσ, inv_mul_cancel])

noncomputable def r (x : X) : A := Classical.choose (rex e x)

lemma ιr (x : X) : e.ι (r e x) = (σ e (e.π x))⁻¹ * x := Classical.choose_spec (rex e x)

lemma decomp (x : X) : x = σ e (e.π x) * e.ι (r e x) := by rw [ιr]; group

lemma ext_eq {x x' : X} (h1 : e.π x = e.π x') (h2 : r e x = r e x') : x = x' := by
  calc x = σ e (e.π x) * e.ι (r e x) := decomp e x
    _ = σ e (e.π x') * e.ι (r e x') := by rw [h1, h2]
    _ = x' := (decomp e x').symm

lemma r_mul_ι (x : X) (a : A) : r e (x * e.ι a) = r e x + a := by
  apply e.ι_inj
  rw [ιr, e.ι_add, ιr, map_mul, π_ι, mul_one]
  exact (mul_assoc _ _ _).symm

lemma r_σ (y : Y) : r e (σ e y) = 0 := by
  apply e.ι_inj
  rw [ιr, ι_zero, πσ, inv_mul_cancel]

noncomputable def k (y1 y2 : Y) : A := r e (σ e y1 * σ e y2)

lemma r_mul (x y : X) : r e (x * y) = k e (e.π x) (e.π y) + r e x + r e y := by
  have : x * y = σ e (e.π x) * σ e (e.π y) * e.ι (r e x + r e y) := by
    conv_lhs => rw [decomp e x, decomp e y]
    rw [e.ι_add]
    have hc := e.central (r e x) (σ e (e.π y))
    rw [mul_assoc, ← mul_assoc (e.ι (r e x)), hc]
    simp only [mul_assoc]
  rw [this, r_mul_ι]
  unfold k
  rw [add_assoc]

lemma r_mul' (x y : X) : k e (e.π x) (e.π y) = r e (x * y) - r e x - r e y := by
  rw [r_mul]; abel

lemma k_cocycle (y1 y2 y3 : Y) :
    k e y2 y3 - k e (y1 * y2) y3 + k e y1 (y2 * y3) - k e y1 y2 = 0 := by
  obtain ⟨x1, rfl⟩ := e.π_surj y1
  obtain ⟨x2, rfl⟩ := e.π_surj y2
  obtain ⟨x3, rfl⟩ := e.π_surj y3
  rw [← map_mul e.π x1 x2, ← map_mul e.π x2 x3]
  simp only [r_mul', mul_assoc]
  abel

noncomputable def kc : cocycle2Subgroup Y A :=
  ⟨fun y1 y2 => k e y1 y2, fun x y z => k_cocycle e x y z⟩

end Ext

lemma part3 {A SE S : Type} [AddCommGroup A] [Group SE] [Group S] (hS : IsSuperperfect S)
    (ext : CentralExtension A SE S) :
      (∃! s : S →* SE, ∀ x : S, ext.π (s x) = x) ∧
      Nonempty (SE ≃* (Multiplicative A × S)) ∧
      ((∃ a : A, a ≠ 0) → ¬ IsPerfect SE) ∧
      (∀ F : GroupHomologyFunctor,
        letI : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
        letI : AddCommGroup (F.obj S) := F.instAddCommGroup S
        Nonempty (F.obj SE ≃+ (F.obj S × (F.map ext.π).ker)) ∧
        ((∃ v : F.obj S, v ≠ 0) → ∃ w : F.obj SE, w ≠ 0)) := by
  obtain ⟨β, hβ⟩ := hS.2 A (kc ext)
  have hk : ∀ x y, k ext x y = β x + β y - β (x * y) := hβ
  have hf : ∀ x y : SE, r ext (x * y) + β (ext.π (x * y)) =
      (r ext x + β (ext.π x)) + (r ext y + β (ext.π y)) := by
    intro x y; rw [r_mul, map_mul, hk]; abel
  have hsπ : ∀ y, ext.π (σ ext y * ext.ι (-β y)) = y := by
    intro y; rw [map_mul, π_ι, πσ, mul_one]
  have hsr : ∀ y, r ext (σ ext y * ext.ι (-β y)) = -β y := by
    intro y; rw [r_mul_ι, r_σ, zero_add]
  let s : S →* SE := MonoidHom.mk' (fun y => σ ext y * ext.ι (-β y)) (by
    intro y1 y2
    apply ext_eq ext
    · rw [hsπ, map_mul, hsπ, hsπ]
    · rw [hsr, r_mul, hsπ, hsπ, hsr, hsr, hk]; abel)
  have hs : ∀ y, ext.π (s y) = y := hsπ
  have hsr' : ∀ y, r ext (s y) = -β y := hsr
  have tsec : ∀ t : S →* SE, (∀ y, ext.π (t y) = y) → ∀ y1 y2,
      r ext (t (y1 * y2)) = k ext y1 y2 + r ext (t y1) + r ext (t y2) := by
    intro t ht y1 y2; rw [map_mul, r_mul, ht, ht]
  refine ⟨⟨s, hs, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    ext y
    apply ext_eq ext (by rw [ht, hs])
    have := perf_fwd hS.1 (fun y => r ext (t y) - r ext (s y))
      (by intro y1 y2; simp only [tsec t ht, tsec s hs]; abel) y
    exact sub_eq_zero.mp this
  · exact ⟨{ toFun := fun x => (Multiplicative.ofAdd (r ext x + β (ext.π x)), ext.π x)
             invFun := fun p => s p.2 * ext.ι (Multiplicative.toAdd p.1)
             left_inv := fun x => by
               apply ext_eq ext
               · rw [map_mul, π_ι, mul_one, hs]
               · rw [r_mul_ι, hsr']
                 show -β (ext.π x) + (r ext x + β (ext.π x)) = r ext x
                 abel
             right_inv := fun p => by
               refine Prod.ext ?_ ?_
               · show Multiplicative.ofAdd (r ext (s p.2 * ext.ι (Multiplicative.toAdd p.1)) +
                     β (ext.π (s p.2 * ext.ι (Multiplicative.toAdd p.1)))) = p.1
                 rw [r_mul_ι, hsr', map_mul, π_ι, mul_one, hs,show -β p.2 + Multiplicative.toAdd p.1 + β p.2 = Multiplicative.toAdd p.1 by abel]
                 rfl
               · show ext.π _ = _
                 rw [map_mul, π_ι, mul_one, hs]
             map_mul' := fun x y => Prod.ext (congrArg Multiplicative.ofAdd (hf x y)) (map_mul _ _ _) }⟩
  · rintro ⟨a, ha⟩ hP
    have h := perf_fwd hP (fun x => r ext x + β (ext.π x)) hf
    have h1 : r ext (1 * ext.ι a) + β (ext.π (1 * ext.ι a)) = 0 := h _
    have h0 : r ext 1 + β (ext.π 1) = 0 := h _
    rw [r_mul_ι, one_mul, π_ι] at h1
    rw [map_one] at h0
    apply ha
    calc a = (r ext 1 + a + β 1) - (r ext 1 + β 1) := by abel
      _ = 0 := by rw [h1, h0, sub_zero]
  · intro F
    let _ : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
    let _ : AddCommGroup (F.obj S) := F.instAddCommGroup S
    have hc : ∀ v, F.map ext.π (F.map s v) = v := by
      intro v
      rw [← F.map_comp]
      have : ext.π.comp s = MonoidHom.id S := MonoidHom.ext hs
      rw [this, F.map_id]
    refine ⟨⟨{ toFun := fun w => (F.map ext.π w, ⟨w - F.map s (F.map ext.π w),
                (F.map ext.π).mem_ker.mpr (by rw [map_sub, hc, sub_self])⟩)
               invFun := fun p => F.map s p.1 + p.2.1
               left_inv := fun w => by
                 show F.map s (F.map ext.π w) + (w - F.map s (F.map ext.π w)) = w
                 abel
               right_inv := fun p => by
                 have h1 : F.map ext.π (F.map s p.1 + p.2.1) = p.1 := by
                   rw [map_add, hc, (F.map ext.π).mem_ker.mp p.2.2, add_zero]
                 refine Prod.ext h1 (Subtype.ext ?_)
                 show F.map s p.1 + p.2.1 - F.map s (F.map ext.π (F.map s p.1 + p.2.1)) = p.2.1
                 rw [h1]; abel
               map_add' := fun w w' => by
                 refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
                 show w + w' - F.map s (F.map ext.π (w + w')) =
                   (w - F.map s (F.map ext.π w)) + (w' - F.map s (F.map ext.π w'))
                 rw [map_add, map_add]; abel }⟩, ?_⟩
    rintro ⟨v, hv⟩
    exact ⟨F.map s v, fun h => hv (by rw [← hc v, h, map_zero])⟩

lemma part2 {A S E B : Type} [AddCommGroup A] [Group S] [Group E] [AddCommGroup B]
    (hS : IsSuperperfect S) (ext : CentralExtension A S E) : Nonempty (H2 E B ≃+ (A →+ B)) := by
  have hc2 : ∀ (c : cocycle2Subgroup E B) (x y z : E),
      c.1 y z - c.1 (x * y) z + c.1 x (y * z) - c.1 x y = 0 := fun c => c.2
  have hex : ∀ c : cocycle2Subgroup E B, ∃ β : S → B,
      ∀ x y, c.1 (ext.π x) (ext.π y) = β x + β y - β (x * y) := by
    intro c
    have hcoc : (fun x y : S => c.1 (ext.π x) (ext.π y)) ∈ cocycle2Subgroup S B := by
      intro x y z
      have := hc2 c (ext.π x) (ext.π y) (ext.π z)
      simpa only [map_mul] using this
    exact hS.2 B ⟨_, hcoc⟩
  have huniq : ∀ (c : cocycle2Subgroup E B) (β β' : S → B),
      (∀ x y, c.1 (ext.π x) (ext.π y) = β x + β y - β (x * y)) →
      (∀ x y, c.1 (ext.π x) (ext.π y) = β' x + β' y - β' (x * y)) → β = β' := by
    intro c β β' h h'
    funext x
    have := perf_fwd hS.1 (fun x => β x - β' x) (by
      intro x y
      have e1 := h x y
      rw [h' x y] at e1
      rw [← sub_eq_zero]
      calc _ = (β' x + β' y - β' (x * y)) - (β x + β y - β (x * y)) := by abel
        _ = 0 := by rw [e1, sub_self]) x
    exact sub_eq_zero.mp this
  choose β hβ using hex
  have hβadd : ∀ c d, β (c + d) = β c + β d := fun c d =>
    huniq (c + d) _ _ (hβ (c + d)) (by
      intro x y
      show c.1 (ext.π x) (ext.π y) + d.1 (ext.π x) (ext.π y) = _
      rw [hβ c, hβ d]; simp only [Pi.add_apply]; abel)
  let Φ0 : cocycle2Subgroup E B → (A →+ B) := fun c =>
    AddMonoidHom.mk' (fun a => β c (ext.ι a) - c.1 1 1) (by
      intro a b
      have e1 := hβ c (ext.ι a) (ext.ι b)
      rw [π_ι, π_ι] at e1
      show β c (ext.ι (a + b)) - c.1 1 1 = (β c (ext.ι a) - c.1 1 1) + (β c (ext.ι b) - c.1 1 1)
      rw [ext.ι_add, ← sub_eq_zero]
      calc _ = c.1 1 1 - (β c (ext.ι a) + β c (ext.ι b) - β c (ext.ι a * ext.ι b)) := by abel
        _ = 0 := by rw [← e1, sub_self])
  let Φ : cocycle2Subgroup E B →+ (A →+ B) := AddMonoidHom.mk' Φ0 (by
    intro c d
    ext a
    show β (c + d) (ext.ι a) - (c.1 1 1 + d.1 1 1) = (β c (ext.ι a) - c.1 1 1) + (β d (ext.ι a) - d.1 1 1)
    rw [hβadd]; simp only [Pi.add_apply]; abel)
  have hΦ : ∀ c a, Φ c a = β c (ext.ι a) - c.1 1 1 := fun _ _ => rfl
  have hle : coboundary2Subgroup E B ≤ Φ.ker := by
    rintro c ⟨γ, hγ⟩
    rw [AddMonoidHom.mem_ker]
    ext a
    have hb : β c = fun x => γ (ext.π x) := huniq c _ _ (hβ c) (by intro x y; rw [hγ, map_mul])
    rw [hΦ, hb, hγ]
    simp only [π_ι, mul_one, AddMonoidHom.zero_apply]
    abel
  let L : H2 E B →+ (A →+ B) := QuotientAddGroup.lift (coboundary2Subgroup E B) Φ hle
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H c =>
    rw [QuotientAddGroup.lift_mk] at hq
    rw [QuotientAddGroup.eq_zero_iff]
    have hΦ0 : ∀ a, β c (ext.ι a) = c.1 1 1 := fun a => by
      have := DFunLike.congr_fun hq a
      rw [hΦ] at this
      exact sub_eq_zero.mp this
    have hc1 : ∀ x, c.1 x 1 = c.1 1 1 := by
      intro x
      have := hc2 c x 1 1
      rw [mul_one, mul_one] at this
      calc c.1 x 1 = c.1 x 1 + (c.1 1 1 - c.1 x 1 + c.1 x 1 - c.1 x 1) := by rw [this, add_zero]
        _ = c.1 1 1 := by abel
    have hfib : ∀ x a, β c (x * ext.ι a) = β c x := by
      intro x a
      have e1 := hβ c x (ext.ι a)
      rw [π_ι, hc1, hΦ0] at e1
      rw [← sub_eq_zero]
      calc _ = c.1 1 1 - (β c x + c.1 1 1 - β c (x * ext.ι a)) := by abel
        _ = 0 := by rw [← e1, sub_self]
    have hβπ : ∀ x, β c x = β c (σ ext (ext.π x)) := by
      intro x
      conv_lhs => rw [decomp ext x]
      exact hfib _ _
    refine ⟨fun e => β c (σ ext e), fun e f => ?_⟩
    have := hβ c (σ ext e) (σ ext f)
    rw [πσ, πσ] at this
    rw [this, hβπ (σ ext e * σ ext f), map_mul, πσ, πσ]
  have hsurj : Function.Surjective L := by
    intro φ
    have hcoc : (fun e f => φ (k ext e f)) ∈ cocycle2Subgroup E B := by
      intro x y z
      have h1 : φ (k ext y z - k ext (x * y) z + k ext x (y * z) - k ext x y) = 0 := by
        rw [k_cocycle, map_zero]
      simpa only [map_sub, map_add] using h1
    let c : cocycle2Subgroup E B := ⟨_, hcoc⟩
    have hb : β c = fun x => -φ (r ext x) := huniq c _ _ (hβ c) (by
      intro x y
      show φ (k ext (ext.π x) (ext.π y)) = _
      rw [r_mul']
      simp only [map_sub]
      abel)
    have hk11 : k ext 1 1 = -r ext 1 := by
      have := r_mul' ext 1 1
      rw [map_one, mul_one] at this
      rw [this]; abel
    have hrι : ∀ a, r ext (ext.ι a) = r ext 1 + a := fun a => by
      have := r_mul_ι ext 1 a
      rwa [one_mul] at this
    refine ⟨-(c : H2 E B), ?_⟩
    rw [map_neg, QuotientAddGroup.lift_mk]
    ext a
    show -(β c (ext.ι a) - φ (k ext 1 1)) = φ a
    rw [hb]
    simp only [hrι, hk11, map_add, map_neg]
    abel
  exact ⟨AddEquiv.ofBijective L ⟨hinj, hsurj⟩⟩

lemma part4 : Function.Surjective parityZMod48 ∧
      ∀ x : ZMod 48, parityZMod48 x = 0 ↔ ∃ y : ZMod 48, mulTwoZMod48 y = x := by
  constructor
  · decide +kernel
  · decide +kernel

end OMA.P_mo_273960

theorem OMA.solution : type_of% @OMA.S_mo_273960.main := by
  refine ⟨fun G _ => ⟨fun hP A _ f hf => OMA.P_mo_273960.perf_fwd hP f hf,
    fun h => OMA.P_mo_273960.perf_bwd h⟩,
    fun A S E B _ _ _ _ hS ext => OMA.P_mo_273960.part2 hS ext,
    fun A SE S _ _ _ hS ext => OMA.P_mo_273960.part3 hS ext, OMA.P_mo_273960.part4⟩
