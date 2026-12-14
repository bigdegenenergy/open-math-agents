import OMAStatements.S_mo_214931
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Algebra.Group.Commute.Basic

open OMA.S_mo_214931

namespace OMA.P_mo_214931

open Monoid.Coprod Multiplicative

variable {G H K : Type} [Group G] [Group H] [Group K]
variable {α β : H →* G}

theorem rel (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  apply mul_inv_eq_one.mp
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨h, rfl⟩)

def extend (f : G →* K) (t : K) (ht : ∀ h, t * f (α h) * t⁻¹ = f (β h)) :
    HNNExt α β →* K :=
  QuotientGroup.lift (hnnRel α β) (Monoid.Coprod.lift f (zpowersHom K t)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨h, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker]
    simp [ht h])

theorem extend_inl (f : G →* K) (t : K) (ht : ∀ h, t * f (α h) * t⁻¹ = f (β h))
    (g : G) : extend f t ht (hnnInl α β g) = f g := rfl

theorem extend_stable (f : G →* K) (t : K) (ht : ∀ h, t * f (α h) * t⁻¹ = f (β h)) :
    extend f t ht (hnnStable α β) = t := by
  change zpowersHom K t (ofAdd 1) = t
  simp

theorem hom_ext {f g : HNNExt α β →* K} (hi : f.comp (hnnInl α β) = g.comp (hnnInl α β))
    (ht : f (hnnStable α β) = g (hnnStable α β)) : f = g := by
  apply QuotientGroup.monoidHom_ext
  exact Monoid.Coprod.hom_ext hi (MonoidHom.ext_mint ht)

def signed (b : Bool) : ℤˣ := if b then 1 else -1

theorem reduced (w : List (Bool × G)) (hw : IsPinchFree α β w) :
    (w.map fun x => (signed x.1, x.2)).IsChain
      (fun a b => a.2 ∈ HNNExtension.toSubgroup α.range β.range a.1 → a.1 = b.1) := by
  induction w with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨a, g⟩
    cases l with
    | nil => simp
    | cons b r =>
      rcases b with ⟨b, g'⟩
      simp only [List.map_cons, List.isChain_cons_cons]
      cases a <;> cases b <;>
        simp [IsPinchFree, signed] at hw ⊢
      all_goals first | exact ih hw | exact ⟨hw.1, ih hw.2⟩

theorem extension_britton (ha : Function.Injective α) (hb : Function.Injective β) :
    Function.Injective (hnnInl α β) ∧
    ∀ (g₀ : G) (w : List (Bool × G)), w ≠ [] → IsPinchFree α β w →
      hnnInl α β g₀ * evalHNNTail α β w ∉ (hnnInl α β).range := by
  let e := (MonoidHom.ofInjective ha).symm.trans (MonoidHom.ofInjective hb)
  let T := HNNExtension G α.range β.range e
  have hrel (h : H) :
      (HNNExtension.t : T) * HNNExtension.of (α h) * HNNExtension.t⁻¹ =
        HNNExtension.of (β h) := by
    have he : ((e (MonoidHom.ofInjective ha h)) : G) = β h := by
      change ((MonoidHom.ofInjective hb ((MonoidHom.ofInjective ha).symm
        (MonoidHom.ofInjective ha h))) : G) = β h
      rw [MulEquiv.symm_apply_apply]
      rfl
    simpa only [he, MonoidHom.ofInjective_apply] using
      (HNNExtension.equiv_eq_conj (φ := e) (MonoidHom.ofInjective ha h)).symm
  let F := extend (HNNExtension.of : G →* T) HNNExtension.t hrel
  have hi (g : G) : F (hnnInl α β g) = HNNExtension.of g := extend_inl _ _ _ _
  have ht : F (hnnStable α β) = HNNExtension.t := extend_stable _ _ _
  refine ⟨fun a b hab => HNNExtension.of_injective (φ := e) (by simpa only [hi] using congrArg F hab), ?_⟩
  have eval (w : List (Bool × G)) :
      F (evalHNNTail α β w) =
        (w.map fun x => (HNNExtension.t : T) ^ ((signed x.1 : ℤˣ) : ℤ) *
          HNNExtension.of x.2).prod := by
    induction w with
    | nil => simp [evalHNNTail]
    | cons a w ih =>
      rcases a with ⟨b, g⟩
      cases b <;> simp [evalHNNTail, signed, hi, ht, ih]
  intro g₀ w hn hw
  rintro ⟨g, hg⟩
  let r : HNNExtension.NormalWord.ReducedWord G α.range β.range :=
    ⟨g₀, w.map fun x => (signed x.1, x.2), reduced w hw⟩
  have hr : r.prod e ∈ (HNNExtension.of : G →* T).range := by
    refine ⟨g, ?_⟩
    have hf := congrArg F hg
    simpa [r, HNNExtension.NormalWord.ReducedWord.prod, List.map_map, Function.comp_def, hi, eval] using hf
  exact hn (List.map_eq_nil_iff.mp (HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range e r hr))

theorem gen_pow (n : Multiplicative ℤ) : ofAdd (1 : ℤ) ^ n.toAdd = n :=
  (MonoidHom.apply_mint (Multiplicative ℤ) (MonoidHom.id _) n).symm

theorem powers (α β : H →* G) :
    ∃ π : HNNExt α β →* Multiplicative ℤ,
      Function.Surjective π ∧ (∀ g, π (hnnInl α β g) = 1) ∧
      π (hnnStable α β) = ofAdd 1 := by
  have ht (h : H) : ofAdd (1 : ℤ) * (1 : G →* Multiplicative ℤ) (α h) *
      (ofAdd (1 : ℤ))⁻¹ = (1 : G →* Multiplicative ℤ) (β h) := by simp
  let π := extend 1 (ofAdd (1 : ℤ)) ht
  have hp : π (hnnStable α β) = ofAdd 1 := extend_stable _ _ _
  refine ⟨π, fun n => ⟨(hnnStable α β) ^ n.toAdd, ?_⟩, extend_inl _ _ _, hp⟩
  rw [map_zpow, hp, gen_pow]

theorem direct (G : Type) [Group G] :
    Nonempty (HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ) := by
  let i := hnnInl (MonoidHom.id G) (MonoidHom.id G)
  let t := hnnStable (MonoidHom.id G) (MonoidHom.id G)
  let j : G →* G × Multiplicative ℤ := MonoidHom.inl _ _
  let s : G × Multiplicative ℤ := (1, ofAdd 1)
  have hs (g : G) : s * j (MonoidHom.id G g) * s⁻¹ = j (MonoidHom.id G g) := by
    simp [s, j, Prod.mul_def]
  let F := extend j s hs
  have hi (g : G) : F (i g) = j g := extend_inl _ _ _ _
  have ht : F t = s := extend_stable _ _ _
  have hc (g : G) : Commute (i g) t := by
    have h := congrArg (· * t) (rel (α := MonoidHom.id G) (β := MonoidHom.id G) g)
    exact Commute.symm (show Commute t (i g) from by simpa [Commute, SemiconjBy, i, t, mul_assoc] using h)
  let B := MonoidHom.noncommCoprod i (zpowersHom _ t) (fun g n => Commute.zpow_right (hc g) n.toAdd)
  have hl : B.comp F = MonoidHom.id _ := by
    apply hom_ext
    · refine MonoidHom.ext fun g => ?_
      change B (F (i g)) = i g
      rw [hi]
      change i g * t ^ (0 : ℤ) = i g
      simp only [zpow_zero, mul_one]
    · change B (F t) = t
      rw [ht]
      change i 1 * t ^ (1 : ℤ) = t
      simp
  have hr (x : G × Multiplicative ℤ) : F (B x) = x := by
    rcases x with ⟨g, n⟩
    change F (i g * t ^ n.toAdd) = (g, n)
    simp [hi, ht, j, s, Prod.mul_def, gen_pow]
  have hleft : Function.LeftInverse B F := fun x => DFunLike.congr_fun hl x
  exact ⟨MulEquiv.ofBijective F ⟨hleft.injective, fun x => ⟨B x, hr x⟩⟩⟩

end OMA.P_mo_214931

open OMA.P_mo_214931

theorem OMA.solution : type_of% @OMA.S_mo_214931.main := by
  refine ⟨?_, fun _ _ _ _ _ _ => extension_britton, ?_, direct⟩
  · intro G H _ _ α β
    refine ⟨rel, ?_⟩
    intro K _ f t ht
    refine ⟨extend f t ht, ⟨MonoidHom.ext (extend_inl f t ht), extend_stable f t ht⟩, ?_⟩
    rintro F ⟨hi, hs⟩
    exact OMA.P_mo_214931.hom_ext (hi.trans (MonoidHom.ext (extend_inl f t ht)).symm)
      (hs.trans (extend_stable f t ht).symm)
  · intro G H _ _ α β
    obtain ⟨π, hp, hi, ht⟩ := powers α β
    refine ⟨⟨π, hp, hi, ht⟩, fun _ _ n => ⟨?_, ?_⟩⟩
    · rintro ⟨g, hg⟩
      have h := congrArg π hg
      rw [hi, map_zpow, ht, show Multiplicative.ofAdd (1 : ℤ) ^ n =
        Multiplicative.ofAdd n from gen_pow (Multiplicative.ofAdd n)] at h
      exact congrArg Multiplicative.toAdd h.symm
    · rintro rfl
      exact ⟨1, by simp⟩
