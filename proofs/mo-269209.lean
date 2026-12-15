import OMAStatements.S_mo_269209
import Mathlib.Tactic.Group

open OMA.S_mo_269209

namespace OMA.P_mo_269209

variable {H G : Type} [Group H] [TopologicalSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup H} {ρ : K →* G}

def restrictGauge (f : gaugeGroup K ρ) : kInvariantMaps K ρ := by
  let α : C(H, G) :=
    ⟨fun h => f.val (Quotient.mk (bundleSetoid K ρ) (h, 1)),
      f.val.continuous.comp (continuous_quotient_mk'.comp
        (continuous_id.prodMk continuous_const))⟩
  refine ⟨α, ?_⟩
  intro h k
  change f.val (Quotient.mk (bundleSetoid K ρ) (h * (k : H), 1)) =
    (ρ k)⁻¹ * f.val (Quotient.mk (bundleSetoid K ρ) (h, 1)) * ρ k
  have heq : Quotient.mk (bundleSetoid K ρ) (h * (k : H), 1) =
      Quotient.mk (bundleSetoid K ρ) (h, ρ k) :=
    Quotient.sound ⟨k, by simp [mul_assoc], by simp⟩
  rw [heq]
  have hf := f.property
  change (∀ p g, f.val (rightAct K ρ p g) = g⁻¹ * f.val p * g) at hf
  simpa [rightAct] using hf (Quotient.mk (bundleSetoid K ρ) (h, 1)) (ρ k)

theorem onPairs_respects (α : kInvariantMaps K ρ)
    (a b : H × G) (hr : (bundleSetoid K ρ).r a b) :
    a.2⁻¹ * α.val a.1 * a.2 = b.2⁻¹ * α.val b.1 * b.2 := by
  have hα := α.property
  change (∀ h (k : K), α.val (h * (k : H)) = (ρ k)⁻¹ * α.val h * ρ k) at hα
  obtain ⟨k, hh, hg⟩ := hr
  have hk : α.val (a.1 * (k : H)⁻¹) = ρ k * α.val a.1 * (ρ k)⁻¹ := by
    simpa using hα a.1 k⁻¹
  rw [hh, hg, hk]
  group

def extendInvariant (α : kInvariantMaps K ρ) : gaugeGroup K ρ := by
  let eval : H × G → G := fun x => x.2⁻¹ * α.val x.1 * x.2
  have hcont : Continuous eval :=
    (continuous_snd.inv.mul (α.val.continuous.comp continuous_fst)).mul continuous_snd
  let f : C(AssociatedBundle K ρ, G) :=
    ⟨Quotient.lift eval (onPairs_respects α),
      hcont.quotient_lift (onPairs_respects α)⟩
  refine ⟨f, ?_⟩
  intro p g
  induction p using Quotient.inductionOn with
  | _ x =>
    change (x.2 * g)⁻¹ * α.val x.1 * (x.2 * g) =
      g⁻¹ * (x.2⁻¹ * α.val x.1 * x.2) * g
    group

def gaugeEquiv : gaugeGroup K ρ ≃* kInvariantMaps K ρ where
  toFun := restrictGauge
  invFun := extendInvariant
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    induction p using Quotient.inductionOn with
    | _ x =>
      change x.2⁻¹ * f.val (Quotient.mk (bundleSetoid K ρ) (x.1, 1)) * x.2 =
        f.val (Quotient.mk (bundleSetoid K ρ) x)
      have hf := f.property
      change (∀ p g, f.val (rightAct K ρ p g) = g⁻¹ * f.val p * g) at hf
      rcases x with ⟨h, g⟩
      simpa [rightAct] using (hf (Quotient.mk (bundleSetoid K ρ) (h, 1)) g).symm
  right_inv α := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro h
    change (1 : G)⁻¹ * α.val h * 1 = α.val h
    simp
  map_mul' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro h
    rfl

end OMA.P_mo_269209

theorem OMA.solution : type_of% @OMA.S_mo_269209.main := by
  intros
  exact ⟨OMA.P_mo_269209.gaugeEquiv⟩
