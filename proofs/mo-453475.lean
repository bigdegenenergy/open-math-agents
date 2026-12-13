import OMAStatements.S_mo_453475
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_453475

namespace OMA.P_mo_453475

universe u
variable {H Γ : GroupObj.{u}}

instance group (G : GroupObj.{u}) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

abbrev ofGroup (A : Type u) [Group A] : GroupObj.{u} :=
  ⟨A, 1, (· * ·), Inv.inv, mul_assoc, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel⟩

def ahom (ρ : GrpAutAction Γ H) (γ : Γ.Carrier) : H.Carrier →* H.Carrier where
  toFun := ρ.act γ
  map_mul' := ρ.act_mul_elem γ
  map_one' := by
    have h := ρ.act_mul_elem γ H.one H.one
    rw [H.one_mul] at h
    have he : ρ.act γ H.one * 1 = ρ.act γ H.one * ρ.act γ H.one := by
      rw [mul_one]
      exact h
    exact (mul_left_cancel he).symm

lemma actOne (ρ : GrpAutAction Γ H) (γ : Γ.Carrier) : ρ.act γ H.one = H.one :=
  map_one (ahom ρ γ)

lemma actInv (ρ : GrpAutAction Γ H) (γ : Γ.Carrier) (h : H.Carrier) :
    ρ.act γ (H.inv h) = H.inv (ρ.act γ h) :=
  map_inv (ahom ρ γ) h

def sdpGroup (ρ : GrpAutAction Γ H) : GroupObj.{u} where
  Carrier := SdpCarrier H Γ
  one := sdpOne H Γ
  mul := sdpMul ρ
  inv := sdpInv ρ
  mul_assoc x y z := by
    simp [sdpMul, H.mul_assoc, Γ.mul_assoc, ρ.act_mul_grp, ρ.act_mul_elem]
  one_mul x := by simp [sdpMul, sdpOne, ρ.act_one, H.one_mul, Γ.one_mul]
  mul_one x := by simp [sdpMul, sdpOne, actOne, H.mul_one, Γ.mul_one]
  inv_mul x := by
    simp [sdpMul, sdpInv, sdpOne, ← ρ.act_mul_grp, Γ.inv_mul, ρ.act_one,
      ← ρ.act_mul_elem, H.inv_mul, actOne]
  mul_inv x := by
    simp [sdpMul, sdpInv, sdpOne, ← ρ.act_mul_grp, Γ.mul_inv, ρ.act_one, H.mul_inv]

lemma conj_eq (ρ : GrpAutAction Γ H) (g : H.Carrier) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ g x = (sdpGroup ρ).mul ((sdpGroup ρ).mul (g, Γ.one) x)
      ((sdpGroup ρ).inv (g, Γ.one)) := by
  have h : Γ.inv Γ.one = Γ.one := inv_one
  simp [sdpGroup, sdpMul, sdpInv, sdpConjLeft, h, ρ.act_one, Γ.one_mul, Γ.mul_one]

lemma conj_one (ρ : GrpAutAction Γ H) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ H.one x = x := by
  have h : H.inv H.one = H.one := inv_one
  simp [sdpConjLeft, h, actOne, H.one_mul, H.mul_one]

lemma conj_mul (ρ : GrpAutAction Γ H) (a b : H.Carrier) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ (H.mul a b) x = sdpConjLeft ρ a (sdpConjLeft ρ b x) := by
  have h : H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) := mul_inv_rev a b
  simp [sdpConjLeft, h, ρ.act_mul_elem, H.mul_assoc]

lemma conjDistrib {A : Type u} [Group A] (a x y : A) :
    a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group

lemma conj_hom (D : DualLeviData.{u}) {WD : GroupObj.{u}}
    {f : WD.Carrier → SdpCarrier D.Ghat D.Gamma} (hf : IsSdpHom D f) (w : D.Ghat.Carrier) :
    IsSdpHom D (fun x => sdpConjLeft D.rho w (f x)) := by
  intro x y
  simp only [hf x y, conj_eq]
  let S := sdpGroup D.rho
  let a : S.Carrier := (w,D.Gamma.one)
  exact conjDistrib (A := S.Carrier) a (f x) (f y)

variable {D : DualLeviData.{u}} {WD : GroupObj.{u}} {π : GrpHom WD D.Gamma}
variable {φ ψ χ : LParam D WD π}

lemma reflC : MhatConjugate φ φ := ⟨D.Ghat.one, D.Mhat.one_mem, fun x => (conj_one _ _).symm⟩

lemma symmC (h : MhatConjugate φ ψ) : MhatConjugate ψ φ := by
  obtain ⟨m, hm, he⟩ := h
  exact ⟨D.Ghat.inv m, D.Mhat.inv_mem hm, fun x => by
    rw [he, ← conj_mul, D.Ghat.inv_mul, conj_one]⟩

lemma transC (h₁ : MhatConjugate φ ψ) (h₂ : MhatConjugate ψ χ) : MhatConjugate φ χ := by
  obtain ⟨m, hm, he⟩ := h₁
  obtain ⟨n, hn, hf⟩ := h₂
  exact ⟨D.Ghat.mul n m, D.Mhat.mul_mem hn hm, fun x => by rw [hf, he, conj_mul]⟩

lemma cancelRight (a b : H.Carrier) : H.mul (H.mul a (H.inv b)) b = a :=
  show a * b⁻¹ * b = a by group

lemma cross (w m : H.Carrier) : H.mul (H.mul (H.mul w m) (H.inv w)) w = H.mul w m :=
  show w * m * w⁻¹ * w = w * m by group

def twist (w : D.Ghat.Carrier) (hw : IsGammaInvWeyl D w) (hm : NormalizesMhat D w)
    (φ : LParam D WD π) : LParam D WD π where
  toFun x := sdpConjLeft D.rho w (φ.toFun x)
  isHom := conj_hom D φ.isHom w
  proj_eq := φ.proj_eq
  mem_Mhat x := by
    have h := D.Mhat.mul_mem (hm _ (φ.mem_Mhat x)).1 (D.That_sub_Mhat (hw.2 (φ.toFun x).2))
    have he (a b c : D.Ghat.Carrier) : (a * b * a⁻¹) * (a * c) = a * b * c := by group
    change D.Mhat.mem (w * (φ.toFun x).1 * D.rho.act (φ.toFun x).2 (D.Ghat.inv w))
    rw [← he]
    exact h

lemma liftC {a b : D.Ghat.Carrier} (h : SameWeyl D a b)
    (ha : ∀ x, ψ.toFun x = sdpConjLeft D.rho a (φ.toFun x))
    (hb : ∀ x, χ.toFun x = sdpConjLeft D.rho b (φ.toFun x)) : MhatConjugate ψ χ :=
  ⟨_, D.That_sub_Mhat h, fun x => by rw [ha, hb, ← conj_mul, cancelRight]⟩

lemma cocycle (ρ : GrpAutAction Γ H) (w : H.Carrier) :
    IsOneCocycle ρ (twistCocycle ρ w) := by
  intro a b
  simp only [twistCocycle, ρ.act_mul_grp, ρ.act_mul_elem, actInv ρ a w]
  change w * ρ.act a (ρ.act b (H.inv w)) =
    (w * (ρ.act a w)⁻¹) * (ρ.act a w * ρ.act a (ρ.act b (H.inv w)))
  group

abbrev G : GroupObj.{0} := ofGroup (Equiv.Perm (Fin 3))
def w : G.Carrier := Equiv.swap 0 1
def a : G.Carrier := Equiv.swap 1 2

def inner : GrpAutAction G G where
  act g h := G.mul (G.mul g h) (G.inv g)
  act_one h := show 1 * h * (1 : G.Carrier)⁻¹ = h by simp
  act_mul_grp g k h := show (g * k) * h * (g * k)⁻¹ = g * (k * h * k⁻¹) * g⁻¹ by group
  act_mul_elem g h k := show g * (h * k) * g⁻¹ = (g * h * g⁻¹) * (g * k * g⁻¹) by group

def subgroup (all : Bool) : SubgroupPred G where
  mem g := all = true ∨ g = G.one
  one_mem := Or.inr rfl
  mul_mem := by
    intro x y hx hy
    rcases hx with h | rfl
    · exact Or.inl h
    · simpa only [one_mul] using hy
  inv_mem := by
    intro x hx
    rcases hx with h | rfl
    · exact Or.inl h
    · exact Or.inr (show G.inv G.one = G.one from inv_one)

abbrev exampleD (all : Bool) : DualLeviData.{0} where
  Ghat := G
  That := subgroup all
  Mhat := subgroup all
  That_sub_Mhat h := h
  Gamma := G
  rho := inner
  rho_pres_That γ := by
    rintro t (h | rfl)
    · exact Or.inl h
    · exact Or.inr (actOne inner γ)
  rho_pres_Mhat γ := by
    rintro m (h | rfl)
    · exact Or.inl h
    · exact Or.inr (actOne inner γ)

lemma trivNorm : InNormT (exampleD false) w := by
  rintro t (h | rfl)
  · cases h
  · exact ⟨Or.inr (by rw [G.mul_one, G.mul_inv]), Or.inr (by rw [G.mul_one, G.inv_mul])⟩

def proj : GrpHom (sdpGroup inner) G := ⟨Prod.snd, fun _ _ => rfl⟩
def param : LParam (exampleD true) (sdpGroup inner) proj :=
  ⟨id, fun _ _ => rfl, fun _ => rfl, fun _ => Or.inl rfl⟩

lemma failNaive : ¬ IsSdpHom (WD := sdpGroup inner) (exampleD true)
    (fun x => naiveConj w (param.toFun x)) := by
  intro h
  have he := congrArg (fun p : SdpCarrier G G => (p.1 : Equiv.Perm (Fin 3)) (0 : Fin 3)) (h (G.one, a) (w, G.one))
  exact (by decide +kernel : ¬ _) he

lemma failPres : ¬ (exampleD false).Mhat.mem (sdpConjLeft inner w (G.one, a)).1 := by
  rintro (h | h)
  · cases h
  · have he := congrArg (fun p : G.Carrier => (p : Equiv.Perm (Fin 3)) (0 : Fin 3)) h
    exact (by decide +kernel : ¬ _) he

variable {L : LeviNormalizerData.{u}}

lemma actCancel (σ : RepObj (leviGroup L)) (k : (leviGroup L).Carrier) (v : σ.Space) :
    σ.act ((leviGroup L).inv k) (σ.act k v) = v := by
  rw [← σ.act_mul, (leviGroup L).inv_mul, σ.act_one]

lemma actCancel' (σ : RepObj (leviGroup L)) (k : (leviGroup L).Carrier) (v : σ.Space) :
    σ.act k (σ.act ((leviGroup L).inv k) v) = v := by
  rw [← σ.act_mul, (leviGroup L).mul_inv, σ.act_one]

lemma repLift (n₁ n₂ : L.GF.Carrier) (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
    (h : L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁))) (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L n₁ hn₁ σ) (twistRep L n₂ hn₂ σ)) := by
  have hk : L.MF.mem (L.GF.mul (L.GF.inv n₂) n₁) := by
    have h' := (L.NF_norm_MF hn₂ (L.MF.inv_mem h)).1
    have he : n₂⁻¹ * (n₂ * n₁⁻¹)⁻¹ * n₂ = n₂⁻¹ * n₁ := by group
    change L.MF.mem (n₂⁻¹ * n₁)
    rw [← he]
    exact h'
  let k : (leviGroup L).Carrier := ⟨L.GF.mul (L.GF.inv n₂) n₁, hk⟩
  refine ⟨⟨σ.act k, σ.act ((leviGroup L).inv k), actCancel σ k, actCancel' σ k, ?_⟩⟩
  intro m v
  change {x : L.GF.Carrier // L.MF.mem x} at m
  change σ.Space at v
  let b₁ : (leviGroup L).Carrier := ⟨L.GF.mul (L.GF.mul (L.GF.inv n₁) m.1) n₁,
    (L.NF_norm_MF hn₁ m.2).1⟩
  let b₂ : (leviGroup L).Carrier := ⟨L.GF.mul (L.GF.mul (L.GF.inv n₂) m.1) n₂,
    (L.NF_norm_MF hn₂ m.2).1⟩
  change σ.act k (σ.act b₁ v) = σ.act b₂ (σ.act k v)
  rw [← σ.act_mul, ← σ.act_mul]
  congr 1
  apply Subtype.ext
  change (n₂⁻¹ * n₁) * (n₁⁻¹ * m.1 * n₁) = (n₂⁻¹ * m.1 * n₂) * (n₂⁻¹ * n₁)
  group

lemma repInner (n : L.GF.Carrier) (hn : L.NF.mem n) (hm : L.MF.mem n)
    (σ : RepObj (leviGroup L)) : Nonempty (RepIso (twistRep L n hn σ) σ) := by
  let k : (leviGroup L).Carrier := ⟨n, hm⟩
  refine ⟨⟨σ.act k, σ.act ((leviGroup L).inv k), actCancel σ k, actCancel' σ k, ?_⟩⟩
  intro m v
  change {x : L.GF.Carrier // L.MF.mem x} at m
  change σ.Space at v
  let b : (leviGroup L).Carrier := ⟨L.GF.mul (L.GF.mul (L.GF.inv n) m.1) n,
    (L.NF_norm_MF hn m.2).1⟩
  let m' : (leviGroup L).Carrier := m
  change σ.act k (σ.act b v) = σ.act m' (σ.act k v)
  rw [← σ.act_mul, ← σ.act_mul]
  congr 1
  apply Subtype.ext
  change n * (n⁻¹ * m.1 * n) = m.1 * n
  group

lemma repMul (n₁ n₂ : L.GF.Carrier) (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
    (hn : L.NF.mem (L.GF.mul n₁ n₂)) (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L (L.GF.mul n₁ n₂) hn σ)
      (twistRep L n₁ hn₁ (twistRep L n₂ hn₂ σ))) := by
  refine ⟨⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  intro m v
  change {x : L.GF.Carrier // L.MF.mem x} at m
  change σ.Space at v
  change σ.act ⟨_, (L.NF_norm_MF hn m.2).1⟩ v =
    σ.act ⟨_, (L.NF_norm_MF hn₂ (L.NF_norm_MF hn₁ m.2).1).1⟩ v
  congr 1
  apply Subtype.ext
  change (n₁ * n₂)⁻¹ * m.1 * (n₁ * n₂) = n₂⁻¹ * (n₁⁻¹ * m.1 * n₁) * n₂
  group

end OMA.P_mo_453475

open OMA.P_mo_453475

theorem OMA.solution : type_of% @OMA.S_mo_453475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H Γ ρ
    exact ⟨(sdpGroup ρ).mul_assoc, (sdpGroup ρ).one_mul, (sdpGroup ρ).mul_one,
      (sdpGroup ρ).inv_mul, (sdpGroup ρ).mul_inv, conj_eq ρ⟩
  · intro D WD π
    refine ⟨fun _ => reflC, fun _ _ => symmC, fun _ _ _ => transC, twist,
      fun _ _ _ _ _ => rfl, fun w hw => ⟨hw.2, cocycle _ w⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro w₁ w₂ hw₁ hw₂ hM₁ hM₂ h φ
      exact liftC (φ := φ) h (fun _ => rfl) (fun _ => rfl)
    · rintro w hw hm φ ψ ⟨m, hmem, h⟩
      refine ⟨_, (hm m hmem).1, fun x => ?_⟩
      change sdpConjLeft D.rho w (ψ.toFun x) =
        sdpConjLeft D.rho _ (sdpConjLeft D.rho w (φ.toFun x))
      rw [h, ← conj_mul, ← conj_mul, cross]
    · intro w₁ w₂ hw₁ hw₂ hm₁ hm₂ hw hm φ
      exact ⟨D.Ghat.one, D.Mhat.one_mem, fun x => by simp only [twist, conj_one, conj_mul]⟩
    · exact fun w hw hm h φ => ⟨w, h, fun _ => rfl⟩
    · intro w hw hm h φ x
      simp only [twist, sdpConjLeft, naiveConj, actInv, h]
  · exact ⟨exampleD true, sdpGroup inner, proj, w, ⟨fun _ _ => ⟨Or.inl rfl, Or.inl rfl⟩,
      fun _ => Or.inl rfl⟩, fun _ _ => ⟨Or.inl rfl, Or.inl rfl⟩, param,
      conj_hom _ param.isHom _, failNaive⟩
  · exact ⟨exampleD false, w, trivNorm, trivNorm,
      fun h => failPres (by
        change (subgroup false).mem (G.mul (G.mul w G.one) (inner.act a (G.inv w)))
        rw [G.mul_one]
        exact h.2 a),
      G.one, a, Or.inr rfl, failPres⟩
  · intro L
    refine ⟨repLift, repInner, repMul, ?_⟩
    intro D WD π LLC w₁ w₂ n₁ n₂ hn₁ hn₂ σ ψ₁ ψ₂ hIso hW hN h₁ h₂ h
    have hc := transC (transC (symmC (hIso _ _ (repLift n₁ n₂ hn₁ hn₂ hN σ))) h)
      (liftC hW h₁ h₂)
    exact ⟨hc, fun hi => transC (symmC (hIso _ _ hi)) hc,
      fun hr hp => hr _ _ (transC hc (symmC hp))⟩
