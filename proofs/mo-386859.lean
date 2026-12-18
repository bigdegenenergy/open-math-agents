import OMAStatements.S_mo_386859
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2

open OMA.S_mo_386859

namespace OMA.P_mo_386859

open ComplexConjugate Filter Topology

def toC (z : Cpx) : ℂ := ⟨z.re, z.im⟩
def ofC (z : ℂ) : Cpx := ⟨z.re, z.im⟩

lemma ofC_toC (z : Cpx) : ofC (toC z) = z := rfl
lemma toC_ofC (z : ℂ) : toC (ofC z) = z := rfl
lemma toC_inj {a b : Cpx} (h : toC a = toC b) : a = b := by
  rw [← ofC_toC a, ← ofC_toC b, h]
lemma ofC_inj {a b : ℂ} (h : ofC a = ofC b) : a = b := by
  rw [← toC_ofC a, ← toC_ofC b, h]
lemma toC_add (a b : Cpx) : toC (Cpx.add a b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC, Cpx.add]
lemma toC_mul (a b : Cpx) : toC (Cpx.mul a b) = toC a * toC b := by
  apply Complex.ext <;> simp [toC, Cpx.mul]
lemma toC_conj (a : Cpx) : toC (Cpx.conj a) = conj (toC a) := by
  apply Complex.ext <;> simp [toC, Cpx.conj]
lemma toC_zero : toC Cpx.zero = 0 := by
  apply Complex.ext <;> simp [toC, Cpx.zero]
lemma toC_one : toC Cpx.one = 1 := by
  apply Complex.ext <;> simp [toC, Cpx.one]
lemma toC_half : toC Cpx.half = (1 / 2 : ℂ) := by
  apply Complex.ext <;> simp [toC, Cpx.half]
lemma ofC_zero : ofC 0 = Cpx.zero := by
  apply toC_inj; rw [toC_ofC, toC_zero]
lemma ofC_eq_zero {z : ℂ} : ofC z = Cpx.zero ↔ z = 0 := by
  constructor
  · intro h; have := congrArg toC h; rwa [toC_ofC, toC_zero] at this
  · intro h; rw [h, ofC_zero]

abbrev W (H : ComplexHilbert) : Type := H.Carrier

section transport
variable (H : ComplexHilbert)

instance instAdd : Add (W H) := ⟨H.add⟩
instance instZero : Zero (W H) := ⟨H.zero⟩
instance instNeg : Neg (W H) := ⟨H.neg⟩

instance instACG : AddCommGroup (W H) where
  add_assoc := H.add_assoc
  zero_add := H.zero_add
  add_zero := fun x => by
    show H.add x H.zero = x
    rw [H.add_comm]; exact H.zero_add x
  neg_add_cancel := H.neg_add_cancel
  add_comm := H.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance instSMul : SMul ℂ (W H) := ⟨fun c x => H.smul (ofC c) x⟩

instance instModule : Module ℂ (W H) := Module.ofMinimalAxioms
  (fun a x y => H.smul_add (ofC a) x y)
  (fun a b x => by
    show H.smul (ofC (a + b)) x = H.add (H.smul (ofC a) x) (H.smul (ofC b) x)
    rw [← H.add_smul]; congr 1; all_goals (apply toC_inj; rw [toC_add]))
  (fun a b x => by
    show H.smul (ofC (a * b)) x = H.smul (ofC a) (H.smul (ofC b) x)
    rw [← H.mul_smul]; congr 1; all_goals (apply toC_inj; rw [toC_mul]))
  (fun x => by
    show H.smul (ofC 1) x = x
    have : ofC 1 = Cpx.one := by apply toC_inj; rw [toC_ofC, toC_one]
    rw [this]; exact H.one_smul x)

noncomputable def core : InnerProductSpace.Core ℂ (W H) where
  inner x y := conj (toC (H.inner x y))
  conj_inner_symm x y := by
    show conj (conj (toC (H.inner y x))) = conj (toC (H.inner x y))
    rw [H.inner_conj_symm x y, toC_conj]
    simp
  re_inner_nonneg x := by
    show 0 ≤ RCLike.re (conj (toC (H.inner x x)))
    have := H.inner_self_re_nonneg x
    simpa [toC] using this
  add_left x y z := by
    show conj (toC (H.inner (H.add x y) z)) = conj (toC (H.inner x z)) + conj (toC (H.inner y z))
    rw [H.inner_add_left, toC_add, map_add]
  smul_left x y r := by
    show conj (toC (H.inner (H.smul (ofC r) x) y)) = conj r * conj (toC (H.inner x y))
    rw [H.inner_smul_left, toC_mul, toC_ofC, map_mul]
  definite x hx := by
    change conj (toC (H.inner x x)) = 0 at hx
    have h1 : (H.inner x x).re = 0 := by
      have := congrArg Complex.re hx
      simpa [toC] using this
    exact (H.inner_self_eq_zero_iff x).1 h1

noncomputable instance instNACG : NormedAddCommGroup (W H) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (W H) _ _ _ (core H)

noncomputable instance instIPS : InnerProductSpace ℂ (W H) :=
  InnerProductSpace.ofCore (core H).toCore

variable {H}

lemma inner_def (x y : W H) : inner ℂ x y = conj (toC (H.inner x y)) := rfl

lemma H_inner (x y : W H) : H.inner x y = ofC (conj (inner ℂ x y)) := by
  rw [inner_def, Complex.conj_conj, ofC_toC]

lemma H_inner_zero (x y : W H) : H.inner x y = Cpx.zero ↔ inner ℂ x y = 0 := by
  rw [H_inner, ofC_eq_zero, map_eq_zero]

lemma inner_eq_of_H {x y x' y' : W H} (h : H.inner x y = H.inner x' y') :
    inner ℂ x y = inner ℂ x' y' := by
  rw [H_inner, H_inner] at h
  have := congrArg (starRingEnd ℂ) (ofC_inj h)
  simpa using this

lemma normSq_eq (x : W H) : H.normSq x = ‖x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_def]
  show (H.inner x x).re = RCLike.re (conj (toC (H.inner x x)))
  simp [toC]

lemma sub_eq (x y : W H) : H.sub x y = x - y := by
  show H.add x (H.neg y) = x - y
  exact (sub_eq_add_neg x y).symm

lemma add_eq (x y : W H) : H.add x y = x + y := rfl
lemma zero_eq : (H.zero : W H) = 0 := rfl

lemma norm_lt_of_sq {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (h : a ^ 2 < ε ^ 2) : a < ε := by
  nlinarith

instance instComplete : CompleteSpace (W H) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨x, hx⟩ := H.complete u (by
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm] at this
    change H.normSq (H.sub (u m) (u n)) < ε
    rw [sub_eq, normSq_eq]
    calc ‖u m - u n‖ ^ 2 < (Real.sqrt ε) ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt hε.le)
  refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  change H.normSq (H.sub (u n) x) < ε ^ 2 at this
  rw [sub_eq, normSq_eq] at this
  rw [dist_eq_norm]
  exact norm_lt_of_sq (norm_nonneg _) hε this

lemma tendsto_of_conv (u : ℕ → W H) (x : W H) (h : ConvergesTo H u x) :
    Tendsto u atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [sub_eq, normSq_eq] at this
  rw [dist_eq_norm]
  exact norm_lt_of_sq (norm_nonneg _) hε this

lemma act_add' {G : Type} (R : UnitaryRep G H) (g : G) (x y : W H) :
    R.act g (x + y) = R.act g x + R.act g y := R.act_add g x y
lemma act_smul' {G : Type} (R : UnitaryRep G H) (g : G) (c : ℂ) (x : W H) :
    R.act g (c • x) = c • R.act g x := R.act_smul g (ofC c) x

lemma act_inj {G : Type} (R : UnitaryRep G H) (g : G) (x : H.Carrier)
    (h : R.act g x = H.zero) : x = H.zero := by
  have h1 := R.act_inner g x x
  rw [h] at h1
  have h0 : (H.inner H.zero H.zero).re = 0 := (H.inner_self_eq_zero_iff H.zero).2 rfl
  apply (H.inner_self_eq_zero_iff x).1
  rw [← h1]; exact h0

end transport

section part1
variable {G : Type} (S : DirectIntegralSystem G)

lemma J_add' (x y : W S.Ltilde) : S.J (x + y) = S.J x + S.J y := S.J_add x y
lemma J_smul' (c : ℂ) (x : W S.Ltilde) : S.J (c • x) = c • S.J x := S.J_smul (ofC c) x

noncomputable def Jlin : W S.Ltilde →ₗ[ℂ] W S.Ltilde where
  toFun := S.J
  map_add' := J_add' S
  map_smul' := J_smul' S

lemma J_J (h : S.Ltilde.Carrier) : S.J (S.J h) = h := by
  apply S.eval_inj
  intro y
  rw [S.eval_J, S.eval_J, S.negI_negI, S.M_involution]

lemma InL_iff (a : S.Ltilde.Carrier) : InL S a ↔ S.J a = a := by
  constructor
  · intro h
    apply S.eval_inj
    intro y
    rw [S.eval_J]
    have := h (S.negI y)
    rw [S.negI_negI] at this
    exact this
  · intro h y
    conv_rhs => rw [← h]
    rw [S.eval_J, S.negI_negI]

lemma J_inner_C (x y : W S.Ltilde) : inner ℂ (S.J x) (S.J y) = inner ℂ x y :=
  inner_eq_of_H (S.J_inner x y)

noncomputable def Jl : W S.Ltilde →ₗᵢ[ℂ] W S.Ltilde :=
  (Jlin S).isometryOfInner (J_inner_C S)

lemma Jl_apply (x : W S.Ltilde) : Jl S x = S.J x := rfl

lemma sym_eq (h : W S.Ltilde) : symmetrize S h = (1 / 2 : ℂ) • (h + S.J h) := by
  show S.Ltilde.smul Cpx.half (S.Ltilde.add h (S.J h)) = S.Ltilde.smul (ofC (1 / 2)) (h + S.J h)
  have : Cpx.half = ofC (1 / 2) := by apply toC_inj; rw [toC_ofC, toC_half]
  rw [this]; rfl

lemma sym_InL (h : W S.Ltilde) : InL S (symmetrize S h) := by
  rw [InL_iff, sym_eq, J_smul', J_add', J_J, add_comm]

lemma sym_fix (a : W S.Ltilde) (ha : InL S a) : symmetrize S a = a := by
  rw [sym_eq, (InL_iff S a).1 ha, ← two_smul ℂ a, smul_smul]
  norm_num

lemma sym_sub (x y : W S.Ltilde) : symmetrize S (x - y) = symmetrize S x - symmetrize S y := by
  rw [sym_eq, sym_eq, sym_eq, ← smul_sub]
  congr 1
  have : S.J (x - y) = S.J x - S.J y := (Jlin S).map_sub x y
  rw [this]; abel

lemma sym_norm (h : W S.Ltilde) : ‖symmetrize S h‖ ≤ ‖h‖ := by
  rw [sym_eq, norm_smul]
  have h1 : ‖S.J h‖ = ‖h‖ := (Jl S).norm_map h
  have h2 := norm_add_le h (S.J h)
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h3]
  linarith

lemma part1 : (∀ h, InL S (symmetrize S h)) ∧
      (∀ a, InL S a → symmetrize S a = a) ∧
      (∀ h, symmetrize S (symmetrize S h) = symmetrize S h) ∧
      (∀ h₁ h₂, S.Ltilde.inner (symmetrize S h₁) h₂ = S.Ltilde.inner h₁ (symmetrize S h₂)) ∧
      (∀ h, S.Ltilde.normSq (symmetrize S h) ≤ S.Ltilde.normSq h) ∧
      (∀ g h, symmetrize S (S.rep.act g h) = S.rep.act g (symmetrize S h)) ∧
      IsClosed S.Ltilde (InL S) := by
  refine ⟨sym_InL S, sym_fix S, fun h => sym_fix S _ (sym_InL S h), ?_, ?_, ?_, ?_⟩
  · intro h₁ h₂
    rw [H_inner, H_inner]
    congr 2
    have hJ : inner ℂ (S.J h₁) h₂ = inner ℂ (h₁ : W S.Ltilde) (S.J h₂) := by
      have := J_inner_C S (S.J h₁) h₂
      rw [J_J] at this
      exact this.symm
    rw [sym_eq, sym_eq, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hJ]
    simp
    left
    have : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    rw [this]
    all_goals ring
  · intro h
    rw [normSq_eq, normSq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (sym_norm S h) 2
  · intro g h
    rw [sym_eq, sym_eq, S.J_equivariant, act_smul', act_add']
  · intro u x hu hx
    have hT := tendsto_of_conv u x hx
    have hcl : _root_.IsClosed {a : W S.Ltilde | Jl S a = a} :=
      isClosed_eq (Jl S).continuous continuous_id
    have := hcl.mem_of_tendsto hT (Eventually.of_forall fun n => (InL_iff S (u n)).1 (hu n))
    exact (InL_iff S x).2 this

end part1

section part23
variable {G : Type} (S : GelbartJacquetSetup G)

lemma Phi_add' (x y : W S.Vperp) : S.Phi (x + y) = S.Phi x + S.Phi y := S.Phi_add x y
lemma Phi_smul' (c : ℂ) (x : W S.Vperp) : S.Phi (c • x) = c • S.Phi x := S.Phi_smul (ofC c) x

noncomputable def Phil : W S.Vperp →ₗ[ℂ] W S.Ltilde where
  toFun := S.Phi
  map_add' := Phi_add' S
  map_smul' := Phi_smul' S

lemma approx (a : W S.Ltilde) (ha : InL S.toDirectIntegralSystem a) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : S.Vperp.Carrier, ‖a - S.Phi F‖ ^ 2 < ε := by
  obtain ⟨h, hM, hh⟩ := S.mellin_dense a ε hε
  obtain ⟨F, hF⟩ := S.pseudo_eisenstein_formula h hM
  refine ⟨F, ?_⟩
  rw [hF]
  rw [sub_eq, normSq_eq] at hh
  have e : (a - symmetrize S.toDirectIntegralSystem h : W S.Ltilde) =
      symmetrize S.toDirectIntegralSystem (a - h) := by
    rw [sym_sub, sym_fix _ a ha]
  rw [e]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (sym_norm _ _) 2) hh

lemma part2 : (∀ a, InL S.toDirectIntegralSystem a → ∀ ε : ℝ, 0 < ε →
        ∃ F : S.Vperp.Carrier, S.Ltilde.normSq (S.Ltilde.sub a (S.Phi F)) < ε) ∧
      (∀ a, InL S.toDirectIntegralSystem a → OrthComplement S.Ltilde (InRangePhi S) a →
        a = S.Ltilde.zero) := by
  refine ⟨fun a ha ε hε => ?_, fun a ha hor => ?_⟩
  · obtain ⟨F, hF⟩ := approx S a ha ε hε
    exact ⟨F, by rw [sub_eq, normSq_eq]; exact hF⟩
  · by_contra hne
    have hne' : (a : W S.Ltilde) ≠ 0 := hne
    have hpos : 0 < ‖(a : W S.Ltilde)‖ ^ 2 := by positivity
    obtain ⟨F, hF⟩ := approx S a ha _ hpos
    have h0 : inner ℂ (a : W S.Ltilde) (S.Phi F) = 0 :=
      (H_inner_zero _ _).1 (hor _ ⟨F, rfl⟩)
    rw [@norm_sub_sq ℂ, h0] at hF
    simp at hF
    nlinarith [sq_nonneg ‖(S.Phi F : W S.Ltilde)‖]

lemma Phi_cont : Continuous (Phil S) := by
  obtain ⟨C, hC, hb⟩ := S.Phi_bounded
  apply AddMonoidHomClass.continuous_of_bound (Phil S) (Real.sqrt C)
  intro v
  have := hb v
  rw [normSq_eq, normSq_eq] at this
  show ‖S.Phi v‖ ≤ Real.sqrt C * ‖(v : W S.Vperp)‖
  rw [← Real.sqrt_sq (norm_nonneg (S.Phi v : W S.Ltilde)),
    ← Real.sqrt_sq (norm_nonneg (v : W S.Vperp)), ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt this

noncomputable abbrev Kr : Submodule ℂ (W S.Vperp) := LinearMap.ker (Phil S)

lemma Kr_closed : _root_.IsClosed ((Kr S : Submodule ℂ (W S.Vperp)) : Set (W S.Vperp)) := by
  have : ((Kr S : Submodule ℂ (W S.Vperp)) : Set (W S.Vperp)) = (Phil S) ⁻¹' {0} := by
    ext v; simp
  rw [this]
  exact isClosed_singleton.preimage (Phi_cont S)

instance Kr_complete : CompleteSpace (Kr S) := (Kr_closed S).completeSpace_coe

lemma vcont_iff (v : W S.Vperp) : Vcont S v ↔ v ∈ (Kr S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    have := (H_inner_zero _ _).1 (h u hu)
    rw [inner_eq_zero_symm]; exact this
  · intro h u hu
    rw [H_inner_zero, inner_eq_zero_symm]
    exact h u hu

lemma norm_Phi (c : W S.Vperp) (hc : c ∈ (Kr S)ᗮ) : ‖(S.Phi c : W S.Ltilde)‖ = ‖c‖ := by
  have := S.Phi_isometry_on_Vcont c ((vcont_iff S c).2 hc)
  rw [normSq_eq, normSq_eq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

noncomputable def PhiIso : (Kr S)ᗮ →ₗᵢ[ℂ] W S.Ltilde where
  toLinearMap := (Phil S).comp (Kr S)ᗮ.subtype
  norm_map' c := norm_Phi S c.1 c.2

lemma decomp (v : W S.Vperp) : ∃ y ∈ Kr S, ∃ z ∈ (Kr S)ᗮ, v = y + z :=
  (Kr S).exists_add_mem_mem_orthogonal v

lemma Phi_decomp (v : W S.Vperp) : ∃ z ∈ (Kr S)ᗮ, S.Phi z = S.Phi v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := decomp S v
  refine ⟨z, hz, ?_⟩
  rw [Phi_add']
  have : S.Phi y = 0 := hy
  rw [this, zero_add]

lemma range_eq (a : W S.Ltilde) : InRangePhi S a ↔ a ∈ Set.range (PhiIso S) := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨z, hz, hz'⟩ := Phi_decomp S v
    exact ⟨⟨z, hz⟩, hz'⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.1, rfl⟩

lemma range_closed : _root_.IsClosed (Set.range (PhiIso S)) :=
  ((PhiIso S).isometry.antilipschitz.isComplete_range
    (PhiIso S).isometry.uniformContinuous).isClosed

lemma part3 : (∀ v : S.Vperp.Carrier, ∃ w c : S.Vperp.Carrier,
        Vsp S w ∧ Vcont S c ∧ v = S.Vperp.add w c) ∧
      IsClosed S.Ltilde (InRangePhi S) ∧
      (∀ a, InL S.toDirectIntegralSystem a → ∃ v : S.Vperp.Carrier, S.Phi v = a) ∧
      (∀ a, InL S.toDirectIntegralSystem a →
        ∃ v : S.Vperp.Carrier, Vcont S v ∧ S.Phi v = a ∧
          ∀ v', Vcont S v' → S.Phi v' = a → v' = v) ∧
      (∀ v₁ v₂, Vcont S v₁ → Vcont S v₂ →
        S.Ltilde.inner (S.Phi v₁) (S.Phi v₂) = S.Vperp.inner v₁ v₂) ∧
      (∀ g v, Vcont S v → Vcont S (S.repV.act g v) ∧
        S.Phi (S.repV.act g v) = S.rep.act g (S.Phi v)) := by
  have surj : ∀ a, InL S.toDirectIntegralSystem a → ∃ v : S.Vperp.Carrier, S.Phi v = a := by
    intro a ha
    have hmem : (a : W S.Ltilde) ∈ closure (Set.range (PhiIso S)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨F, hF⟩ := approx S a ha (ε ^ 2) (by positivity)
      obtain ⟨z, hz, hz'⟩ := Phi_decomp S F
      refine ⟨S.Phi F, ⟨⟨z, hz⟩, hz'⟩, ?_⟩
      rw [dist_eq_norm]
      exact norm_lt_of_sq (norm_nonneg _) hε hF
    rw [(range_closed S).closure_eq] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c.1, hc⟩
  refine ⟨?_, ?_, surj, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨y, hy, z, hz, e⟩ := decomp S v
    exact ⟨y, z, hy, (vcont_iff S z).2 hz, e⟩
  · intro u x hu hx
    have hT := tendsto_of_conv u x hx
    rw [range_eq]
    exact (range_closed S).mem_of_tendsto hT
      (Eventually.of_forall fun n => (range_eq S (u n)).1 (hu n))
  · intro a ha
    obtain ⟨v, hv⟩ := surj a ha
    obtain ⟨z, hz, hz'⟩ := Phi_decomp S v
    refine ⟨z, (vcont_iff S z).2 hz, hz'.trans hv, fun v' hv' hv'a => ?_⟩
    have hmem : (v' - z : W S.Vperp) ∈ (Kr S)ᗮ :=
      Submodule.sub_mem _ ((vcont_iff S v').1 hv') hz
    have hn := norm_Phi S _ hmem
    have : S.Phi (v' - z : W S.Vperp) = 0 := by
      have e : S.Phi (v' - z : W S.Vperp) = S.Phi v' - S.Phi z := (Phil S).map_sub v' z
      rw [e, hv'a, hz'.trans hv, sub_self]
    rw [this, norm_zero] at hn
    exact (sub_eq_zero.1 (norm_eq_zero.1 hn.symm))
  · intro v₁ v₂ h₁ h₂
    rw [H_inner, H_inner]
    congr 2
    exact (PhiIso S).inner_map_map ⟨v₁, (vcont_iff S v₁).1 h₁⟩ ⟨v₂, (vcont_iff S v₂).1 h₂⟩
  · intro g v hv
    refine ⟨?_, S.Phi_equivariant g v⟩
    intro s hs
    obtain ⟨s', rfl⟩ := S.repV.act_surj g s
    have hs' : S.Phi s' = S.Ltilde.zero := by
      apply act_inj S.rep g
      rw [← S.Phi_equivariant]; exact hs
    rw [S.repV.act_inner]
    exact hv s' hs'

end part23

section part4

noncomputable def ofIPS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : ComplexHilbert where
  Carrier := E
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul c x := toC c • x
  inner x y := ofC (inner ℂ y x)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul x := by show toC Cpx.one • x = x; rw [toC_one, one_smul]
  mul_smul a b x := by show toC (Cpx.mul a b) • x = toC a • toC b • x; rw [toC_mul, mul_smul]
  smul_add a x y := smul_add _ _ _
  add_smul a b x := by show toC (Cpx.add a b) • x = toC a • x + toC b • x; rw [toC_add, add_smul]
  inner_add_left x y z := by
    show ofC (inner ℂ z (x + y)) = Cpx.add (ofC (inner ℂ z x)) (ofC (inner ℂ z y))
    apply toC_inj; rw [toC_add, toC_ofC, toC_ofC, toC_ofC, inner_add_right]
  inner_smul_left a x y := by
    show ofC (inner ℂ y (toC a • x)) = Cpx.mul a (ofC (inner ℂ y x))
    apply toC_inj; rw [toC_mul, toC_ofC, toC_ofC, inner_smul_right]
  inner_conj_symm x y := by
    show ofC (inner ℂ x y) = Cpx.conj (ofC (inner ℂ y x))
    apply toC_inj; rw [toC_conj, toC_ofC, toC_ofC]; exact (inner_conj_symm _ _).symm
  inner_self_re_nonneg x := by
    show 0 ≤ (inner ℂ x x).re
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simp only [RCLike.re_to_complex] at this
    rw [this]; positivity
  inner_self_im_zero x := by
    show (inner ℂ x x).im = 0
    have := inner_self_im (𝕜 := ℂ) x
    simpa using this
  inner_self_eq_zero_iff x := by
    show (inner ℂ x x).re = 0 ↔ x = 0
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simp only [RCLike.re_to_complex] at this
    rw [this]; simp
  complete u hu := by
    have key : ∀ w : E, (ofC (inner ℂ (w + -0) (w + -0))).re = ‖w‖ ^ 2 := by
      intro w
      show (inner ℂ (w + -0) (w + -0)).re = ‖w‖ ^ 2
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (w + -0)
      simp only [RCLike.re_to_complex] at this
      rw [this]; simp
    have key2 : ∀ a b : E, (ofC (inner ℂ (a + -b) (a + -b))).re = ‖a - b‖ ^ 2 := by
      intro a b
      have := key (a - b)
      simpa [sub_eq_add_neg] using this
    have hc : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε ^ 2) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m n hm hn
      change (ofC (inner ℂ (u m + -u n) (u m + -u n))).re < ε ^ 2 at this
      rw [key2] at this
      rw [dist_eq_norm]
      exact norm_lt_of_sq (norm_nonneg _) hε this
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [dist_eq_norm] at this
    change (ofC (inner ℂ (u n + -x) (u n + -x))).re < ε
    rw [key2]
    calc ‖u n - x‖ ^ 2 < (Real.sqrt ε) ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt hε.le

def trivRep (H : ComplexHilbert) : UnitaryRep Unit H where
  act _ x := x
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl
  act_inner _ _ _ := rfl
  act_surj _ y := ⟨y, rfl⟩

abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)
noncomputable abbrev HE : ComplexHilbert := ofIPS E2
noncomputable abbrev e0 : E2 := EuclideanSpace.single 0 (1 : ℂ)
noncomputable abbrev e1 : E2 := EuclideanSpace.single 1 (1 : ℂ)
noncomputable abbrev K0 : Submodule ℂ E2 := ℂ ∙ e0

lemma e0_ne : e0 ≠ 0 := by simp [e0]
lemma e1_ne : e1 ≠ 0 := by simp [e1]
lemma e0_mem : e0 ∈ K0 := Submodule.mem_span_singleton_self _
lemma e1_mem : e1 ∈ K0ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [e0, e1, EuclideanSpace.inner_single_left]

lemma R_e1 : K0.reflection e1 ≠ e1 := by
  rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg e1_mem]
  intro h
  apply e1_ne
  have h2 : (2 : ℂ) • e1 = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel e1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma Jinn (a b : E2) : ofC (inner ℂ (K0.reflection b) (K0.reflection a)) = ofC (inner ℂ b a) := by
  rw [LinearIsometryEquiv.inner_map_map]

lemma bnd (v : E2) : (ofC (inner ℂ (K0.starProjection v) (K0.starProjection v))).re ≤
    1 * (ofC (inner ℂ v v)).re := by
  show (inner ℂ (K0.starProjection v) (K0.starProjection v)).re ≤ 1 * (inner ℂ v v).re
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (K0.starProjection v)
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  simp only [RCLike.re_to_complex] at h1 h2
  rw [h1, h2, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (K0.norm_starProjection_apply_le v) 2

lemma isoP (v : E2) (hv : ∀ s : E2, K0.starProjection s = 0 → ofC (inner ℂ s v) = Cpx.zero) :
    K0.starProjection v = v := by
  have hvK : v ∈ K0 := by
    rw [← K0.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro u hu
    have := hv u ((Submodule.starProjection_apply_eq_zero_iff K0).2 hu)
    exact ofC_eq_zero.1 this
  exact (Submodule.starProjection_eq_self_iff (K := K0)).2 hvK

lemma md (x : E2) (ε : ℝ) (hε : 0 < ε) : (ofC (inner ℂ (x + -x) (x + -x))).re < ε := by
  simp [ofC, hε]

lemma pe (h : E2) : K0.starProjection h = toC Cpx.half • (h + K0.reflection h) := by
  rw [toC_half, Submodule.reflection_apply, add_sub_cancel, two_smul, ← two_smul ℂ, smul_smul]
  norm_num

lemma vc0 (s : E2) (hs : K0.starProjection s = 0) : ofC (inner ℂ s e0) = Cpx.zero := by
  have hs' : s ∈ K0ᗮ := (Submodule.starProjection_apply_eq_zero_iff K0).1 hs
  rw [Submodule.inner_left_of_mem_orthogonal e0_mem hs', ofC_zero]

noncomputable def DIS : DirectIntegralSystem Unit where
  Ltilde := HE
  rep := trivRep HE
  I := Bool
  negI := not
  negI_negI := Bool.not_not
  Fiber := E2
  eval a _ := a
  eval_inj a b h := h true
  M _ v := K0.reflection v
  M_involution _ v := K0.reflection_reflection v
  J h := K0.reflection h
  eval_J _ _ := rfl
  J_add h₁ h₂ := map_add K0.reflection h₁ h₂
  J_smul c h := map_smul K0.reflection (toC c) h
  J_inner h₁ h₂ := Jinn h₁ h₂
  J_equivariant _ _ := rfl

noncomputable def GJS : GelbartJacquetSetup Unit where
  toDirectIntegralSystem := DIS
  Vperp := HE
  repV := trivRep HE
  Phi v := K0.starProjection v
  Phi_add v w := map_add K0.starProjection v w
  Phi_smul c v := map_smul K0.starProjection (toC c) v
  Phi_equivariant _ _ := rfl
  Phi_mem_L v _ := K0.reflection_mem_subspace_eq_self (K0.starProjection_apply_mem v)
  Phi_bounded := ⟨1, zero_le_one, fun v => bnd v⟩
  Phi_isometry_on_Vcont v hv := by
    show HE.normSq (K0.starProjection v) = HE.normSq v
    rw [isoP v hv]
  MellinImages _ := True
  mellin_dense x ε hε := ⟨x, trivial, md x ε hε⟩
  pseudo_eisenstein_formula h _ := ⟨h, pe h⟩

lemma part4 : ∃ (G : Type) (S : GelbartJacquetSetup G),
      (∃ y : S.I, S.negI y ≠ y) ∧
      (∃ (y : S.I) (f : S.Fiber), S.M y f ≠ f) ∧
      (∃ v : S.Vperp.Carrier, Vsp S v ∧ v ≠ S.Vperp.zero) ∧
      (∃ v : S.Vperp.Carrier, Vcont S v ∧ v ≠ S.Vperp.zero) ∧
      (∃ a : S.Ltilde.Carrier, InL S.toDirectIntegralSystem a ∧ a ≠ S.Ltilde.zero) ∧
      (∃ h : S.Ltilde.Carrier, ¬ InL S.toDirectIntegralSystem h) := by
  refine ⟨Unit, GJS, ⟨true, by show (!true) ≠ true; decide⟩, ⟨true, e1, R_e1⟩, ⟨e1, ?_, e1_ne⟩,
    ⟨e0, ?_, e0_ne⟩, ⟨e0, fun _ => K0.reflection_mem_subspace_eq_self e0_mem, e0_ne⟩,
    ⟨e1, fun h => R_e1 (h true)⟩⟩
  · exact (Submodule.starProjection_apply_eq_zero_iff K0).2 e1_mem
  · intro s hs
    exact vc0 s hs

end part4

end OMA.P_mo_386859

theorem OMA.solution : type_of% @OMA.S_mo_386859.main := by
  refine ⟨fun G S => OMA.P_mo_386859.part1 S, fun G S => OMA.P_mo_386859.part2 S,
    fun G S => OMA.P_mo_386859.part3 S, OMA.P_mo_386859.part4⟩
