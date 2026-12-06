import OMAStatements.S_mo_302964

open OMA.S_mo_302964

namespace OMA.P_mo_302964

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing Pointwise nonZeroDivisors

section Setup

variable (K : Type*) [Field K] [NumberField K]

abbrev Adele := NumberField.AdeleRing (𝓞 K) K

abbrev Idele := (Adele K)ˣ

noncomputable def diagUnit : Kˣ →* Idele K :=
  Units.map (algebraMap K (Adele K)).toMonoidHom

def diagSubgroup : Set (Idele K) :=
  Set.range (diagUnit K)

end Setup

section Part1_ClosedDiag

variable {K : Type*} [Field K] [NumberField K]

lemma isOpen_infBall (r : ℝ) :
    IsOpen {x : InfiniteAdeleRing K | ∀ v : InfinitePlace K, ‖x v‖ < r} := by
  have h : {x : InfiniteAdeleRing K | ∀ v : InfinitePlace K, ‖x v‖ < r} =
      ⋂ v : InfinitePlace K, {x : InfiniteAdeleRing K | ‖x v‖ < r} := by
    ext x
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun v =>
    isOpen_lt (continuous_norm.comp
      (continuous_apply (A := fun w : InfinitePlace K => w.Completion) v)) continuous_const

lemma isOpen_finIntegers :
    IsOpen {x : FiniteAdeleRing (𝓞 K) K |
      ∀ v : HeightOneSpectrum (𝓞 K),
        x v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K))} := by
  exact RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _

lemma eq_zero_of_algebraMap_mem_unitBox {a : K}
    (hinf : ∀ v : InfinitePlace K, ‖(algebraMap K (InfiniteAdeleRing K) a) v‖ < 1)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      (algebraMap K (FiniteAdeleRing (𝓞 K) K) a) v ∈
        (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    a = 0 := by
  by_contra ha
  have hinf_lt : (∏ v : InfinitePlace K, v a ^ v.mult) < 1 := by
    have h1 : ∀ v : InfinitePlace K, v a ^ v.mult < 1 := by
      intro v
      have hv : v a < 1 := by
        have h := hinf v
        rw [InfiniteAdeleRing.algebraMap_apply, InfinitePlace.Completion.norm_coe] at h
        simpa using h
      have hpos : 0 ≤ v a := apply_nonneg v a
      have hm : 0 < v.mult := InfinitePlace.mult_pos
      exact pow_lt_one₀ hpos hv hm.ne'
    have h0 : ∀ v : InfinitePlace K, 0 < v a ^ v.mult := fun v =>
      pow_pos (InfinitePlace.pos_iff.mpr ha) _
    have hne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := Finset.univ_nonempty
    calc
      ∏ v : InfinitePlace K, v a ^ v.mult < ∏ _v : InfinitePlace K, (1 : ℝ) := by
        apply Finset.prod_lt_prod_of_nonempty (fun v _ => h0 v) (fun v _ => h1 v) hne
      _ = 1 := by simp
  have hfin_le : (∏ᶠ w : FinitePlace K, w a) ≤ 1 := by
    have hle : ∀ w : FinitePlace K, w a ≤ 1 := by
      intro w
      let v := w.maximalIdeal
      have hv := hfin v
      rw [FiniteAdeleRing.algebraMap_apply, SetLike.mem_coe, mem_adicCompletionIntegers] at hv
      have hne : w a = ‖FinitePlace.embedding v a‖ := (FinitePlace.norm_embedding_eq w a).symm
      rw [hne, FinitePlace.norm_def]
      have hv' : Valued.v (FinitePlace.embedding v a) ≤ 1 := hv
      have hnn : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
          (Valued.v (FinitePlace.embedding v a)) ≤ 1 := by
        have hmono : Monotone (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)) :=
          (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone
        simpa using hmono hv'
      exact_mod_cast hnn
    have hfin_supp : (fun w : FinitePlace K => w a).HasFiniteMulSupport :=
      FinitePlace.hasFiniteMulSupport ha
    rw [finprod_eq_prod _ hfin_supp]
    exact Finset.prod_le_one (fun w _ => apply_nonneg w a) (fun w _ => hle w)
  have hinf_pos : 0 < ∏ v : InfinitePlace K, v a ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr ha) _
  have hprod_lt : (∏ v : InfinitePlace K, v a ^ v.mult) * (∏ᶠ w : FinitePlace K, w a) < 1 := by
    calc
      (∏ v : InfinitePlace K, v a ^ v.mult) * (∏ᶠ w : FinitePlace K, w a)
          ≤ (∏ v : InfinitePlace K, v a ^ v.mult) * 1 :=
        mul_le_mul_of_nonneg_left hfin_le hinf_pos.le
      _ = ∏ v : InfinitePlace K, v a ^ v.mult := mul_one _
      _ < 1 := hinf_lt
  linarith [NumberField.prod_abs_eq_one ha]

lemma isClosed_range_algebraMap_adele :
    IsClosed (Set.range (algebraMap K (Adele K))) := by
  let V : Set (Adele K) :=
    {x : InfiniteAdeleRing K | ∀ v : InfinitePlace K, ‖x v‖ < (1 / 2 : ℝ)} ×ˢ
    {x : FiniteAdeleRing (𝓞 K) K |
      ∀ v : HeightOneSpectrum (𝓞 K),
        x v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K))}
  have hV_open : IsOpen V := (isOpen_infBall (1 / 2)).prod isOpen_finIntegers
  have h0V : (0 : Adele K) ∈ V := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · change ‖(0 : v.Completion)‖ < 1 / 2
      rw [norm_zero]
      norm_num
    · exact zero_mem (v.adicCompletionIntegers K)
  have : T1Space (InfiniteAdeleRing K) :=
    inferInstanceAs (T1Space ((v : InfinitePlace K) → v.Completion))
  have : T1Space (FiniteAdeleRing (𝓞 K) K) :=
    inferInstanceAs (T1Space (RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite))
  have : T1Space (Adele K) :=
    inferInstanceAs (T1Space (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hVz_open : IsOpen ((fun w : Adele K => w - z) ⁻¹' V) :=
    hV_open.preimage (continuous_id.sub continuous_const)
  have hzVz : z ∈ (fun w : Adele K => w - z) ⁻¹' V := by
    simpa [Set.mem_preimage] using h0V
  obtain ⟨y, hyV, a, rfl⟩ := mem_closure_iff.mp hz _ hVz_open hzVz
  by_contra hz_not_mem
  have hne : z ≠ algebraMap K (Adele K) a := fun h => hz_not_mem ⟨a, h.symm⟩
  have hW_open : IsOpen (((fun w : Adele K => w - z) ⁻¹' V) ∩ {algebraMap K (Adele K) a}ᶜ) :=
    hVz_open.inter isClosed_singleton.isOpen_compl
  have hzW : z ∈ ((fun w : Adele K => w - z) ⁻¹' V) ∩ {algebraMap K (Adele K) a}ᶜ :=
    ⟨hzVz, hne⟩
  obtain ⟨y', ⟨hy'V, hy'ne⟩, b, rfl⟩ := mem_closure_iff.mp hz _ hW_open hzW
  have hsub : b - a = 0 := by
    apply eq_zero_of_algebraMap_mem_unitBox
    · intro v
      have h1 := hyV.1 v
      have h2 := hy'V.1 v
      have heq : (algebraMap K (InfiniteAdeleRing K) (b - a)) v =
          ((algebraMap K (Adele K) b - z).1 v) - ((algebraMap K (Adele K) a - z).1 v) := by
        rw [map_sub]
        change (algebraMap K (InfiniteAdeleRing K) b) v - (algebraMap K (InfiniteAdeleRing K) a) v =
          ((algebraMap K (InfiniteAdeleRing K) b) v - z.1 v) -
            ((algebraMap K (InfiniteAdeleRing K) a) v - z.1 v)
        ring
      rw [heq]
      calc
        ‖(algebraMap K (Adele K) b - z).1 v - (algebraMap K (Adele K) a - z).1 v‖
            ≤ ‖(algebraMap K (Adele K) b - z).1 v‖ + ‖(algebraMap K (Adele K) a - z).1 v‖ :=
          norm_sub_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    · intro v
      have h1 := hyV.2 v
      have h2 := hy'V.2 v
      have heq : (algebraMap K (FiniteAdeleRing (𝓞 K) K) (b - a)) v =
          ((algebraMap K (Adele K) b - z).2 v) - ((algebraMap K (Adele K) a - z).2 v) := by
        rw [map_sub]
        change (algebraMap K (FiniteAdeleRing (𝓞 K) K) b) v -
            (algebraMap K (FiniteAdeleRing (𝓞 K) K) a) v =
          ((algebraMap K (FiniteAdeleRing (𝓞 K) K) b) v - z.2 v) -
            ((algebraMap K (FiniteAdeleRing (𝓞 K) K) a) v - z.2 v)
        ring
      rw [heq]
      exact sub_mem h2 h1
  have hba : b = a := sub_eq_zero.mp hsub
  exact hy'ne (by simp [hba])

lemma isClosed_diagSubgroup : IsClosed (diagSubgroup K) := by
  have hEq : diagSubgroup K = Units.val ⁻¹' Set.range (algebraMap K (Adele K)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, rfl⟩
    · rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := by
        intro h
        rw [h, map_zero] at ha
        have hx0 : (x : Adele K) = 0 := ha.symm
        have hnt : Nontrivial (Adele K) :=
          ⟨⟨(0, 0), (1, 0), fun h => zero_ne_one (congr_arg Prod.fst h)⟩⟩
        exact Units.ne_zero x hx0
      refine ⟨Units.mk0 a ha0, ?_⟩
      apply Units.ext
      exact ha
  rw [hEq]
  exact isClosed_range_algebraMap_adele.preimage Units.continuous_val

end Part1_ClosedDiag

section Part2_NormAndSection

variable {K : Type*} [Field K] [NumberField K]

noncomputable def infNorm (x : (InfiniteAdeleRing K)ˣ) : ℝ :=
  ‖(x : InfiniteAdeleRing K)‖

lemma inf_comp_pos (x : (InfiniteAdeleRing K)ˣ) (v : InfinitePlace K) :
    0 < ‖(x : InfiniteAdeleRing K) v‖ := by
  rw [norm_pos_iff]
  intro hv
  have h1 : ((x : InfiniteAdeleRing K) * x.inv) v = 1 :=
    congr_arg (fun y : InfiniteAdeleRing K => y v) x.val_inv
  change (x : InfiniteAdeleRing K) v * x.inv v = 1 at h1
  rw [hv, zero_mul] at h1
  exact zero_ne_one h1

lemma infNorm_pos (x : (InfiniteAdeleRing K)ˣ) : 0 < infNorm x := by
  rw [infNorm, InfiniteAdeleRing.norm_def]
  exact Finset.prod_pos fun v _ => pow_pos (inf_comp_pos x v) _

lemma infNorm_mul (x y : (InfiniteAdeleRing K)ˣ) : infNorm (x * y) = infNorm x * infNorm y := by
  simp only [infNorm, Units.val_mul, InfiniteAdeleRing.norm_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  change ‖(x : InfiniteAdeleRing K) v * (y : InfiniteAdeleRing K) v‖ ^ v.mult =
    ‖(x : InfiniteAdeleRing K) v‖ ^ v.mult * ‖(y : InfiniteAdeleRing K) v‖ ^ v.mult
  rw [norm_mul, mul_pow]

lemma continuous_infNorm : Continuous (infNorm (K := K)) := by
  unfold infNorm
  have h : (fun x : (InfiniteAdeleRing K)ˣ => ‖(x : InfiniteAdeleRing K)‖) =
      fun x : (InfiniteAdeleRing K)ˣ => ∏ v : InfinitePlace K, ‖(x : InfiniteAdeleRing K) v‖ ^ v.mult := rfl
  rw [h]
  refine continuous_finsetProd _ fun v _ => ?_
  have hv : Continuous (fun y : InfiniteAdeleRing K => ‖y v‖) :=
    continuous_norm.comp (continuous_apply (A := fun w : InfinitePlace K => w.Completion) v)
  exact (hv.comp Units.continuous_val).pow _

noncomputable def finNorm (x : (FiniteAdeleRing (𝓞 K) K)ˣ) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x : FiniteAdeleRing (𝓞 K) K) v‖

lemma finNorm_hasFiniteMulSupport (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (fun v : HeightOneSpectrum (𝓞 K) => ‖(x : FiniteAdeleRing (𝓞 K) K) v‖).HasFiniteMulSupport := by
  have h := (FiniteAdeleRing.isUnit_iff.mp x.isUnit).2
  rw [Function.HasFiniteMulSupport, Function.mulSupport]
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  intro h1
  apply hv
  rw [FinitePlace.norm_def, h1]
  simp

lemma finNorm_pos (x : (FiniteAdeleRing (𝓞 K) K)ˣ) : 0 < finNorm x := by
  rw [finNorm, finprod_eq_prod _ (finNorm_hasFiniteMulSupport x)]
  apply Finset.prod_pos
  intro v _
  rw [norm_pos_iff]
  exact (FiniteAdeleRing.isUnit_iff.mp x.isUnit).1 v

lemma finNorm_mul (x y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finNorm (x * y) = finNorm x * finNorm y := by
  rw [finNorm, finNorm, finNorm,
    ← finprod_mul_distrib (finNorm_hasFiniteMulSupport x) (finNorm_hasFiniteMulSupport y)]
  refine finprod_congr fun v => ?_
  change ‖(x : FiniteAdeleRing (𝓞 K) K) v * (y : FiniteAdeleRing (𝓞 K) K) v‖ =
    ‖(x : FiniteAdeleRing (𝓞 K) K) v‖ * ‖(y : FiniteAdeleRing (𝓞 K) K) v‖
  exact norm_mul _ _

def finUnitBox (K : Type*) [Field K] [NumberField K] : Set (FiniteAdeleRing (𝓞 K) K)ˣ :=
  {u | ∀ v : HeightOneSpectrum (𝓞 K), Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) = 1}

lemma isOpen_finUnitBox : IsOpen (finUnitBox K) := by
  have hEq : finUnitBox K =
      (Units.val ⁻¹' {x : FiniteAdeleRing (𝓞 K) K |
        ∀ v : HeightOneSpectrum (𝓞 K),
          x v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K))}) ∩
      ((fun u : (FiniteAdeleRing (𝓞 K) K)ˣ =>
          ((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)) ⁻¹'
        {x : FiniteAdeleRing (𝓞 K) K |
          ∀ v : HeightOneSpectrum (𝓞 K),
            x v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K))}) := by
    ext u
    simp only [finUnitBox, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      SetLike.mem_coe, mem_adicCompletionIntegers]
    constructor
    · intro h
      refine ⟨fun v => (h v).le, fun v => ?_⟩
      have hmul : (u : FiniteAdeleRing (𝓞 K) K) v *
          ((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = 1 :=
        congr_arg (fun a : FiniteAdeleRing (𝓞 K) K => a v) u.val_inv
      have hv : Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) *
          Valued.v (((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
        rw [← map_mul, hmul, map_one]
      rw [h v, one_mul] at hv
      exact hv.le
    · rintro ⟨h1, h2⟩ v
      have hmul : (u : FiniteAdeleRing (𝓞 K) K) v *
          ((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = 1 :=
        congr_arg (fun a : FiniteAdeleRing (𝓞 K) K => a v) u.val_inv
      have hv : Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) *
          Valued.v (((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
        rw [← map_mul, hmul, map_one]
      apply le_antisymm (h1 v)
      by_contra hlt
      push Not at hlt
      have hprod : Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) *
          Valued.v (((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v) < 1 := by
        calc
          Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) *
              Valued.v (((u⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v)
              ≤ Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) * 1 := by
            gcongr
            exact h2 v
          _ = Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) := mul_one _
          _ < 1 := hlt
      exact hprod.ne hv
  rw [hEq]
  exact (isOpen_finIntegers.preimage Units.continuous_val).inter
    (isOpen_finIntegers.preimage (Units.continuous_val.comp continuous_inv))

lemma finNorm_eq_one_of_mem_finUnitBox {u : (FiniteAdeleRing (𝓞 K) K)ˣ} (hu : u ∈ finUnitBox K) :
    finNorm u = 1 := by
  rw [finNorm]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  rw [FinitePlace.norm_def, hu v]
  simp

set_option maxHeartbeats 800000 in
lemma continuous_finNorm : Continuous (finNorm (K := K)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hnhds : (fun y : (FiniteAdeleRing (𝓞 K) K)ˣ => x⁻¹ * y) ⁻¹' finUnitBox K ∈ nhds x := by
    refine (isOpen_finUnitBox.preimage (continuous_const_mul x⁻¹)).mem_nhds ?_
    simp only [Set.mem_preimage, inv_mul_cancel, finUnitBox, Set.mem_ofPred_eq]
    intro v
    change Valued.v (1 : v.adicCompletion K) = 1
    exact map_one _
  have heq : (fun _ : (FiniteAdeleRing (𝓞 K) K)ˣ => finNorm x) =ᶠ[nhds x] finNorm := by
    refine Filter.mem_of_superset hnhds fun y (hy : x⁻¹ * y ∈ finUnitBox K) => ?_
    have hxy : y = x * (x⁻¹ * y) := by
      apply Units.ext
      apply FiniteAdeleRing.ext
      intro v
      have hxv : (x : FiniteAdeleRing (𝓞 K) K) v *
          ((x⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = 1 :=
        congr_arg (fun a : FiniteAdeleRing (𝓞 K) K => a v) x.val_inv
      change (y : FiniteAdeleRing (𝓞 K) K) v =
        (x : FiniteAdeleRing (𝓞 K) K) v *
          (((x⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v *
            (y : FiniteAdeleRing (𝓞 K) K) v)
      rw [← mul_assoc, hxv, one_mul]
    have hyx : finNorm y = finNorm x := by
      rw [hxy, finNorm_mul, finNorm_eq_one_of_mem_finUnitBox hy, mul_one]
    exact hyx.symm
  exact continuousAt_const.congr heq

noncomputable def ideleNorm (x : Idele K) : ℝ :=
  infNorm (MulEquiv.prodUnits x).1 * finNorm (MulEquiv.prodUnits x).2

lemma ideleNorm_pos (x : Idele K) : 0 < ideleNorm x :=
  mul_pos (infNorm_pos _) (finNorm_pos _)

lemma ideleNorm_mul (x y : Idele K) : ideleNorm (x * y) = ideleNorm x * ideleNorm y := by
  have h1 : (MulEquiv.prodUnits (x * y)).1 = (MulEquiv.prodUnits x).1 * (MulEquiv.prodUnits y).1 := by
    apply Units.ext; rfl
  have h2 : (MulEquiv.prodUnits (x * y)).2 = (MulEquiv.prodUnits x).2 * (MulEquiv.prodUnits y).2 := by
    apply Units.ext; rfl
  simp only [ideleNorm, h1, h2, infNorm_mul, finNorm_mul]
  ring

lemma ideleNorm_one : ideleNorm (K := K) 1 = 1 := by
  have h1 : ideleNorm (K := K) 1 * ideleNorm (K := K) 1 = ideleNorm (K := K) 1 := by
    rw [← ideleNorm_mul, mul_one]
  nlinarith [ideleNorm_pos (1 : Idele K)]

lemma ideleNorm_pow (x : Idele K) (n : ℕ) : ideleNorm (x ^ n) = (ideleNorm x) ^ n := by
  induction n with
  | zero => simp [ideleNorm_one]
  | succ n ih => rw [pow_succ, ideleNorm_mul, ih, pow_succ]

lemma continuous_prodUnits_fst :
    Continuous (fun x : Idele K => (MulEquiv.prodUnits x).1) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_fst.comp Units.continuous_val,
    continuous_fst.comp (Units.continuous_val.comp continuous_inv)⟩

lemma continuous_prodUnits_snd :
    Continuous (fun x : Idele K => (MulEquiv.prodUnits x).2) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_snd.comp Units.continuous_val,
    continuous_snd.comp (Units.continuous_val.comp continuous_inv)⟩

lemma continuous_prodUnits_symm :
    Continuous (MulEquiv.prodUnits.symm :
      (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ → Idele K) := by
  rw [Units.continuous_iff]
  exact ⟨(Units.continuous_val.comp continuous_fst).prodMk (Units.continuous_val.comp continuous_snd),
    ((Units.continuous_val.comp continuous_inv).comp continuous_fst).prodMk
      ((Units.continuous_val.comp continuous_inv).comp continuous_snd)⟩

lemma continuous_ideleNorm : Continuous (ideleNorm (K := K)) :=
  (continuous_infNorm.comp continuous_prodUnits_fst).mul
    (continuous_finNorm.comp continuous_prodUnits_snd)

lemma ideleNorm_diagUnit (a : Kˣ) : ideleNorm (diagUnit K a) = 1 := by
  unfold ideleNorm infNorm finNorm
  have hinf : ‖((MulEquiv.prodUnits (diagUnit K a)).1 : InfiniteAdeleRing K)‖ =
      ∏ v : InfinitePlace K, v (a : K) ^ v.mult := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    change ‖((a : K) : v.Completion)‖ = v (a : K)
    rw [InfinitePlace.Completion.norm_coe]
    simp
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ‖((MulEquiv.prodUnits (diagUnit K a)).2 : FiniteAdeleRing (𝓞 K) K) v‖) =
      ∏ᶠ w : FinitePlace K, w (a : K) := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    have h1 : ((MulEquiv.prodUnits (diagUnit K a)).2 : FiniteAdeleRing (𝓞 K) K) v =
        FinitePlace.embedding v (a : K) := rfl
    rw [h1]
    rfl
  rw [hinf, hfin]
  exact NumberField.prod_abs_eq_one a.ne_zero

noncomputable def secInfVal (r : ℝ) : InfiniteAdeleRing K :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
    (fun _ => Real.exp (r / (Module.finrank ℚ K : ℝ)),
     fun _ => ((Real.exp (r / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ))

lemma secInfVal_zero : secInfVal (K := K) 0 = 1 := by
  apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
  simp only [secInfVal, map_one, RingEquiv.apply_symm_apply, zero_div, Real.exp_zero,
    Complex.ofReal_one]
  rfl

lemma secInfVal_add (r s : ℝ) :
    secInfVal (K := K) (r + s) = secInfVal r * secInfVal s := by
  apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
  simp only [secInfVal, map_mul, RingEquiv.apply_symm_apply]
  ext v
  · simp [add_div, Real.exp_add]
  · simp [add_div, Real.exp_add]

lemma continuous_secInfVal : Continuous (secInfVal (K := K)) := by
  have hcont_symm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
    change Continuous (X := mixedEmbedding.mixedSpace K)
      (Y := (v : InfinitePlace K) → v.Completion)
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
    refine continuous_pi fun v => ?_
    by_cases hv : v.IsReal
    · have h1 : (fun p : mixedEmbedding.mixedSpace K =>
          (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm p v) =
          fun p => (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (p.1 ⟨v, hv⟩) := by
        funext p
        apply (InfinitePlace.Completion.ringEquivRealOfIsReal hv).injective
        have hp := congr_fun (congr_arg Prod.fst
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply p)) ⟨v, hv⟩
        have h2 : InfinitePlace.Completion.ringEquivRealOfIsReal hv
            ((InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (p.1 ⟨v, hv⟩)) =
            p.1 ⟨v, hv⟩ :=
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).apply_symm_apply (p.1 ⟨v, hv⟩)
        exact hp.trans h2.symm
      rw [h1]
      exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.comp
        ((continuous_apply (⟨v, hv⟩ : {w : InfinitePlace K // w.IsReal})).comp continuous_fst)
    · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
      have h1 : (fun p : mixedEmbedding.mixedSpace K =>
          (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm p v) =
          fun p => (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc).symm (p.2 ⟨v, hvc⟩) := by
        funext p
        apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc).injective
        have hp := congr_fun (congr_arg Prod.snd
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply p)) ⟨v, hvc⟩
        have h2 : InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc
            ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc).symm (p.2 ⟨v, hvc⟩)) =
            p.2 ⟨v, hvc⟩ :=
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc).apply_symm_apply (p.2 ⟨v, hvc⟩)
        exact hp.trans h2.symm
      rw [h1]
      exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc).symm.continuous.comp
        ((continuous_apply (⟨v, hvc⟩ : {w : InfinitePlace K // w.IsComplex})).comp continuous_snd)
  refine hcont_symm.comp (Continuous.prodMk ?_ ?_)
  · exact continuous_pi fun _ => Real.continuous_exp.comp (continuous_id.div_const _)
  · exact continuous_pi fun _ =>
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const _))

noncomputable def secExp (r : ℝ) : Idele K :=
  MulEquiv.prodUnits.symm
    (⟨secInfVal r, secInfVal (-r), by rw [← secInfVal_add, add_neg_cancel, secInfVal_zero],
      by rw [← secInfVal_add, neg_add_cancel, secInfVal_zero]⟩, 1)

lemma secExp_add (r s : ℝ) : secExp (K := K) (r + s) = secExp r * secExp s := by
  apply Units.ext
  exact Prod.ext (secInfVal_add r s) (mul_one (1 : FiniteAdeleRing (𝓞 K) K)).symm

lemma secExp_zero : secExp (K := K) 0 = 1 := by
  have h : secExp (K := K) 0 * secExp 0 = secExp 0 := by rw [← secExp_add, add_zero]
  exact mul_right_cancel (by rw [h, one_mul])

lemma secExp_nsmul (n : ℕ) (r : ℝ) : secExp (K := K) (n * r) = (secExp r) ^ n := by
  induction n with
  | zero => simp [secExp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, secExp_add, ih, pow_succ]

lemma continuous_secExp : Continuous (secExp (K := K)) := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_secInfVal.prodMk continuous_const
  · exact (continuous_secInfVal.comp continuous_neg).prodMk continuous_const

lemma ideleNorm_secExp (r : ℝ) : ideleNorm (K := K) (secExp r) = Real.exp r := by
  have hfin : finNorm (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) = 1 := by
    apply finNorm_eq_one_of_mem_finUnitBox
    intro v
    change Valued.v (1 : v.adicCompletion K) = 1
    exact map_one _
  rw [ideleNorm]
  change infNorm ⟨secInfVal r, _, _, _⟩ * finNorm 1 = Real.exp r
  rw [hfin, mul_one, infNorm, InfiniteAdeleRing.norm_def]
  have hnorm_v : ∀ v : InfinitePlace K,
      ‖secInfVal (K := K) r v‖ = Real.exp (r / (Module.finrank ℚ K : ℝ)) := by
    intro v
    by_cases hv : v.IsReal
    · have hp := congr_fun (congr_arg Prod.fst
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply
          (fun _ => Real.exp (r / (Module.finrank ℚ K : ℝ)),
           fun _ => ((Real.exp (r / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)))) ⟨v, hv⟩
      have h1 : InfinitePlace.Completion.isometryEquivRealOfIsReal hv (secInfVal r v) =
          Real.exp (r / (Module.finrank ℚ K : ℝ)) := hp
      have h0 : InfinitePlace.Completion.isometryEquivRealOfIsReal hv 0 = 0 :=
        map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
      rw [← (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).isometry.norm_map_of_map_zero h0,
        h1, Real.norm_of_nonneg (Real.exp_pos _).le]
    · have hvc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
      have hp := congr_fun (congr_arg Prod.snd
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply
          (fun _ => Real.exp (r / (Module.finrank ℚ K : ℝ)),
           fun _ => ((Real.exp (r / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)))) ⟨v, hvc⟩
      have h1 : InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc (secInfVal r v) =
          ((Real.exp (r / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) := hp
      have h0 : InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc 0 = 0 :=
        map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc)
      rw [← (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc).isometry.norm_map_of_map_zero h0,
        h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [hnorm_v, ← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  have hsum : (∑ v : InfinitePlace K, (v.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  calc
    ∑ v : InfinitePlace K, (v.mult : ℝ) * (r / (Module.finrank ℚ K : ℝ))
        = (∑ v : InfinitePlace K, (v.mult : ℝ)) * (r / (Module.finrank ℚ K : ℝ)) := by
      rw [Finset.sum_mul]
    _ = (Module.finrank ℚ K : ℝ) * (r / (Module.finrank ℚ K : ℝ)) := by rw [hsum]
    _ = r := mul_div_cancel₀ r hd

end Part2_NormAndSection

section Part3a_CompactFinUnitBox

variable {K : Type*} [Field K] [NumberField K]

lemma finite_residueField_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  let embInt : 𝓞 K →+* v.adicCompletionIntegers K :=
    ((FinitePlace.embedding v).comp (algebraMap (𝓞 K) K)).codRestrict
      (v.adicCompletionIntegers K) fun r => by
        rw [mem_adicCompletionIntegers, RingHom.comp_apply, FinitePlace.embedding_apply,
          valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
        exact intValuation_le_one v r
  let f : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp embInt
  have hker : v.asIdeal ≤ RingHom.ker f := by
    intro r hr
    rw [RingHom.mem_ker]
    change IsLocalRing.residue _ _ = 0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v ((algebraMap (𝓞 K) K r : v.adicCompletion K)) < 1
    rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
    exact (intValuation_lt_one_iff_dvd v r).mpr (Ideal.dvd_span_singleton.mpr hr)
  let g : 𝓞 K ⧸ v.asIdeal →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    Ideal.Quotient.lift v.asIdeal f hker
  have hg_surj : Function.Surjective g := by
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (y.1 - w) < 1} := by
      have h1 : {t : v.adicCompletion K | Valued.v t < 1} =
          {t : v.adicCompletion K | ‖t‖ < (1 : ℝ)} := by
        ext t
        simp only [Set.mem_ofPred_eq, FinitePlace.norm_def]
        have hsm := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)
        rw [← NNReal.coe_one, NNReal.coe_lt_coe,
          ← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)),
          hsm.lt_iff_lt]
      have hopen1 : IsOpen {t : v.adicCompletion K | Valued.v t < 1} := by
        rw [h1]
        exact isOpen_lt continuous_norm continuous_const
      exact hopen1.preimage (continuous_const.sub continuous_id)
    have hne : ({w : v.adicCompletion K | Valued.v (y.1 - w) < 1}).Nonempty :=
      ⟨y.1, by simp⟩
    have hdense : DenseRange (fun q : K => (q : v.adicCompletion K)) :=
      HeightOneSpectrum.denseRange_algebraMap K v
    obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen hne
    have hq_le : v.valuation K q ≤ 1 := by
      rw [← valuedAdicCompletion_eq_valuation' v q]
      have hsub : (q : v.adicCompletion K) = y.1 - (y.1 - (q : v.adicCompletion K)) := by ring
      rw [hsub]
      exact (Valuation.map_sub _ _ _).trans (max_le y.2 hq.le)
    obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v q hq_le
    have : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hd_ne : (Ideal.Quotient.mk v.asIdeal (d : 𝓞 K)) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact d.prop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 K, (d : 𝓞 K) * c - 1 ∈ v.asIdeal := by
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal (d : 𝓞 K))⁻¹
      refine ⟨c, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hc, mul_inv_cancel₀ hd_ne,
        sub_self]
    let r : 𝓞 K := n * c
    refine ⟨Ideal.Quotient.mk v.asIdeal r, ?_⟩
    change IsLocalRing.residue (v.adicCompletionIntegers K) _ =
      IsLocalRing.residue (v.adicCompletionIntegers K) y
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v ((algebraMap (𝓞 K) K r : v.adicCompletion K) - y.1) < 1
    have hqr : v.valuation K (algebraMap (𝓞 K) K r - q) < 1 := by
      have hd_val : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
        rw [valuation_of_algebraMap]
        exact (v.intValuation_eq_one_iff_mem_primeCompl d).mpr d.prop
      have hmul : (algebraMap (𝓞 K) K r - q) * algebraMap (𝓞 K) K (d : 𝓞 K) =
          algebraMap (𝓞 K) K (n * ((d : 𝓞 K) * c - 1)) := by
        rw [sub_mul, hnd]
        simp only [r, map_mul, map_sub, map_one]
        ring
      have h1 : v.valuation K (algebraMap (𝓞 K) K r - q) =
          v.valuation K (algebraMap (𝓞 K) K (n * ((d : 𝓞 K) * c - 1))) := by
        rw [← hmul, (v.valuation K).map_mul, hd_val, mul_one]
      rw [h1, valuation_of_algebraMap]
      exact (intValuation_lt_one_iff_dvd v _).mpr
        (Ideal.dvd_span_singleton.mpr (v.asIdeal.mul_mem_left n hc))
    have hsplit : (algebraMap (𝓞 K) K r : v.adicCompletion K) - y.1 =
        FinitePlace.embedding v (algebraMap (𝓞 K) K r - q) - (y.1 - (q : v.adicCompletion K)) := by
      rw [map_sub, FinitePlace.embedding_apply, FinitePlace.embedding_apply]
      ring
    rw [hsplit]
    exact Valuation.map_sub_lt _ (by rw [FinitePlace.embedding_apply, valuedAdicCompletion_eq_valuation']; exact hqr) hq
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_surjective g hg_surj

lemma compactSpace_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    CompactSpace (v.adicCompletionIntegers K) := by
  have hcomp : CompleteSpace (Valued.integer (v.adicCompletion K)) :=
    (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
  have hdvr : IsDiscreteValuationRing (Valued.integer (v.adicCompletion K)) :=
    inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K))
  have hfin : Finite (Valued.ResidueField (v.adicCompletion K)) :=
    finite_residueField_adicCompletion v
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := v.adicCompletion K)).mpr ⟨hcomp, hdvr, hfin⟩

lemma isCompact_finUnitBox : IsCompact (finUnitBox K) := by
  let UnitInt (v : HeightOneSpectrum (𝓞 K)) :=
    {y : v.adicCompletionIntegers K // Valued.v (y : v.adicCompletion K) = 1}
  have : ∀ v : HeightOneSpectrum (𝓞 K), CompactSpace (UnitInt v) := fun v => by
    have : CompactSpace (v.adicCompletionIntegers K) := compactSpace_adicCompletionIntegers v
    have hclosed : IsClosed {y : v.adicCompletionIntegers K |
        Valued.v (y : v.adicCompletion K) = 1} := by
      have hEq : {y : v.adicCompletionIntegers K | Valued.v (y : v.adicCompletion K) = 1} =
          {y : v.adicCompletionIntegers K | ‖(y : v.adicCompletion K)‖ = (1 : ℝ)} := by
        ext y
        simp only [Set.mem_ofPred_eq, FinitePlace.norm_def]
        have hsm := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)
        rw [← NNReal.coe_one, NNReal.coe_inj,
          ← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)),
          hsm.injective.eq_iff]
      rw [hEq]
      exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
    exact isCompact_iff_compactSpace.mp hclosed.isCompact
  have : CompactSpace (∀ v : HeightOneSpectrum (𝓞 K), UnitInt v) := Pi.compactSpace
  let Φ : (∀ v : HeightOneSpectrum (𝓞 K), UnitInt v) → (FiniteAdeleRing (𝓞 K) K)ˣ := fun g =>
    { val := RestrictedProduct.structureMap _ _ _ (fun v => (g v).1)
      inv := RestrictedProduct.structureMap _ _ _ (fun v => ⟨((g v).1 : v.adicCompletion K)⁻¹, by
        rw [SetLike.mem_coe, mem_adicCompletionIntegers, map_inv₀, (g v).2, inv_one]⟩)
      val_inv := by
        apply FiniteAdeleRing.ext
        intro v
        have h0 : ((g v).1 : v.adicCompletion K) ≠ 0 := by
          intro h
          have hv := (g v).2
          rw [h, map_zero] at hv
          exact zero_ne_one hv
        exact mul_inv_cancel₀ h0
      inv_val := by
        apply FiniteAdeleRing.ext
        intro v
        have h0 : ((g v).1 : v.adicCompletion K) ≠ 0 := by
          intro h
          have hv := (g v).2
          rw [h, map_zero] at hv
          exact zero_ne_one hv
        exact inv_mul_cancel₀ h0 }
  have hΦ_cont : Continuous Φ := by
    rw [Units.continuous_iff]
    constructor
    · exact RestrictedProduct.isEmbedding_structureMap.continuous.comp
        (continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v))
    · refine RestrictedProduct.isEmbedding_structureMap.continuous.comp (continuous_pi fun v => ?_)
      refine Continuous.subtype_mk ?_ _
      have h0 : ∀ g : (∀ w, UnitInt w), ((g v).1 : v.adicCompletion K) ≠ 0 := fun g => by
        intro h
        have hv := (g v).2
        rw [h, map_zero] at hv
        exact zero_ne_one hv
      exact Continuous.inv₀
        (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply v))) h0
  have hrange : Set.range Φ = finUnitBox K := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩ v
      exact (g v).2
    · intro hu
      refine ⟨fun v => ⟨⟨(u : FiniteAdeleRing (𝓞 K) K) v, (hu v).le⟩, hu v⟩, ?_⟩
      ext v
      rfl
  rw [← hrange]
  exact isCompact_range hΦ_cont

end Part3a_CompactFinUnitBox

section Part3b_CompactFinFundamental

variable {K : Type*} [Field K] [NumberField K]

noncomputable def valExp (x : (FiniteAdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  - WithZero.log (Valued.v ((x : FiniteAdeleRing (𝓞 K) K) v))

lemma valExp_eventually_zero (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, valExp x v = 0 := by
  filter_upwards [(FiniteAdeleRing.isUnit_iff.mp x.isUnit).2] with v hv
  simp [valExp, hv]

lemma valExp_mul (x y : (FiniteAdeleRing (𝓞 K) K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    valExp (x * y) v = valExp x v + valExp y v := by
  have hx : Valued.v ((x : FiniteAdeleRing (𝓞 K) K) v) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((FiniteAdeleRing.isUnit_iff.mp x.isUnit).1 v)
  have hy : Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((FiniteAdeleRing.isUnit_iff.mp y.isUnit).1 v)
  simp only [valExp, Units.val_mul]
  change -WithZero.log (Valued.v ((x : FiniteAdeleRing (𝓞 K) K) v *
    (y : FiniteAdeleRing (𝓞 K) K) v)) = _
  rw [map_mul, WithZero.log_mul hx hy, neg_add]

lemma valExp_unitEmbedding (a : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    valExp (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) v =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)) := by
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by
    intro h
    have ha0 : (a : K) = 0 := by rw [← hnd, h, map_zero, zero_div]
    exact a.ne_zero ha0
  have hval : Valued.v ((FiniteAdeleRing.unitEmbedding (𝓞 K) K a : FiniteAdeleRing (𝓞 K) K) v) =
      v.intValuation n / v.intValuation d := by
    change Valued.v ((a : K) : v.adicCompletion K) = _
    rw [valuedAdicCompletion_eq_valuation', ← hnd, map_div₀,
      valuation_of_algebraMap, valuation_of_algebraMap]
  have hcount : FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {n})).factors : ℤ) -
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {d})).factors : ℤ) := by
    have hI : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero
    have heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d)⁻¹ *
          ↑(Ideal.span {n} : Ideal (𝓞 K)) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
        ← hnd, div_eq_inv_mul]
    exact FractionalIdeal.count_well_defined K v hI heq
  rw [valExp, hval, intValuation_if_neg v hn0, intValuation_if_neg v hd0,
    ← WithZero.exp_sub, WithZero.log_exp, hcount]
  ring

noncomputable def toFracIdealVal (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ valExp x v

lemma toFracIdealVal_ne_zero (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    toFracIdealVal x ≠ 0 := by
  have hsupp : (fun v : HeightOneSpectrum (𝓞 K) =>
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ valExp x v).HasFiniteMulSupport := by
    rw [Function.HasFiniteMulSupport, Function.mulSupport]
    have h := valExp_eventually_zero x
    rw [Filter.eventually_cofinite] at h
    refine h.subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq] at hv ⊢
    intro h0
    apply hv
    rw [h0, zpow_zero]
  rw [toFracIdealVal, finprod_eq_prod _ hsupp]
  exact Finset.prod_ne_zero_iff.mpr fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

noncomputable def toFracIdeal (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (toFracIdealVal x) (toFracIdealVal_ne_zero x)

lemma toFracIdeal_mul (x y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    toFracIdeal (x * y) = toFracIdeal x * toFracIdeal y := by
  apply Units.ext
  simp only [toFracIdeal, Units.val_mul, Units.val_mk0, toFracIdealVal]
  have hx : (fun v : HeightOneSpectrum (𝓞 K) =>
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ valExp x v).HasFiniteMulSupport := by
    rw [Function.HasFiniteMulSupport, Function.mulSupport]
    have h := valExp_eventually_zero x
    rw [Filter.eventually_cofinite] at h
    exact h.subset fun v hv h0 => hv (by simp [h0])
  have hy : (fun v : HeightOneSpectrum (𝓞 K) =>
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ valExp y v).HasFiniteMulSupport := by
    rw [Function.HasFiniteMulSupport, Function.mulSupport]
    have h := valExp_eventually_zero y
    rw [Filter.eventually_cofinite] at h
    exact h.subset fun v hv h0 => hv (by simp [h0])
  rw [← finprod_mul_distrib hx hy]
  refine finprod_congr fun v => ?_
  rw [valExp_mul, zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]

lemma toFracIdeal_unitEmbedding (a : Kˣ) :
    toFracIdeal (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) =
      toPrincipalIdeal (𝓞 K) K a := by
  apply Units.ext
  rw [coe_toPrincipalIdeal (R := 𝓞 K) (K := K)]
  simp only [toFracIdeal, Units.val_mk0, toFracIdealVal]
  simp_rw [valExp_unitEmbedding]
  exact FractionalIdeal.finprod_heightOneSpectrum_factorization' K
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero)

lemma mem_finUnitBox_of_toFracIdeal_eq {x y : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (h : toFracIdeal x = toFracIdeal y) : y⁻¹ * x ∈ finUnitBox K := by
  intro v
  have hcount_x : FractionalIdeal.count K v (toFracIdealVal x) = valExp x v :=
    FractionalIdeal.count_finprod K v (valExp x) (valExp_eventually_zero x)
  have hcount_y : FractionalIdeal.count K v (toFracIdealVal y) = valExp y v :=
    FractionalIdeal.count_finprod K v (valExp y) (valExp_eventually_zero y)
  have hval_eq : toFracIdealVal x = toFracIdealVal y := congr_arg Units.val h
  have hexp : valExp x v = valExp y v := by rw [← hcount_x, ← hcount_y, hval_eq]
  have hx0 : Valued.v ((x : FiniteAdeleRing (𝓞 K) K) v) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((FiniteAdeleRing.isUnit_iff.mp x.isUnit).1 v)
  have hy0 : Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((FiniteAdeleRing.isUnit_iff.mp y.isUnit).1 v)
  have hlog : WithZero.log (Valued.v ((x : FiniteAdeleRing (𝓞 K) K) v)) =
      WithZero.log (Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v)) := by
    have := hexp
    unfold valExp at this
    omega
  have hv_eq : Valued.v ((x : FiniteAdeleRing (𝓞 K) K) v) =
      Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v) := by
    rw [← WithZero.exp_log hx0, ← WithZero.exp_log hy0, hlog]
  have hmul : ((y⁻¹ * x : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v =
      ((y⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v *
        ((x : FiniteAdeleRing (𝓞 K) K) v) := rfl
  rw [hmul, map_mul]
  have hyinv : Valued.v (((y⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v) *
      Valued.v ((y : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
    rw [← map_mul]
    have h1 : (((y⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v) *
        ((y : FiniteAdeleRing (𝓞 K) K) v) = 1 :=
      congr_arg (fun a : FiniteAdeleRing (𝓞 K) K => a v) y.inv_val
    rw [h1, map_one]
  rw [hv_eq, hyinv]

lemma exists_compact_finFundamental :
    ∃ (C_f : Set (FiniteAdeleRing (𝓞 K) K)ˣ) (B_f : ℝ),
      IsCompact C_f ∧
      (∀ x ∈ C_f, |Real.log (finNorm x)| ≤ B_f) ∧
      (∀ x ∈ C_f, ∀ u : (𝓞 K)ˣ,
        FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) * x ∈ C_f) ∧
      (∀ x : (FiniteAdeleRing (𝓞 K) K)ˣ,
        ∃ a : Kˣ, (FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ * x ∈ C_f) := by
  classical
  let φ : (FiniteAdeleRing (𝓞 K) K)ˣ → ClassGroup (𝓞 K) :=
    fun x => ClassGroup.mk K (toFracIdeal x)
  let S : Finset (ClassGroup (𝓞 K)) := Finset.univ.filter fun c => ∃ x, φ x = c
  let rep : (c : ClassGroup (𝓞 K)) → c ∈ S → (FiniteAdeleRing (𝓞 K) K)ˣ :=
    fun c hc => Classical.choose (Finset.mem_filter.mp hc).2
  have hrep : ∀ c (hc : c ∈ S), φ (rep c hc) = c :=
    fun c hc => Classical.choose_spec (Finset.mem_filter.mp hc).2
  let C_f : Set (FiniteAdeleRing (𝓞 K) K)ˣ :=
    ⋃ c ∈ S, ⋃ (hc : c ∈ S), (fun u => rep c hc * u) '' finUnitBox K
  have hCf_compact : IsCompact C_f := by
    refine S.finite_toSet.isCompact_biUnion fun c hc => ?_
    exact isCompact_iUnion fun _ => isCompact_finUnitBox.image (continuous_const.mul continuous_id)
  let B_f : ℝ := S.attach.sup' (by
    have h1 : φ 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩
    exact ⟨⟨φ 1, h1⟩, Finset.mem_attach _ _⟩)
    (fun c => |Real.log (finNorm (rep c.1 c.2))|)
  have hCf_bound : ∀ x ∈ C_f, |Real.log (finNorm x)| ≤ B_f := by
    intro x hx
    simp only [C_f, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨c, hc, _, u, hu, rfl⟩ := hx
    rw [finNorm_mul, finNorm_eq_one_of_mem_finUnitBox hu, mul_one]
    exact Finset.le_sup' (fun d : {c // c ∈ S} => |Real.log (finNorm (rep d.1 d.2))|)
      (Finset.mem_attach S ⟨c, hc⟩)
  have hCf_unit : ∀ x ∈ C_f, ∀ u : (𝓞 K)ˣ,
      FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) * x ∈ C_f := by
    intro x hx u
    simp only [C_f, Set.mem_iUnion, Set.mem_image] at hx ⊢
    obtain ⟨c, hc, _, w, hw, rfl⟩ := hx
    refine ⟨c, hc, hc,
      FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) * w,
      ?_, by rw [mul_left_comm]⟩
    intro v
    have hu_v : Valued.v (((FiniteAdeleRing.unitEmbedding (𝓞 K) K
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) : FiniteAdeleRing (𝓞 K) K)) v) = 1 := by
      change Valued.v ((algebraMap (𝓞 K) K (u : 𝓞 K) : K) : v.adicCompletion K) = 1
      rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl u.1).mpr
        (fun hmem => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit))
    have hmul_v :
        ((FiniteAdeleRing.unitEmbedding (𝓞 K) K
          (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) * w :
            (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v =
        ((FiniteAdeleRing.unitEmbedding (𝓞 K) K
          (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) : FiniteAdeleRing (𝓞 K) K) v) *
        ((w : FiniteAdeleRing (𝓞 K) K) v) := rfl
    rw [hmul_v, map_mul, hu_v, hw v, one_mul]
  have hCf_cover : ∀ x : (FiniteAdeleRing (𝓞 K) K)ˣ,
      ∃ a : Kˣ, (FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ * x ∈ C_f := by
    intro x
    have hc : φ x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩
    have hcl : ClassGroup.mk K (toFracIdeal (rep (φ x) hc)) = ClassGroup.mk K (toFracIdeal x) :=
      hrep (φ x) hc
    have hcl' := congr_arg (ClassGroup.equiv K) hcl
    rw [ClassGroup.equiv_mk, ClassGroup.equiv_mk, QuotientGroup.mk'_eq_mk'] at hcl'
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hcl'
    simp only [FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl] at ha
    have hmap : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
        Units.mapEquiv (MulEquiv.refl (FractionalIdeal (𝓞 K)⁰ K)) I = I :=
      fun I => by apply Units.ext; rfl
    rw [hmap, hmap] at ha
    refine ⟨a, ?_⟩
    simp only [C_f, Set.mem_iUnion, Set.mem_image]
    refine ⟨φ x, hc, hc, (rep (φ x) hc)⁻¹ * ((FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ * x), ?_,
      by group⟩
    apply mem_finUnitBox_of_toFracIdeal_eq
    have h1 : toFracIdeal ((FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ * x) =
        toFracIdeal (rep (φ x) hc) := by
      have hmul : toFracIdeal (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) *
          toFracIdeal ((FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ * x) =
          toFracIdeal x := by
        rw [← toFracIdeal_mul, mul_inv_cancel_left]
      rw [toFracIdeal_unitEmbedding] at hmul
      rw [← ha, mul_comm (toFracIdeal (rep (φ x) hc))] at hmul
      exact mul_left_cancel hmul
    exact h1
  exact ⟨C_f, B_f, hCf_compact, hCf_bound, hCf_unit, hCf_cover⟩

end Part3b_CompactFinFundamental

section Part3c_CompactInfFundamental

variable {K : Type*} [Field K] [NumberField K]

lemma exists_dirichlet_shift_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v : NumberField.Units.dirichletUnitTheorem.logSpace K,
      ∃ u : (𝓞 K)ˣ, ∀ w : {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
        |v w + (w.1.mult : ℝ) * Real.log (w.1 (u : K))| ≤ R := by
  classical
  let b := NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)
  let R : ℝ := ∑ i, ‖b i‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨R, hR0, fun v => ?_⟩
  let z : NumberField.Units.dirichletUnitTheorem.logSpace K :=
    ∑ i, (-⌊(b.repr v) i⌋ : ℤ) • b i
  have hz_mem : z ∈ NumberField.Units.unitLattice K := by
    apply Submodule.sum_mem
    intro i _
    have hbi : b i ∈ NumberField.Units.unitLattice K := by
      rw [NumberField.Units.basisOfIsMaxRank_apply]
      exact ⟨Additive.ofMul (NumberField.Units.fundSystem K i), trivial, rfl⟩
    exact Submodule.smul_mem _ _ hbi
  obtain ⟨u_add, _, hu_eq⟩ := hz_mem
  let u : (𝓞 K)ˣ := Additive.toMul u_add
  refine ⟨u, fun w => ?_⟩
  have hdiff : v + z = ∑ i, (Int.fract ((b.repr v) i)) • b i := by
    conv_lhs => rw [← b.sum_repr v]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul]
    congr 1
    simp [Int.fract, sub_eq_add_neg]
  have hnorm_le : ‖v + z‖ ≤ R := by
    rw [hdiff]
    calc
      ‖∑ i, Int.fract ((b.repr v) i) • b i‖
          ≤ ∑ i, ‖Int.fract ((b.repr v) i) • b i‖ := norm_sum_le _ _
      _ = ∑ i, |Int.fract ((b.repr v) i)| * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, 1 * ‖b i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
      _ = R := by simp [R]
  have hzw : z w = (w.1.mult : ℝ) * Real.log (w.1 (u : K)) := by
    rw [← hu_eq]
    rfl
  rw [← hzw]
  calc
    |v w + z w| = ‖(v + z) w‖ := by rw [Pi.add_apply, Real.norm_eq_abs]
    _ ≤ ‖v + z‖ := norm_le_pi_norm (v + z) w
    _ ≤ R := hnorm_le

omit [NumberField K] in
lemma isCompact_infAnnulus (R' : ℝ) :
    IsCompact {y : (InfiniteAdeleRing K)ˣ |
      ∀ v : InfinitePlace K,
        Real.exp (-R') ≤ ‖(y : InfiniteAdeleRing K) v‖ ∧
        ‖(y : InfiniteAdeleRing K) v‖ ≤ Real.exp R'} := by
  let A (v : InfinitePlace K) : Set v.Completion :=
    {t | Real.exp (-R') ≤ ‖t‖ ∧ ‖t‖ ≤ Real.exp R'}
  have hA_compact : ∀ v : InfinitePlace K, IsCompact (A v) := fun v => by
    by_cases hv : v.IsReal
    · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hv
      have hK : IsCompact {t : ℝ | Real.exp (-R') ≤ ‖t‖ ∧ ‖t‖ ≤ Real.exp R'} := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · exact (isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)
        · rw [Metric.isBounded_iff_subset_closedBall 0]
          exact ⟨Real.exp R', fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using ht.2⟩
      have hEq : e.symm '' {t : ℝ | Real.exp (-R') ≤ ‖t‖ ∧ ‖t‖ ≤ Real.exp R'} = A v := by
        have he0 : e 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
        have hes0 : e.symm 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hnorm : ‖e.symm t‖ = ‖t‖ := e.symm.isometry.norm_map_of_map_zero hes0 t
          simpa [A, hnorm] using ht
        · intro hx
          refine ⟨e x, ?_, e.symm_apply_apply x⟩
          have hnorm : ‖e x‖ = ‖x‖ := e.isometry.norm_map_of_map_zero he0 x
          exact ⟨by rw [hnorm]; exact hx.1, by rw [hnorm]; exact hx.2⟩
      rw [← hEq]
      exact hK.image e.symm.continuous
    · have hvc := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc
      have hK : IsCompact {t : ℂ | Real.exp (-R') ≤ ‖t‖ ∧ ‖t‖ ≤ Real.exp R'} := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · exact (isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)
        · rw [Metric.isBounded_iff_subset_closedBall 0]
          exact ⟨Real.exp R', fun t ht => by simpa [Metric.mem_closedBall, dist_zero_right] using ht.2⟩
      have hEq : e.symm '' {t : ℂ | Real.exp (-R') ≤ ‖t‖ ∧ ‖t‖ ≤ Real.exp R'} = A v := by
        have he0 : e 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc)
        have hes0 : e.symm 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc).symm
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hnorm : ‖e.symm t‖ = ‖t‖ := e.symm.isometry.norm_map_of_map_zero hes0 t
          simpa [A, hnorm] using ht
        · intro hx
          refine ⟨e x, ?_, e.symm_apply_apply x⟩
          have hnorm : ‖e x‖ = ‖x‖ := e.isometry.norm_map_of_map_zero he0 x
          exact ⟨by rw [hnorm]; exact hx.1, by rw [hnorm]; exact hx.2⟩
      rw [← hEq]
      exact hK.image e.symm.continuous
  let S : Set (InfiniteAdeleRing K) := Set.univ.pi A
  have hS_compact : IsCompact S := isCompact_univ_pi hA_compact
  have hS_ne : ∀ y ∈ S, ∀ v : InfinitePlace K, y v ≠ 0 := fun y hy v => by
    intro h0
    have hle := (hy v (Set.mem_univ v)).1
    rw [h0, norm_zero] at hle
    exact (Real.exp_pos (-R')).not_ge hle
  let ψ : S → (InfiniteAdeleRing K)ˣ := fun y =>
    { val := y.1
      inv := fun v => (y.1 v)⁻¹
      val_inv := funext fun v => mul_inv_cancel₀ (hS_ne y.1 y.2 v)
      inv_val := funext fun v => inv_mul_cancel₀ (hS_ne y.1 y.2 v) }
  have hψ_cont : Continuous ψ := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, continuous_pi fun v => ?_⟩
    exact Continuous.inv₀ ((continuous_apply v).comp continuous_subtype_val)
      (fun y => hS_ne y.1 y.2 v)
  have hrange : Set.range ψ = {y : (InfiniteAdeleRing K)ˣ |
      ∀ v : InfinitePlace K,
        Real.exp (-R') ≤ ‖(y : InfiniteAdeleRing K) v‖ ∧
        ‖(y : InfiniteAdeleRing K) v‖ ≤ Real.exp R'} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩ v
      exact hx v (Set.mem_univ v)
    · intro hy
      refine ⟨⟨(y : InfiniteAdeleRing K), fun v _ => hy v⟩, ?_⟩
      apply Units.ext
      rfl
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  rw [← hrange]
  exact isCompact_range hψ_cont

lemma exists_compact_fundamentalSet :
    ∃ C : Set (Idele K), IsCompact C ∧
      ∀ z : Idele K, ideleNorm z = 1 → z ∈ diagSubgroup K * C := by
  classical
  obtain ⟨C_f, B_f, hCf_compact, hCf_bound, hCf_unit, hCf_cover⟩ :=
    exists_compact_finFundamental (K := K)
  obtain ⟨R, hR0, hDirichlet⟩ := exists_dirichlet_shift_bound (K := K)
  let R' : ℝ := max 0 B_f + (Fintype.card (InfinitePlace K) : ℝ) * R + 1
  let C_inf : Set (InfiniteAdeleRing K)ˣ :=
    {y | ∀ v : InfinitePlace K,
      Real.exp (-R') ≤ ‖(y : InfiniteAdeleRing K) v‖ ∧
      ‖(y : InfiniteAdeleRing K) v‖ ≤ Real.exp R'}
  have hCinf_compact : IsCompact C_inf := isCompact_infAnnulus R'
  let C : Set (Idele K) := MulEquiv.prodUnits.symm '' (C_inf ×ˢ C_f)
  refine ⟨C, (hCinf_compact.prod hCf_compact).image continuous_prodUnits_symm, fun z hz => ?_⟩
  obtain ⟨a, ha_fin⟩ := hCf_cover (MulEquiv.prodUnits z).2
  let w : Idele K := (diagUnit K a)⁻¹ * z
  have hw_fin : (MulEquiv.prodUnits w).2 ∈ C_f := by
    have h1 : (MulEquiv.prodUnits w).2 =
        (FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ * (MulEquiv.prodUnits z).2 := by
      ext v
      rfl
    rw [h1]
    exact ha_fin
  have hw_norm : ideleNorm w = 1 := by
    have ha_inv : ideleNorm ((diagUnit K a)⁻¹) = 1 := by
      rw [← map_inv, ideleNorm_diagUnit]
    rw [ideleNorm_mul, ha_inv, hz, one_mul]
  let v_log : NumberField.Units.dirichletUnitTheorem.logSpace K :=
    fun v => (v.1.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits w).1 : InfiniteAdeleRing K) v.1‖
  obtain ⟨u, hu⟩ := hDirichlet v_log
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  let c : Idele K := diagUnit K uK * w
  have hc_fin : (MulEquiv.prodUnits c).2 ∈ C_f := by
    have h1 : (MulEquiv.prodUnits c).2 =
        FiniteAdeleRing.unitEmbedding (𝓞 K) K uK * (MulEquiv.prodUnits w).2 := by
      ext v
      rfl
    rw [h1]
    exact hCf_unit _ hw_fin u
  have hc_norm : ideleNorm c = 1 := by
    rw [ideleNorm_mul, ideleNorm_diagUnit, hw_norm, one_mul]
  have hc_inf_norm_log : |Real.log (infNorm (MulEquiv.prodUnits c).1)| ≤ max 0 B_f := by
    have hmul : infNorm (MulEquiv.prodUnits c).1 * finNorm (MulEquiv.prodUnits c).2 = 1 := hc_norm
    have hlog : Real.log (infNorm (MulEquiv.prodUnits c).1) =
        - Real.log (finNorm (MulEquiv.prodUnits c).2) := by
      have h1 := congr_arg Real.log hmul
      rw [Real.log_mul (infNorm_pos _).ne' (finNorm_pos _).ne', Real.log_one] at h1
      linarith
    rw [hlog, abs_neg]
    exact (hCf_bound _ hc_fin).trans (le_max_right 0 B_f)
  have hc_comp_pos : ∀ v : InfinitePlace K,
      0 < ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v‖ :=
    fun v => inf_comp_pos (MulEquiv.prodUnits c).1 v
  have hw_comp_pos : ∀ v : InfinitePlace K,
      0 < ‖((MulEquiv.prodUnits w).1 : InfiniteAdeleRing K) v‖ :=
    fun v => inf_comp_pos (MulEquiv.prodUnits w).1 v
  have hc_log_ne : ∀ v : {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀},
      |(v.1.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v.1‖| ≤ R := by
    intro v
    have hmul_v : ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v.1‖ =
        v.1 (u : K) * ‖((MulEquiv.prodUnits w).1 : InfiniteAdeleRing K) v.1‖ := by
      change ‖(algebraMap K (InfiniteAdeleRing K) (u : K)) v.1 *
        ((MulEquiv.prodUnits w).1 : InfiniteAdeleRing K) v.1‖ = _
      rw [norm_mul, InfiniteAdeleRing.algebraMap_apply, InfinitePlace.Completion.norm_coe]
      simp
    have hu_pos : 0 < v.1 (u : K) := InfinitePlace.pos_iff.mpr uK.ne_zero
    rw [hmul_v, Real.log_mul hu_pos.ne' (hw_comp_pos v.1).ne', mul_add, add_comm]
    exact hu v
  have hsum_log : ∑ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v‖ =
      Real.log (infNorm (MulEquiv.prodUnits c).1) := by
    rw [infNorm, InfiniteAdeleRing.norm_def,
      Real.log_prod fun v _ => (pow_pos (hc_comp_pos v) _).ne']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_pow]
  have hc_log_all : ∀ v : InfinitePlace K,
      |Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v‖| ≤ R' := by
    intro v
    have hmult_ge : (1 : ℝ) ≤ (v.mult : ℝ) := by
      exact_mod_cast InfinitePlace.mult_pos (w := v)
    have h1 : |Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v‖| ≤
        |(v.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) v‖| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < v.mult)]
      exact le_mul_of_one_le_left (abs_nonneg _) hmult_ge
    refine h1.trans ?_
    by_cases hv : v = NumberField.Units.dirichletUnitTheorem.w₀
    · subst hv
      have hsplit := Fintype.sum_eq_add_sum_subtype_ne
        (fun x : InfinitePlace K =>
          (x.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) x‖)
        NumberField.Units.dirichletUnitTheorem.w₀
      rw [hsum_log] at hsplit
      have hw0_eq :
          ((NumberField.Units.dirichletUnitTheorem.w₀ (K := K)).mult : ℝ) *
            Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K)
              (NumberField.Units.dirichletUnitTheorem.w₀ (K := K))‖ =
          Real.log (infNorm (MulEquiv.prodUnits c).1) -
            ∑ x : {x : InfinitePlace K // x ≠ NumberField.Units.dirichletUnitTheorem.w₀},
              (x.1.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) x.1‖ := by
        linarith
      rw [hw0_eq]
      calc
        |Real.log (infNorm (MulEquiv.prodUnits c).1) -
            ∑ x : {x : InfinitePlace K // x ≠ NumberField.Units.dirichletUnitTheorem.w₀},
              (x.1.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) x.1‖|
            ≤ |Real.log (infNorm (MulEquiv.prodUnits c).1)| +
              |∑ x : {x : InfinitePlace K // x ≠ NumberField.Units.dirichletUnitTheorem.w₀},
                (x.1.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) x.1‖| :=
          abs_sub _ _
        _ ≤ max 0 B_f +
              ∑ x : {x : InfinitePlace K // x ≠ NumberField.Units.dirichletUnitTheorem.w₀},
                |(x.1.mult : ℝ) * Real.log ‖((MulEquiv.prodUnits c).1 : InfiniteAdeleRing K) x.1‖| :=
          add_le_add hc_inf_norm_log (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ max 0 B_f +
              ∑ _x : {x : InfinitePlace K // x ≠ NumberField.Units.dirichletUnitTheorem.w₀}, R :=
          add_le_add le_rfl (Finset.sum_le_sum fun x _ => hc_log_ne x)
        _ ≤ max 0 B_f + (Fintype.card (InfinitePlace K) : ℝ) * R := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_right _ hR0
          exact_mod_cast Fintype.card_subtype_le
            (fun x : InfinitePlace K => x ≠ NumberField.Units.dirichletUnitTheorem.w₀ (K := K))
        _ ≤ R' := by linarith
    · have hle := hc_log_ne ⟨v, hv⟩
      have hcard : (1 : ℝ) ≤ (Fintype.card (InfinitePlace K) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := InfinitePlace K)
      have hR_le : R ≤ (Fintype.card (InfinitePlace K) : ℝ) * R := by
        simpa using mul_le_mul_of_nonneg_right hcard hR0
      have hB_nonneg : 0 ≤ max 0 B_f := le_max_left 0 B_f
      linarith
  have hc_inf : (MulEquiv.prodUnits c).1 ∈ C_inf := by
    intro v
    have hlog := abs_le.mp (hc_log_all v)
    constructor
    · rw [← Real.exp_log (hc_comp_pos v)]
      exact Real.exp_le_exp.mpr hlog.1
    · rw [← Real.exp_log (hc_comp_pos v)]
      exact Real.exp_le_exp.mpr hlog.2
  have hc_mem : c ∈ C := ⟨MulEquiv.prodUnits c, ⟨hc_inf, hc_fin⟩, MulEquiv.symm_apply_apply _ c⟩
  refine Set.mem_mul.mpr ⟨diagUnit K (a * uK⁻¹), ⟨a * uK⁻¹, rfl⟩, c, hc_mem, ?_⟩
  simp only [c, w, map_mul, map_inv]
  group

end Part3c_CompactInfFundamental

section Part4_MainProof

variable {K : Type*} [Field K] [NumberField K]

lemma isClosed_principal_mul_pow (p : ℕ) (hp : Nat.Prime p) :
    IsClosed
      {x : Idele K | ∃ (a : Kˣ) (y : Idele K), x = diagUnit K a * y ^ p} := by
  obtain ⟨C, hC_compact, hC_cover⟩ := exists_compact_fundamentalSet (K := K)
  let Cp : Set (Idele K) := (fun y : Idele K => y ^ p) '' C
  have hCp_compact : IsCompact Cp := hC_compact.image (continuous_pow p)
  have hDCp_closed : IsClosed (diagSubgroup K * Cp) :=
    (isClosed_diagSubgroup (K := K)).mul_right_of_isCompact hCp_compact
  let u : Idele K → Idele K := fun x => secExp (-Real.log (ideleNorm x)) * x
  have hu_cont : Continuous u := by
    refine (continuous_secExp.comp (continuous_neg.comp ?_)).mul continuous_id
    exact continuous_ideleNorm.log fun x => (ideleNorm_pos x).ne'
  have hSetEq :
      {x : Idele K | ∃ (a : Kˣ) (y : Idele K), x = diagUnit K a * y ^ p} =
        u ⁻¹' (diagSubgroup K * Cp) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_mul, diagSubgroup, Cp,
      Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨a, y, rfl⟩
      let z : Idele K := secExp (-Real.log (ideleNorm y)) * y
      have hz_norm : ideleNorm z = 1 := by
        rw [ideleNorm_mul, ideleNorm_secExp, Real.exp_neg, Real.exp_log (ideleNorm_pos y),
          inv_mul_cancel₀ (ideleNorm_pos y).ne']
      obtain ⟨d, ⟨b, rfl⟩, c, hc, hzc⟩ := Set.mem_mul.mp (hC_cover z hz_norm)
      refine ⟨diagUnit K (a * b ^ p), ⟨a * b ^ p, rfl⟩, c ^ p, ⟨c, hc, rfl⟩, ?_⟩
      have hnorm_prod : ideleNorm (diagUnit K a * y ^ p) = (ideleNorm y) ^ p := by
        rw [ideleNorm_mul, ideleNorm_diagUnit, one_mul, ideleNorm_pow]
      have hsec : secExp (K := K) (-Real.log (ideleNorm (diagUnit K a * y ^ p))) =
          (secExp (-Real.log (ideleNorm y))) ^ p := by
        rw [hnorm_prod, Real.log_pow, ← mul_neg, secExp_nsmul]
      have hu_eq : u (diagUnit K a * y ^ p) = diagUnit K a * z ^ p := by
        simp only [u, hsec, z]
        rw [mul_pow, ← mul_assoc, mul_comm ((secExp (-Real.log (ideleNorm y))) ^ p) (diagUnit K a),
          mul_assoc]
      rw [hu_eq, ← hzc, mul_pow, map_mul, map_pow, mul_assoc]
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨c, _, rfl⟩, hux⟩
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      let s : Idele K := secExp (Real.log (ideleNorm x) / (p : ℝ))
      have hsp : s ^ p = secExp (Real.log (ideleNorm x)) := by
        rw [← secExp_nsmul, mul_div_cancel₀ _ hp0]
      have hinv : secExp (K := K) (Real.log (ideleNorm x)) * secExp (-Real.log (ideleNorm x)) = 1 := by
        rw [← secExp_add, add_neg_cancel, secExp_zero]
      refine ⟨a, s * c, ?_⟩
      have hx_eq : x = secExp (Real.log (ideleNorm x)) * u x := by
        simp only [u, ← mul_assoc, hinv, one_mul]
      rw [hx_eq, ← hux, ← hsp, mul_pow, ← mul_assoc, mul_comm (s ^ p) (diagUnit K a), mul_assoc]
  rw [hSetEq]
  exact hDCp_closed.preimage hu_cont

end Part4_MainProof

end OMA.P_mo_302964

theorem OMA.solution : type_of% @OMA.S_mo_302964.main := by
  intro K _ _ p hp
  exact OMA.P_mo_302964.isClosed_principal_mul_pow (K := K) p hp
