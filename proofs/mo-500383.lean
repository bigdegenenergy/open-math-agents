import OMAStatements.S_mo_500383
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_500383 Set MeasureTheory NormedSpace Filter Topology

namespace OMA.P_mo_500383

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m n : ℕ} {M : Set (E m)} {Y : Type*} [TopologicalSpace Y]

lemma continuous_average [FirstCountableTopology Y] (g : Y × ℝ → E m) (hg : Continuous g) :
    Continuous (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨B, hB⟩ := (isCompact_Icc.image
    ((hg.comp (continuous_const.prodMk continuous_id)).norm)).bddAbove
  obtain ⟨u, v, hu, _, hy, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := y)) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isOpen_lt hg.norm continuous_const (g := fun _ => B + 1)) (by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      have : x = y := hx
      subst x
      exact lt_of_le_of_lt (hB ⟨t, ht, rfl⟩) (lt_add_one B))
  apply continuousAt_of_dominated (bound := fun _ => B + 1)
  · exact Eventually.of_forall fun x =>
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hu.mem_nhds (hy (mem_singleton y))] with x hx
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht => (huv (show (x,t) ∈ u ×ˢ v from ⟨hx,hv ht⟩)).le
  · exact integrableOn_const isCompact_Icc.measure_ne_top
  · exact Eventually.of_forall fun t =>
      (hg.comp (continuous_id.prodMk continuous_const)).continuousAt

noncomputable def avg (f : Y → E m → E m) (y : Y) (x w v : E m) : E m :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (f y) (w + t • (x - w)) v

lemma avg_secant {f : Y → E m → E m} {y : Y}
    (hd : ∀ x, DifferentiableAt ℝ (f y) x) (hc : Continuous (fderiv ℝ (f y)))
    {x w v : E m} {r : ℝ} (h : r • v = x - w) :
    r • avg f y x w v = f y x - f y w := by
  rw [avg, ← intervalIntegral.integral_smul]
  simp_rw [← map_smul, h]
  have hp : Continuous (fun t : ℝ => w + t • (x - w)) := by fun_prop
  have hd' : Continuous (fun t : ℝ => fderiv ℝ (f y) (w + t • (x - w)) (x - w)) :=
    (hc.clm_apply continuous_const).comp hp
  have hcurve (t : ℝ) : HasDerivAt (fun s : ℝ => w + s • (x - w)) (x - w) t := by
    simpa only [one_smul] using
      (HasDerivAt.smul_const (hasDerivAt_id' t) (x - w)).const_add w
  have hcomp (t : ℝ) : HasDerivAt (fun s : ℝ => f y (w + s • (x - w)))
      (fderiv ℝ (f y) (w + t • (x - w)) (x - w)) t :=
    (hd (w + t • (x - w))).hasFDerivAt.comp_hasDerivAt t (hcurve t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hcomp t) (hd'.intervalIntegrable 0 1)
  simpa [add_comm w] using hi

noncomputable def liftConf (c : Conf M n) : SinhaCompact M n :=
  ⟨sinhaEmbed M n c, subset_closure (mem_range_self c)⟩

lemma dense_lift : DenseRange (liftConf (M := M) (n := n)) := by
  intro z
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  rw [← Set.range_comp]
  exact z.property

lemma secant (z : SinhaCompact M n) (p : PairIdx n) :
    ‖(z.1.1 p.1.1 : E m) - z.1.1 p.1.2‖ • (z.1.2 p : E m) =
      (z.1.1 p.1.1 : E m) - z.1.1 p.1.2 := by
  refine dense_lift.induction_on (p := fun w : SinhaCompact M n =>
    ‖(w.1.1 p.1.1 : E m) - (w.1.1 p.1.2 : E m)‖ • (w.1.2 p : E m) =
      (w.1.1 p.1.1 : E m) - (w.1.1 p.1.2 : E m)) z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro c
  exact norm_smul_normalize _

structure Motion (M : Set (E m)) (Y : Type*) [TopologicalSpace Y] where
  f : Y → E m → E m
  cont : Continuous (fun q : Y × E m => f q.1 q.2)
  diff : ∀ y x, DifferentiableAt ℝ (f y) x
  deriv_cont : Continuous (fun q : Y × E m => fderiv ℝ (f q.1) q.2)
  inj : ∀ y, Function.Injective (f y)
  deriv_inj : ∀ y x, Function.Injective (fderiv ℝ (f y) x)
  mem : ∀ y x, x ∈ M → f y x ∈ M

namespace Motion

variable [FirstCountableTopology Y] (F : Motion M Y)

noncomputable abbrev raw (q : Y × SinhaCompact M n) (p : PairIdx n) : E m :=
  avg F.f q.1 (q.2.1.1 p.1.1) (q.2.1.1 p.1.2) (q.2.1.2 p)

lemma raw_cont (p : PairIdx n) : Continuous (fun q : Y × SinhaCompact M n => F.raw q p) := by
  let g (s : (Y × SinhaCompact M n) × ℝ) :=
    fderiv ℝ (F.f s.1.1) ((s.1.2.1.1 p.1.2 : E m) +
      s.2 • ((s.1.2.1.1 p.1.1 : E m) - s.1.2.1.1 p.1.2)) (s.1.2.1.2 p : E m)
  refine continuous_average g ?_
  dsimp [g]
  have hc : Continuous (fun s : (Y × SinhaCompact M n) × ℝ =>
    (s.1.1, (s.1.2.1.1 p.1.2 : E m) + s.2 • ((s.1.2.1.1 p.1.1 : E m) -
      s.1.2.1.1 p.1.2))) := by fun_prop
  exact (F.deriv_cont.comp hc).clm_apply (by fun_prop)

lemma raw_secant (q : Y × SinhaCompact M n) (p : PairIdx n) :
    ‖(q.2.1.1 p.1.1 : E m) - q.2.1.1 p.1.2‖ • F.raw q p =
      F.f q.1 (q.2.1.1 p.1.1) - F.f q.1 (q.2.1.1 p.1.2) :=
  avg_secant (F.diff _) (F.deriv_cont.comp (continuous_const.prodMk continuous_id)) (secant q.2 p)

lemma raw_ne (q : Y × SinhaCompact M n) (p : PairIdx n) : F.raw q p ≠ 0 := by
  intro hz
  have he := F.raw_secant q p
  rw [hz, smul_zero, eq_comm, sub_eq_zero] at he
  have hx := F.inj _ he
  have hv : ‖(q.2.1.2 p : E m)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using (q.2.1.2 p).2
  simp [raw, avg, hx, intervalIntegral.integral_const] at hz
  have := F.deriv_inj _ _ (hz.trans (map_zero _).symm)
  simp [this] at hv

noncomputable def onConf (y : Y) (c : Conf M n) : Conf M n :=
  ⟨fun i => ⟨F.f y (c.1 i), F.mem y _ (c.1 i).2⟩,
    fun i j h => c.2 (Subtype.ext (F.inj y (congrArg Subtype.val h)))⟩

noncomputable def ambient (q : Y × SinhaCompact M n) :
    (Fin n → M) × (PairIdx n → Sphere m) :=
  (fun i => ⟨F.f q.1 (q.2.1.1 i), F.mem q.1 _ (q.2.1.1 i).2⟩,
   fun p => ⟨normalize (F.raw q p), by
     simp [Metric.mem_sphere, dist_zero_right, norm_normalize (F.raw_ne q p)]⟩)

lemma ambient_cont : Continuous (F.ambient (n := n)) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    have hc : Continuous (fun q : Y × SinhaCompact M n => (q.1, (q.2.1.1 i : E m))) := by
      fun_prop
    exact (F.cont.comp hc).subtype_mk _
  · apply continuous_pi
    intro p
    apply Continuous.subtype_mk
    exact ((F.raw_cont p).norm.inv₀ (fun q => norm_ne_zero_iff.mpr (F.raw_ne q p))).smul
      (F.raw_cont p)

lemma ambient_conf (y : Y) (c : Conf M n) :
    F.ambient (y, liftConf c) = sinhaEmbed M n (F.onConf y c) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext p
  apply Subtype.ext
  change normalize (F.raw (y, liftConf c) p) = normalize
    (F.f y (c.1 p.1.1) - F.f y (c.1 p.1.2))
  have hs : ‖(c.1 p.1.1 : E m) - (c.1 p.1.2 : E m)‖ • F.raw (y, liftConf c) p =
      F.f y (c.1 p.1.1) - F.f y (c.1 p.1.2) := F.raw_secant (y, liftConf c) p
  rw [← hs, normalize_smul_of_pos]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => p.2 (c.2 (Subtype.ext h)))

noncomputable def move (q : Y × SinhaCompact M n) : SinhaCompact M n :=
  ⟨F.ambient q, by
    refine dense_lift.induction_on (p := fun z => F.ambient (q.1,z) ∈
      closure (range (sinhaEmbed M n))) q.2
      (isClosed_closure.preimage (F.ambient_cont.comp (continuous_const.prodMk continuous_id))) ?_
    intro c
    exact subset_closure ⟨F.onConf q.1 c, (F.ambient_conf q.1 c).symm⟩⟩

lemma move_cont : Continuous (F.move (n := n)) := F.ambient_cont.subtype_mk _

lemma move_inv (G : Motion M Y) (h : ∀ y x, G.f y (F.f y x) = x)
    (y : Y) (z : SinhaCompact M n) : G.move (y, F.move (y,z)) = z := by
  refine dense_lift.induction_on (p := fun w => G.move (y,F.move (y,w)) = w) z (isClosed_eq
    (G.move_cont.comp (continuous_const.prodMk
      (F.move_cont.comp (continuous_const.prodMk continuous_id)))) continuous_id) ?_
  intro c
  have eq (H : Motion M Y) (d : Conf M n) :
      H.move (y, liftConf d) = liftConf (H.onConf y d) :=
    Subtype.ext (H.ambient_conf y d)
  rw [eq, eq]
  congr 1
  exact Subtype.ext (funext fun i => Subtype.ext (h y (c.1 i)))

end Motion

def motion (f g : Y → E m → E m)
    (hc : Continuous (fun q : Y × E m => f q.1 q.2))
    (hd : ∀ y x, DifferentiableAt ℝ (f y) x)
    (hg : ∀ y x, DifferentiableAt ℝ (g y) x)
    (hc' : Continuous (fun q : Y × E m => fderiv ℝ (f q.1) q.2))
    (hm : ∀ y x, x ∈ M → f y x ∈ M)
    (h : ∀ y x, g y (f y x) = x) : Motion M Y where
  f := f
  cont := hc
  diff := hd
  deriv_cont := hc'
  mem := hm
  inj y := Function.LeftInverse.injective (f := f y) (g := g y) (h y)
  deriv_inj y x := by
    have he : g y ∘ f y = id := funext (h y)
    have hh := fderiv_comp x (hg y (f y x)) (hd y x)
    rw [he, fderiv_id] at hh
    have hi : Function.LeftInverse (fderiv ℝ (g y) (f y x)) (fderiv ℝ (f y) x) :=
      fun v => (DFunLike.congr_fun hh v).symm
    exact hi.injective

end OMA.P_mo_500383

open OMA.P_mo_500383

theorem OMA.solution : type_of% @OMA.S_mo_500383.main := by
  intro m n M a I
  let F := motion I.φ I.ψ I.continuous_φ I.diff_φ I.diff_ψ I.continuous_fderiv_φ I.φ_mem I.ψ_φ
  let G := motion I.ψ I.φ I.continuous_ψ I.diff_ψ I.diff_φ I.continuous_fderiv_ψ I.ψ_mem I.φ_ψ
  let base (z : {z : SinhaCompact M (n+1) // pr1 z ∈ I.U}) : I.U := ⟨pr1 z.1,z.2⟩
  have cb : Continuous base := Continuous.subtype_mk (by unfold pr1; fun_prop) _
  have hf (y : I.U) (z : SinhaCompact M (n+1)) (h : pr1 z = a) :
      pr1 (F.move (y,z)) = y.1 := by
    apply Subtype.ext
    change I.φ y ((pr1 z : M) : E m) = y.1.1
    rw [h, I.φ_base]
  have hg (z : {z : SinhaCompact M (n+1) // pr1 z ∈ I.U}) :
      pr1 (G.move (base z,z.1)) = a := by
    apply Subtype.ext
    change I.ψ (base z) (base z).1.1 = a.1
    rw [← I.φ_base (base z), I.ψ_φ]
  let e : (I.U × {z : SinhaCompact M (n+1) // pr1 z = a}) ≃ₜ
      {z : SinhaCompact M (n+1) // pr1 z ∈ I.U} :=
    { toFun := fun q => ⟨F.move (q.1,q.2.1), (hf q.1 q.2.1 q.2.2).symm ▸ q.1.2⟩
      invFun := fun z => (base z, ⟨G.move (base z,z.1), hg z⟩)
      left_inv := fun q => by
        have hbase : base ⟨F.move (q.1,q.2.1), (hf q.1 q.2.1 q.2.2).symm ▸ q.1.2⟩ = q.1 :=
          Subtype.ext (hf q.1 q.2.1 q.2.2)
        apply Prod.ext hbase
        apply Subtype.ext
        change G.move (_, F.move (q.1,q.2.1)) = q.2.1
        rw [hbase]
        exact F.move_inv G I.ψ_φ q.1 q.2.1
      right_inv := fun z => Subtype.ext (G.move_inv F I.φ_ψ (base z) z.1)
      continuous_toFun := (F.move_cont.comp (by fun_prop)).subtype_mk _
      continuous_invFun := cb.prodMk
        ((G.move_cont.comp (cb.prodMk continuous_subtype_val)).subtype_mk _) }
  exact ⟨e, fun y z => hf y z.1 z.2⟩
