import OMAStatements.S_mo_104559
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open OMA.S_mo_104559 Filter Set
open scoped Topology

namespace OMA.P_mo_104559

def reindex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := Prod.ext (by simp) rfl
  right_inv p := Prod.ext rfl (by simp)

set_option maxHeartbeats 1200000 in
lemma abs_kernel {f g : Seq} (hf : Summable f) (hg : Summable g) :
    Summable fun p : ℤ × ℤ => ‖f p.2 * g (p.1 - p.2)‖ := by
  let K : ℤ × ℤ → ℝ := fun p => ‖f p.1 * g p.2‖
  change Summable (K ∘ reindex)
  exact reindex.summable_iff.mpr (Summable.mul_norm (f := f) (g := g) hf.norm hg.norm)

lemma sum_conv {f g : Seq} (hf : Summable f) (hg : Summable g) :
    Summable (conv f g) :=
  (abs_kernel hf hg).prod.of_norm_bounded fun n =>
    norm_tsum_le_tsum_norm ((abs_kernel hf hg).prod_factor n)

noncomputable def weight (t : ℝ) (n : ℤ) : ℂ := ↑(Circle.exp t ^ n)
noncomputable def eval (f : Seq) (t : ℝ) : ℂ := ∑' n, f n * weight t n

lemma norm_weight (t : ℝ) (n : ℤ) : ‖weight t n‖ = 1 := Circle.norm_coe _

lemma weighted {f : Seq} (hf : Summable f) (t : ℝ) :
    Summable fun n => ‖f n * weight t n‖ := by
  simpa only [norm_mul, norm_weight, mul_one] using hf.norm

lemma eval_cont {f : Seq} (hf : Summable f) : Continuous (eval f) := by
  refine continuous_tsum (fun n => ?_) hf.norm (fun n t => ?_)
  · exact continuous_const.mul (continuous_subtype_val.comp (Circle.exp.continuous.zpow n))
  · simp [norm_mul, norm_weight]

lemma eval_sub {f g : Seq} (hf : Summable f) (hg : Summable g) (t : ℝ) :
    eval (f - g) t = eval f t - eval g t := by
  simpa only [eval, Pi.sub_apply, sub_mul] using
    ((weighted hf t).of_norm.tsum_sub (weighted hg t).of_norm)

lemma eval_delta (a : ℤ) (t : ℝ) : eval (delta a) t = weight t a := by
  unfold eval
  rw [tsum_eq_single a]
  · simp [delta]
  · intro b hb
    simp [delta, hb]

lemma sum_delta (a : ℤ) : Summable (delta a) :=
  summable_of_hasFiniteSupport (Set.finite_singleton a |>.subset (by
    intro b hb
    by_contra h
    exact hb (if_neg h)))

set_option maxHeartbeats 1200000 in
lemma eval_conv {f g : Seq} (hf : Summable f) (hg : Summable g) (t : ℝ) :
    eval (conv f g) t = eval f t * eval g t := by
  let F : ℤ × ℤ → ℂ := fun p => (f p.1 * weight t p.1) * (g p.2 * weight t p.2)
  have hF : Summable F :=
    summable_mul_of_summable_norm (f := fun n => f n * weight t n)
      (g := fun n => g n * weight t n) (weighted hf t) (weighted hg t)
  have he (n k : ℤ) : F (reindex (n,k)) = (f k * g (n-k)) * weight t n := by
    have hw : weight t k * weight t (n-k) = weight t n := by
      simp only [weight, ← Circle.coe_mul, ← zpow_add]
      rw [show k + (n-k) = n by omega]
    change (f k * weight t k) * (g (n-k) * weight t (n-k)) = _
    calc
      _ = (f k * g (n-k)) * (weight t k * weight t (n-k)) := by ring
      _ = _ := by rw [hw]
  simp only [eval]
  rw [tsum_mul_tsum_of_summable_norm (weighted hf t) (weighted hg t)]
  change eval (conv f g) t = ∑' p, F p
  have hp : Summable (F ∘ reindex) := reindex.summable_iff.mpr hF
  rw [← reindex.tsum_eq F]
  change eval (conv f g) t = ∑' p, (F ∘ reindex) p
  rw [hp.tsum_prod]
  apply tsum_congr
  intro n
  simp only [conv, ← tsum_mul_right, Function.comp_apply]
  exact tsum_congr fun k => (he n k).symm

noncomputable def point (u : Ultrafilter ℝ) : Spec :=
  ⟨{f | Summable f ∧ ∀ᶠ t in (u : Filter ℝ), eval f t = 0}, by
    refine ⟨fun _ h => h.1, ⟨summable_zero, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun t => by simp [eval]
    · intro f hf g hg
      refine ⟨hf.1.sub hg.1, (hf.2.and hg.2).mono fun t ht => ?_⟩
      simp [eval_sub hf.1 hg.1, ht.1, ht.2]
    · intro f hf g hg
      refine ⟨⟨sum_conv hf.1 hg, hf.2.mono fun t ht => ?_⟩,
        ⟨sum_conv hg hf.1, hf.2.mono fun t ht => ?_⟩⟩
      · simp [eval_conv hf.1 hg, ht]
      · simp [eval_conv hg hf.1, ht]
    · intro h
      obtain ⟨t, ht⟩ := h.2.exists
      simpa [eval_delta, weight] using ht
    · intro f g hf hg hfg
      rcases Ultrafilter.eventually_or.mp (hfg.2.mono fun t ht =>
        mul_eq_zero.mp (eval_conv hf hg t ▸ ht)) with h | h
      · exact Or.inl ⟨hf,h⟩
      · exact Or.inr ⟨hg,h⟩⟩

lemma strict_pair : ∃ P Q : Spec, P.val ⊂ Q.val := by
  haveI := left_nhdsWithin_Ioo_neBot Real.pi_pos
  obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le (f := 𝓝[Ioo (0 : ℝ) Real.pi] 0)
  refine ⟨point u, point (pure 0), Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · intro f hf
    refine ⟨hf.1, ?_⟩
    have ht : Tendsto (eval f) (u : Filter ℝ) (𝓝 (eval f 0)) :=
      (eval_cont hf.1).continuousAt.tendsto.mono_left (hu.trans nhdsWithin_le_nhds)
    simpa only [Ultrafilter.coe_pure, eventually_pure] using
      tendsto_nhds_unique ht (EventuallyEq.tendsto hf.2)
  · intro h
    let d : Seq := delta 1 - delta 0
    have hd (t : ℝ) : eval d t = (Circle.exp t : ℂ) - 1 := by
      simp [d, eval_sub (sum_delta _) (sum_delta _), eval_delta, weight]
    have hq : d ∈ (point (pure 0)).val :=
      ⟨(sum_delta 1).sub (sum_delta 0), by simp [Ultrafilter.coe_pure, hd]⟩
    have hp : d ∈ (point u).val := h ▸ hq
    have hl : ∀ᶠ t in (u : Filter ℝ), t ∈ Ioo (0 : ℝ) Real.pi :=
      hu self_mem_nhdsWithin
    obtain ⟨t, ht, hz⟩ := (hl.and hp.2).exists
    have hi := congrArg Complex.im (sub_eq_zero.mp (by simpa only [hd] using hz) :
      (Circle.exp t : ℂ) = 1)
    simp [Circle.coe_exp, Complex.exp_mul_I] at hi
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' hi

lemma nonhaus {P Q : Spec} (h : P.val ⊂ Q.val) : ¬ T2Space Spec := by
  intro ht
  letI := ht
  have hs : P ⤳ Q := specializes_iff_forall_open.mpr fun s hs => by
    change TopologicalSpace.GenerateOpen _ s at hs
    induction hs with
    | basic s hs =>
      obtain ⟨f, _, rfl⟩ := hs
      exact fun hq hp => hq (h.subset hp)
    | univ => exact fun _ => Set.mem_univ _
    | inter s t _ _ ihs iht => exact fun hq => ⟨ihs hq.1, iht hq.2⟩
    | sUnion S _ ih =>
      exact fun hq => let ⟨s, hs, hqs⟩ := Set.mem_sUnion.mp hq
                      Set.mem_sUnion.mpr ⟨s, hs, ih s hs hqs⟩
  have he : P = Q := specializes_iff_eq.mp hs
  exact (Set.ssubset_iff_subset_ne.mp h).2 (congrArg Subtype.val he)

end OMA.P_mo_104559

theorem OMA.solution : type_of% @OMA.S_mo_104559.main := by
  obtain ⟨P,Q,h⟩ := OMA.P_mo_104559.strict_pair
  refine ⟨inferInstance, fun n => ?_, ⟨P,Q,h⟩, OMA.P_mo_104559.nonhaus h⟩
  simpa only [add_sub_cancel_left] using (Set.finite_range_const (α := ℤ) (c := n))
