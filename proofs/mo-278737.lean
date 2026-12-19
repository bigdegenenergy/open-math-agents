import OMAStatements.S_mo_278737
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open OMA.S_mo_278737
open scoped ContDiff

namespace OMA.P_mo_278737

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {k : ℕ} {C : Calculus E k} {I : Type} [Fintype I]

def eval (w : PlotForm C) (x : E) (v : K k → E) : ℝ :=
  w.val (aff x v) 0 basis

theorem affine_slice (w : PlotForm C) (x : E) (v : I → E) (u : K k → V I) :
    eval w x (lin v ∘ u) = w.val (aff x v) 0 u := by
  rw [w.slice _ (C.affine x v)]
  unfold eval
  congr 2
  funext t
  symm
  change x + lin v (aff 0 u t) = x + lin (lin v ∘ u) t
  simp only [aff, zero_add]
  change x + Fintype.linearCombination ℝ v (∑ i, t i • u i) =
    x + ∑ i, t i • Fintype.linearCombination ℝ v (u i)
  rw [map_sum]
  simp only [map_smul]

theorem slice_update [DecidableEq (K k)] (w : PlotForm C) (x : E) (v : I → E) (u : K k → V I)
    (i : K k) (z : V I) :
    eval w x (Function.update (lin v ∘ u) i (lin v z)) =
      w.val (aff x v) 0 (Function.update u i z) := by
  rw [← Function.comp_update, affine_slice]

theorem lin_single [DecidableEq I] (v : I → E) (i : I) :
    lin v (Pi.single i 1) = v i := by
  exact (Fintype.linearCombination_apply_single ℝ v i 1).trans (one_smul ℝ _)

def sectionAt (w : PlotForm C) (x : E) : AlternatingMap ℝ E ℝ (K k) where
  toFun := eval w x
  map_update_add' v i a b := by
    let f : K k ⊕ Bool → E := Sum.elim v (fun b' => if b' then b else a)
    let u : K k → V (K k ⊕ Bool) := fun j => Pi.single (.inl j) 1
    let e : Bool → V (K k ⊕ Bool) := fun b' => Pi.single (.inr b') 1
    have hu : lin f ∘ u = v := by
      funext j
      exact lin_single f (.inl j)
    have ha : lin f (e false) = a := lin_single f (.inr false)
    have hb : lin f (e true) = b := lin_single f (.inr true)
    have hab : lin f (e false + e true) = a + b := by
      change Fintype.linearCombination ℝ f (e false + e true) = a + b
      rw [map_add]
      exact congrArg₂ (· + ·) ha hb
    rw [← hu, ← hab, ← ha, ← hb]
    simp only [slice_update w x f u i]
    exact (w.val (aff x f) 0).map_update_add u i (e false) (e true)
  map_update_smul' v i c a := by
    let f : K k ⊕ Unit → E := Sum.elim v (fun _ => a)
    let u : K k → V (K k ⊕ Unit) := fun j => Pi.single (.inl j) 1
    let e : V (K k ⊕ Unit) := Pi.single (.inr ()) 1
    have hu : lin f ∘ u = v := by
      funext j
      exact lin_single f (.inl j)
    have ha : lin f e = a := lin_single f (.inr ())
    have hc : lin f (c • e) = c • a := by
      change Fintype.linearCombination ℝ f (c • e) = c • a
      rw [map_smul]
      exact congrArg (c • ·) ha
    rw [← hu, ← hc, ← ha]
    simp only [slice_update w x f u i]
    exact (w.val (aff x f) 0).map_update_smul u i c e
  map_eq_zero_of_eq' v i j h hij := by
    have hv : lin v ∘ basis = v := funext (fun l => lin_single v l)
    have he : Function.update basis i (basis j) i =
        Function.update basis i (basis j) j := by simp [hij, Ne.symm hij]
    have hcomp : lin v ∘ Function.update basis i (basis j) = v := by
      rw [Function.comp_update, hv]
      change Function.update v i (lin v (Pi.single j 1)) = v
      rw [lin_single, ← h, Function.update_eq_self]
    rw [← hcomp, affine_slice]
    exact (w.val (aff x v) 0).map_eq_zero_of_eq _ he hij

theorem smooth_eval (w : PlotForm C) (x : V I → E) (v : K k → V I → E)
    (hx : C.plot x) (hv : ∀ i, C.plot (v i)) :
    ContDiff ℝ ∞ (fun t => eval w (x t) (fun i => v i t)) := by
  let p := family x v
  let u : K k → V (I ⊕ K k) := fun i => Sum.elim 0 (basis i)
  let a : V I → V (I ⊕ K k) := fun t => Sum.elim t 0
  have hp : C.plot p := C.families x v hx hv
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_pi.mpr
    intro z
    cases z with
    | inl j => exact contDiff_apply ℝ ℝ j
    | inr j => exact contDiff_const
  have he (t : V I) : p ∘ aff (a t) u = aff (x t) (fun i => v i t) := by
    funext s
    have hl : aff (a t) u s ∘ Sum.inl = t := by
      funext j
      simp [a, u, aff, lin, Finset.sum_apply]
    have hr : aff (a t) u s ∘ Sum.inr = s := by
      funext j
      simp [a, u, aff, lin, basis, Finset.sum_apply, Pi.single_apply, mul_ite]
    change aff (x ((aff (a t) u s) ∘ Sum.inl))
      (fun i => v i ((aff (a t) u s) ∘ Sum.inl)) ((aff (a t) u s) ∘ Sum.inr) = _
    rw [hl, hr]
  have hcomp := (w.smooth p hp u).comp ha
  convert hcomp using 1
  funext t
  change eval w (x t) (fun i => v i t) = w.val p (a t) u
  rw [w.slice p hp, he]
  rfl

theorem first_jet (w : PlotForm C) (p : V I → E) (hp : C.plot p)
    (a : V I) (u : K k → V I) :
    w.val p a u = eval w (p a) (C.D p a ∘ u) := by
  obtain ⟨r, hr, ht⟩ := C.taylor p hp a u
  let q := extend (p a) (C.D p a ∘ u) r
  have hq : C.plot q := C.extendPlot _ _ _ hr
  have htrue : p ∘ aff a u = q ∘ graph true := by
    funext t
    simpa [q, extend, graph, Function.comp_def] using ht t
  have hfalse : q ∘ graph false = aff (p a) (C.D p a ∘ u) := by
    funext t
    simp [q, extend, graph, Function.comp_def]
  rw [w.slice p hp, htrue, w.graphs q hq true, ← w.graphs q hq false, hfalse]
  rfl

end OMA.P_mo_278737

open OMA.P_mo_278737

theorem OMA.solution : type_of% @OMA.S_mo_278737.main := by
  intro E _ _ _ k C w
  refine ⟨sectionAt w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply C.detect
    intro I _ v hv
    exact smooth_eval w (fun _ => x) v (C.constant x) hv
  · intro I _ x v hx hv
    exact smooth_eval w x v hx hv
  · intro I _ p hp a u
    exact first_jet w p hp a u
  · intro θ hθ
    funext x
    ext v
    change θ x v = eval w x v
    have h := hθ.2.2 (aff x v) (C.affine x v) 0 basis
    have hd : C.D (aff x v) 0 ∘ basis = v := by
      funext i
      exact (C.daff x v (basis i)).trans (lin_single v i)
    simpa [eval, aff, lin, hd] using h.symm
