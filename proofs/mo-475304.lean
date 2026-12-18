import OMAStatements.S_mo_475304
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

open OMA.S_mo_475304 Set
open scoped InnerProductSpace

namespace OMA.P_mo_475304

variable {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Group G] {U : G →* (H ≃ₗᵢ[ℂ] H)} {e : I → ℝ → G}

lemma core_action {x : H} (hx : x ∈ core U e) (g : G) : U g x ∈ core U e := by
  obtain ⟨S, hx, hU, hd⟩ := hx
  exact ⟨S, hU x hx g, hU, hd⟩

lemma core_deriv {x : H} (hx : x ∈ core U e) (i : I) :
    HasDerivAt (orbit U e i x) (gen U e i x) 0 ∧ gen U e i x ∈ core U e := by
  obtain ⟨S, hx, hU, hd⟩ := hx
  exact ⟨(hd x hx i).1.hasDerivAt, S, (hd x hx i).2, hU, hd⟩

lemma apply_deriv (A : H →L[ℂ] H) {f : ℝ → H} {v : H} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s => A (f s)) (A v) t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

lemma action_mul (g h : G) (x : H) : U (g * h) x = U g (U h x) := by
  rw [map_mul]
  rfl

lemma adj_closed (S : Set (H × H)) : adjGraph (closure S) = adjGraph S := by
  ext z
  constructor
  · intro h x y hxy
    exact h x y (subset_closure hxy)
  · intro h x y hxy
    have he : EqOn (fun w : H × H => ⟪w.1, z.2⟫_ℂ)
        (fun w => ⟪w.2, z.1⟫_ℂ) S := fun w hw => h w.1 w.2 hw
    exact he.closure (continuous_fst.inner continuous_const)
      (continuous_snd.inner continuous_const) hxy

end OMA.P_mo_475304

open OMA.P_mo_475304

theorem OMA.solution : type_of% @OMA.S_mo_475304.main := by
  intro H G I _ _ _ _ U e hzero hadd hprod hdense T hT
  have horbit0 (i : I) (x : H) : orbit U e i x 0 = x := by simp [orbit, hzero]
  have hadj (p : Expr I) : adjGraph (T p) = adjGraph (graph U e p) := by
    rcases hT p with h | h
    · rw [h]
    · rw [h, adj_closed]
  have heq : derivedComm T = groupComm U := by
    ext A
    constructor
    · intro hA
      have hsub (i : I) (x : H) (hx : x ∈ core U e) (t : ℝ) :
          HasDerivAt (orbit U e i x) (gen U e i (U (e i t) x)) t := by
        have h := (core_deriv (core_action hx (e i t)) i).1
        have hs := HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using h)
        convert hs using 1
        ext s
        simp only [orbit, ← action_mul, ← hadd, sub_add_cancel]
      have hskew (i : I) (x y : H) (hx : x ∈ core U e) (hy : y ∈ core U e) :
          ⟪x, gen U e i y⟫_ℂ + ⟪gen U e i x, y⟫_ℂ = 0 := by
        have h := (core_deriv hx i).1.inner ℂ (core_deriv hy i).1
        have hc : (fun t => ⟪orbit U e i x t, orbit U e i y t⟫_ℂ) =
            fun _ => ⟪x, y⟫_ℂ := funext fun t => (U (e i t)).inner_map_map x y
        rw [hc, horbit0, horbit0] at h
        exact h.unique (hasDerivAt_const 0 _)
      have hweak (i : I) (x y : H) (hx : x ∈ core U e) (hy : y ∈ core U e) :
          ⟪x, A (gen U e i y)⟫_ℂ + ⟪gen U e i x, A y⟫_ℂ = 0 := by
        let p : Expr I := [(1, [i])]
        have hg (v : H) : eval U e p v = gen U e i v := by simp [p, eval, word]
        have hz : (y, -gen U e i y) ∈ adjGraph (graph U e p) := by
          intro v w hv
          obtain ⟨hv, hw⟩ := hv
          change eval U e p v = w at hw
          rw [hg] at hw
          subst w
          change ⟪v, -gen U e i y⟫_ℂ = ⟪gen U e i v, y⟫_ℂ
          rw [inner_neg_right, ← neg_eq_of_add_eq_zero_left (hskew i v y hv hy), neg_neg]
        have hp := (hA p).2
        rw [hadj p] at hp
        have hh := hp hz x (gen U e i x) ⟨hx, hg x⟩
        change ⟪x, A (-gen U e i y)⟫_ℂ = ⟪gen U e i x, A y⟫_ℂ at hh
        rw [map_neg, inner_neg_right] at hh
        rw [← hh, add_neg_cancel]
      have hstep (i : I) (t : ℝ) (y : H) : A (U (e i t) y) = U (e i t) (A y) := by
        have hc := (U (e i t)).continuous
        refine congrFun (Continuous.ext_on hdense (A.continuous.comp hc)
          (hc.comp A.continuous) ?_) y
        intro y hy
        have hd (x : H) (hx : x ∈ core U e) (s : ℝ) :
            HasDerivAt (fun r => ⟪orbit U e i x r, A (orbit U e i y r)⟫_ℂ) 0 s := by
          have hh := (hsub i x hx s).inner ℂ (apply_deriv A (hsub i y hy s))
          unfold orbit at hh ⊢
          rw [hweak i _ _ (core_action hx _) (core_action hy _)] at hh
          exact hh
        refine ext_inner_left ℂ fun v => ?_
        obtain ⟨x, rfl⟩ := (U (e i t)).surjective v
        refine congrFun (Continuous.ext_on hdense (hc.inner continuous_const)
          (hc.inner continuous_const) ?_) x
        intro w hw
        have hh := is_const_of_deriv_eq_zero (fun s => (hd w hw s).differentiableAt)
          (fun s => (hd w hw s).deriv) t 0
        change ⟪U (e i t) w, A (U (e i t) y)⟫_ℂ = ⟪U (e i t) w, U (e i t) (A y)⟫_ℂ
        rw [LinearIsometryEquiv.inner_map_map]
        rw [horbit0, horbit0] at hh
        exact hh
      intro g x
      obtain ⟨l, rfl⟩ := hprod g
      induction l with
      | nil => simp
      | cons z l ih => simpa only [List.map_cons, List.prod_cons, action_mul, hstep, ih]
    · intro hA
      have hc (B : H →L[ℂ] H) (hB : B ∈ groupComm U) :
          ∀ p, preserves B (T p) := by
        have hdiff (x : H) (hx : x ∈ core U e) (i : I) :
            HasDerivAt (orbit U e i (B x)) (B (gen U e i x)) 0 := by
          have h := apply_deriv B (core_deriv hx i).1
          have hfun : (fun t => B (orbit U e i x t)) = orbit U e i (B x) :=
            funext fun t => hB (e i t) x
          rw [hfun] at h
          exact h
        have hgen (x : H) (hx : x ∈ core U e) (i : I) :
            gen U e i (B x) = B (gen U e i x) := (hdiff x hx i).deriv
        have hcore (x : H) (hx : x ∈ core U e) : B x ∈ core U e := by
          refine ⟨B '' core U e, ⟨x, hx, rfl⟩, ?_, ?_⟩
          · rintro _ ⟨y, hy, rfl⟩ g
            exact ⟨U g y, core_action hy g, hB g y⟩
          · rintro _ ⟨y, hy, rfl⟩ i
            exact ⟨(hdiff y hy i).differentiableAt, gen U e i y,
              (core_deriv hy i).2, (hgen y hy i).symm⟩
        have hw (l : List I) (x : H) (hx : x ∈ core U e) :
            word U e l (B x) = B (word U e l x) := by
          induction l generalizing x with
          | nil => rfl
          | cons i l ih => rw [word, word, hgen x hx i, ih _ (core_deriv hx i).2]
        have hev (p : Expr I) (x : H) (hx : x ∈ core U e) :
            eval U e p (B x) = B (eval U e p x) := by
          induction p with
          | nil => simp [eval]
          | cons z p ih => rcases z with ⟨c,l⟩; simp [eval, hw l x hx, ih]
        intro p
        have hg : preserves B (graph U e p) := by
          rintro ⟨x,y⟩ ⟨hx,hy⟩
          exact ⟨hcore x hx, (hev p x hx).trans (congrArg B hy)⟩
        rcases hT p with h | h
        · rwa [h]
        · rw [h]
          exact hg.closure ((B.continuous.comp continuous_fst).prodMk
            (B.continuous.comp continuous_snd))
      have ha : A.adjoint ∈ groupComm U := by
        intro g x
        refine ext_inner_left ℂ fun v => ?_
        obtain ⟨y, rfl⟩ := (U g).surjective v
        rw [ContinuousLinearMap.adjoint_inner_right, hA g y,
          LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
          ContinuousLinearMap.adjoint_inner_right]
      intro p
      refine ⟨hc A hA p, ?_⟩
      intro z hz x y hxy
      exact (A.adjoint_inner_left z.2 x).symm.trans
        ((hz _ _ (hc A.adjoint ha p hxy)).trans (A.adjoint_inner_left z.1 y))
  exact ⟨heq, congrArg comm heq⟩
