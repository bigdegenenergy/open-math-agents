import OMAStatements.S_mo_159867
import Mathlib.Topology.Homotopy.Path

open OMA.S_mo_159867

namespace OMA.P_mo_159867

section
variable {X : Type*} [TopologicalSpace X] {f g h : X ≃ₜ X}

theorem isoRefl (f : X ≃ₜ X) : Isotopic f f :=
  ⟨fun _ => f, f.continuous.comp continuous_snd, f.symm.continuous.comp continuous_snd, rfl, rfl⟩

theorem isoSymm : Isotopic f g → Isotopic g f := by
  rintro ⟨H, a, b, c, d⟩
  have k := (unitInterval.continuous_symm.comp (continuous_fst (Y := X))).prodMk continuous_snd
  exact ⟨H ∘ unitInterval.symm, a.comp k, b.comp k, by simpa using d, by simpa using c⟩

theorem isoInv : Isotopic f g → Isotopic f.symm g.symm := by
  rintro ⟨H, a, b, rfl, rfl⟩
  exact ⟨fun t => (H t).symm, b, a, rfl, rfl⟩

noncomputable def clip : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

theorem clip_cont : Continuous clip := continuous_projIcc

theorem clip_zero : clip 0 = 0 := by ext; simp [clip]
theorem clip_one : clip 1 = 1 := by ext; simp [clip]
theorem clip_neg {r : ℝ} (hr : r ≤ 0) : clip r = 0 := by ext; simp [clip, Set.projIcc_of_le_left, hr]
theorem clip_pos {r : ℝ} (hr : 1 ≤ r) : clip r = 1 := by ext; simp [clip, Set.projIcc_of_right_le, hr]

theorem paste {Y : Type*} [TopologicalSpace Y] {A B : unitInterval × X → Y}
    (a : Continuous A) (b : Continuous B) (e : ∀ x, A (1, x) = B (0, x)) :
    Continuous (fun p : unitInterval × X =>
      if (p.1 : ℝ) ≤ 1/2 then A (clip (2 * p.1), p.2) else B (clip (2 * p.1 - 1), p.2)) := by
  have k : Continuous (fun p : unitInterval × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have k₂ := (continuous_const (y := (2 : ℝ))).mul k
  refine (a.comp ((clip_cont.comp k₂).prodMk continuous_snd)).if_le
    (b.comp ((clip_cont.comp (k₂.sub continuous_const)).prodMk continuous_snd)) k continuous_const ?_
  intro p hp
  change (p.1 : ℝ) = 1 / 2 at hp
  simp [hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, clip_one, clip_zero, e]

theorem isoTrans : Isotopic f g → Isotopic g h → Isotopic f h := by
  rintro ⟨A, a, ai, a0, a1⟩ ⟨B, b, bi, b0, b1⟩
  refine ⟨fun t => if (t : ℝ) ≤ 1/2 then A (clip (2*t)) else B (clip (2*t-1)), ?_, ?_, ?_, ?_⟩
  · convert paste a b (by intro x; simp [a1, b0]) using 1
    ext p
    dsimp only
    split_ifs <;> rfl
  · convert paste ai bi (by intro x; simp [a1, b0]) using 1
    ext p
    dsimp only
    split_ifs <;> rfl
  · norm_num [clip_zero, a0]
  · norm_num [clip_one, b1]

theorem isoComp {f' g' : X ≃ₜ X} : Isotopic f f' → Isotopic g g' →
    Isotopic (f.trans g) (f'.trans g') := by
  rintro ⟨A, a, ai, rfl, rfl⟩ ⟨B, b, bi, rfl, rfl⟩
  exact ⟨fun t => (A t).trans (B t), b.comp (continuous_fst.prodMk a),
    ai.comp (continuous_fst.prodMk bi), rfl, rfl⟩

theorem isoDiff : Isotopic f g ↔ Isotopic (Homeomorph.refl X) (f.symm.trans g) := by
  constructor
  · intro i
    simpa using isoComp (isoRefl f.symm) i
  · intro i
    have a : f.trans (Homeomorph.refl X) = f := by ext x; rfl
    have b : f.trans (f.symm.trans g) = g := by ext x; simp
    simpa only [a, b] using isoComp (isoRefl f) i
end

section
variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

theorem based {f g : G ≃ₜ G} (hf : f 1 = 1) (hg : g 1 = 1) :
    Isotopic f g ↔ IsotopicRelOne f g := by
  constructor
  · rintro ⟨H, a, b, a0, a1⟩
    have q : Continuous (fun p : unitInterval × G => H p.1 1) :=
      a.comp (continuous_fst.prodMk continuous_const)
    refine ⟨fun t => (H t).trans (Homeomorph.mulLeft (H t 1)⁻¹), q.inv.mul a, ?_, ?_, ?_, ?_⟩
    · change Continuous (fun p : unitInterval × G => (H p.1).symm ((H p.1 1)⁻¹⁻¹ * p.2))
      simp only [inv_inv]
      exact b.comp (continuous_fst.prodMk (q.mul continuous_snd))
    · intro t; simp
    · ext x; simp [a0, hf]
    · ext x; simp [a1, hg]
  · rintro ⟨H, a, b, _, a0, a1⟩
    exact ⟨H, a, b, a0, a1⟩

theorem translate {g : G} (p : Path 1 g) :
    Isotopic (Homeomorph.refl G) (Homeomorph.mulLeft g) := by
  have q : Continuous (fun z : unitInterval × G => p z.1) := p.continuous.comp continuous_fst
  refine ⟨fun t => Homeomorph.mulLeft (p t), q.mul continuous_snd, ?_, ?_, congrArg _ p.target⟩
  · change Continuous (fun z : unitInterval × G => (p z.1)⁻¹ * z.2)
    exact q.inv.mul continuous_snd
  · ext x; simp

theorem forget {f g : G ≃ₜ* G} : AutIsotopic f g → IsotopicRelOne f.toHomeomorph g.toHomeomorph := by
  rintro ⟨H, a, b, rfl, rfl⟩
  exact ⟨fun t => (H t).toHomeomorph, a, b, fun t => map_one (H t), rfl, rfl⟩

theorem unbase {f g : G ≃ₜ G} : IsotopicRelOne f g → Isotopic f g := by
  rintro ⟨H, a, b, _, rfl, rfl⟩
  exact ⟨H, a, b, rfl, rfl⟩

theorem conjugate {g : G} (p : Path 1 g) : AutIsotopic (ContinuousMulEquiv.refl G) (innerAut g) := by
  have q : Continuous (fun z : unitInterval × G => p z.1) := p.continuous.comp continuous_fst
  refine ⟨fun t => innerAut (p t), (q.mul continuous_snd).mul q.inv,
    (q.inv.mul continuous_snd).mul q, ?_, congrArg _ p.target⟩
  ext x; simp [innerAut]

noncomputable def loopChange (α β : Path (1 : G) 1) (a b : Path (0 : unitInterval) 1)
    (γ : Path (1 : G) 1) (e : ∀ s, α (a s) * β (b s) = γ s) :
    (loopMul α β).Homotopy γ := by
  let u := fun (p : unitInterval × unitInterval) =>
    clip ((1 - p.1) * (p.2 : ℝ) + (p.1 : ℝ) * (a p.2 : ℝ))
  let v := fun (p : unitInterval × unitInterval) =>
    clip ((1 - p.1) * (p.2 : ℝ) + (p.1 : ℝ) * (b p.2 : ℝ))
  have ca := a.continuous
  have cb := b.continuous
  have cu : Continuous u := clip_cont.comp (by fun_prop)
  have cv : Continuous v := clip_cont.comp (by fun_prop)
  refine ⟨⟨⟨fun p => α (u p) * β (v p), (α.continuous.comp cu).mul (β.continuous.comp cv)⟩,
    fun s => by simp [u, v, clip, loopMul], fun s => by simpa [u, v, clip] using e s⟩, ?_⟩
  intro t s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · change α (u (t, 0)) * β (v (t, 0)) = (loopMul α β) 0
    simp [u, v, clip_zero]
  · change α (u (t, 1)) * β (v (t, 1)) = (loopMul α β) 1
    have ht : 1 - (t : ℝ) + t = 1 := by ring
    simp [u, v, ht, clip_one]

noncomputable def early : Path (0 : unitInterval) 1 :=
  ⟨⟨fun s => clip (2 * s), clip_cont.comp (by fun_prop)⟩,
    by norm_num [clip_zero], clip_pos (by norm_num)⟩

noncomputable def late : Path (0 : unitInterval) 1 :=
  ⟨⟨fun s => clip (2 * s - 1), clip_cont.comp (by fun_prop)⟩,
    clip_neg (by norm_num), by norm_num [clip_one]⟩

theorem loopTimes (α β : Path (1 : G) 1) (s : unitInterval) :
    α (early s) * β (late s) = (α.trans β) s ∧
    β (late s) * α (early s) = (α.trans β) s := by
  change _ = (if (s : ℝ) ≤ 1/2 then α (early s) else β (late s)) ∧
    _ = (if (s : ℝ) ≤ 1/2 then α (early s) else β (late s))
  by_cases hs : (s : ℝ) ≤ 1/2
  · have h : late s = 0 := clip_neg (by linarith)
    simp only [hs, if_true, if_false, h, Path.source, Path.target, mul_one, one_mul, and_self]
  · have h : early s = 1 := clip_pos (by linarith [lt_of_not_ge hs])
    simp only [hs, if_true, if_false, h, Path.source, Path.target, mul_one, one_mul, and_self]

theorem pathResult {x y : G} {a b : Path x y} (F : a.Homotopy b) : PathHomotopic a b :=
  ⟨F, F.continuous, F.map_zero_left, F.map_one_left, F.source, F.target⟩
end

noncomputable def factor (c : ℝ) (t : unitInterval) : ℝ := 1 - t + t * c

theorem factorPos {c : ℝ} (hc : 0 < c) (t : unitInterval) : 0 < factor c t := by
  have h₀ := t.2.1
  have h₁ := t.2.2
  by_cases h : (t : ℝ) = 0
  · norm_num [factor, h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₁) (mul_pos (lt_of_le_of_ne h₀ (Ne.symm h)) hc)

theorem factorCont (c : ℝ) : Continuous (factor c) := by unfold factor; fun_prop

end OMA.P_mo_159867

open OMA.P_mo_159867

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_159867.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro X _ f g h
    exact ⟨isoRefl f, isoSymm, isoTrans, isoInv, isoDiff⟩
  · intro X _ f₁ f₂ g₁ g₂
    exact isoComp
  · intro G _ _ _ φ ψ
    exact ⟨fun h => ContinuousMulEquiv.ext (fun x => congrArg (fun e : G ≃ₜ G => e x) h), isoDiff⟩
  · intro G _ _ _ f
    refine ⟨f 1, ⟨f.trans (Homeomorph.mulLeft (f 1)⁻¹), by simp, ?_⟩, ?_⟩
    · ext x; simp [mul_assoc]
    · rintro g ⟨h, hh, e⟩
      simpa [hh] using (congrArg (fun e : G ≃ₜ G => e 1) e).symm
  · intro G _ _ _ f g
    exact based
  · intro G _ _ _ _ g f
    exact ⟨translate (PathConnectedSpace.somePath 1 g), f.trans (Homeomorph.mulLeft (f 1)⁻¹),
      by simp, isoComp (isoRefl f) (translate (PathConnectedSpace.somePath 1 (f 1)⁻¹))⟩
  · intro G _ _ _ φ ψ
    exact forget
  · rintro G _ _ _ g φ ⟨p⟩
    exact ⟨conjugate p, isoComp (isoRefl φ.toHomeomorph) (unbase (forget (conjugate p)))⟩
  · intro G _ _ _ _ g
    exact unbase (forget (conjugate (PathConnectedSpace.somePath 1 g)))
  · intro G _ _ _ α β
    let a := loopChange α β early late (α.trans β) (fun s => (loopTimes α β s).1)
    let b := loopChange α β late early (β.trans α) (fun s => (loopTimes β α s).2)
    exact ⟨pathResult a, pathResult (a.symm.trans b)⟩
  · intro G _ _ _ φ ψ α i
    obtain ⟨H, a, _, a0, a1, a2⟩ := (based (map_one φ) (map_one ψ)).mp i
    exact ⟨fun p => H p.1 (α p.2), a.comp (continuous_fst.prodMk (α.continuous.comp continuous_snd)),
      fun s => by change H 0 (α s) = _; rw [a1]; rfl,
      fun s => by change H 1 (α s) = _; rw [a2]; rfl,
      fun t => by simp [a0], fun t => by simp [a0]⟩
  · intro n hn c hc hn1
    have hp := factorPos hc
    let H := fun t => (scaleAddAut n (factor c t) (ne_of_gt (hp t))).toHomeomorph
    refine ⟨?_, H, ?_, ?_, ?_, ?_⟩
    · intro e
      let i : Fin n := ⟨0, by omega⟩
      have h := congrArg (fun a : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) => a (fun _ => 1) i) e
      exact hn1 (by simpa [scaleAddAut] using h)
    · exact continuous_pi fun i => ((factorCont c).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
    · exact continuous_pi fun i => (((factorCont c).comp continuous_fst).inv₀ (fun p => ne_of_gt (hp p.1))).mul
        ((continuous_apply i).comp continuous_snd)
    · ext x i; simp [H, factor, scaleAddAut]
    · ext x i; simp [H, factor, scaleAddAut]
  · intro c hc
    constructor
    · rintro ⟨H, a, _, a0, a1⟩
      by_contra! h
      let F := fun t : unitInterval => H t 1 - H t 0
      have hF : Continuous F :=
        (a.comp (continuous_id.prodMk continuous_const)).sub (a.comp (continuous_id.prodMk continuous_const))
      have h₀ : F 0 = 1 := by simp [F, a0]
      have h₁ : F 1 = c := by change H 1 1 - H 1 0 = c; rw [a1]; change c * 1 - c * 0 = c; ring
      obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hF (show 0 ∈ Set.Icc (F 1) (F 0) by rw [h₀, h₁]; exact ⟨h, zero_le_one⟩)
      exact one_ne_zero ((H t).injective (sub_eq_zero.mp ht))
    · intro h
      have hp := factorPos h
      let H := fun t => (scaleRealAut (factor c t) (ne_of_gt (hp t))).toHomeomorph
      refine ⟨H, ((factorCont c).comp continuous_fst).mul continuous_snd,
        (((factorCont c).comp continuous_fst).inv₀ (fun p => ne_of_gt (hp p.1))).mul continuous_snd, ?_, ?_⟩
      · ext x; simp [H, factor, scaleRealAut]
      · ext x; simp [H, factor, scaleRealAut]
