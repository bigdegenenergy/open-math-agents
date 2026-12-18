import OMAReductions.R_mo_455308_R2

-- Credit: @bigdegenenergy

open Set Filter
open scoped ContDiff Topology
open OMA.S_mo_455308

private theorem mode_smooth {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : Point n => Real.sin (Real.pi * x i)) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))

private theorem mode_cos_dx {n : ℕ} (i : Fin n) (d : ℝ) (x : Point n) :
    dx i (fun y => d * Real.cos (Real.pi * y i)) x =
      -(d * Real.pi) * Real.sin (Real.pi * x i) := by
  classical
  have h := (((hasFDerivAt_apply i x).const_mul Real.pi).cos).const_mul d
  unfold dx
  rw [h.fderiv]
  simp [Pi.single_eq_same]
  ring

private theorem mode_L {n : ℕ} {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {i : Fin n} (hi : ∀ j : Fin n, j = i) (hU : IsOpen U)
    (ha : EqOn (A.a i i) (fun _ => 1) (closure U ×ˢ Icc 0 T))
    (hb : EqOn (A.b i) (fun _ => 0) (closure U ×ˢ Icc 0 T))
    (hc : EqOn A.c (fun _ => 0) (closure U ×ˢ Icc 0 T))
    (d : ℝ) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatial A t (fun y => d * Real.sin (Real.pi * y i)) x =
      Real.pi ^ 2 * (d * Real.sin (Real.pi * x i)) := by
  classical
  have hsum (F : Fin n → ℝ) : (∑ j, F j) = F i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => (hj (hi j)).elim)
  have hz : (x,t) ∈ closure U ×ˢ Icc 0 T := ⟨subset_closure hx, ht⟩
  unfold spatial
  simp only [hsum, hb hz, hc hz, zero_mul, add_zero]
  have hloc : (fun y => A.a i i (y,t) * dx i (fun z => d * Real.sin (Real.pi * z i)) y) =ᶠ[𝓝 x]
      (fun y => (d * Real.pi) * Real.cos (Real.pi * y i)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [ha (show (y,t) ∈ closure U ×ˢ Icc 0 T from ⟨subset_closure hy, ht⟩),
      one_mul, OMA.R_mo_455308_R2.sine_dx]
  have hdx : dx i (fun y => A.a i i (y,t) * dx i (fun z => d * Real.sin (Real.pi * z i)) y) x =
      dx i (fun y => (d * Real.pi) * Real.cos (Real.pi * y i)) x :=
    congrArg (fun D : Point n →L[ℝ] ℝ => D (Pi.single i 1)) hloc.fderiv_eq
  rw [hdx, mode_cos_dx]
  ring

private theorem const_iter_eq {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} {c : ℝ}
    (hF : EqOn F (fun _ => c) (Icc 0 T)) (m : ℕ) :
    iteratedDerivWithin m F (Icc 0 T) 0 = if m = 0 then c else 0 := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [iteratedDerivWithin_congr hF hz]
  cases m with
  | zero => simp
  | succ m => simp [iteratedDerivWithin_const]

theorem OMA.solution : OMA.R_mo_455308_R2.H1 := by
  classical
  intro n U T A f g i amp Q hT hi hU ha hb hc hf hg u
  have hcoord : Continuous (fun x : Point n => x i) := continuous_apply i
  have hopen : IsOpen U := hU ▸ isOpen_Ioo.preimage hcoord
  have hcl : closure U ⊆ (fun x : Point n => x i) ⁻¹' Icc (0 : ℝ) 1 := by
    apply closure_minimal _ (isClosed_Icc.preimage hcoord)
    rw [hU]
    exact preimage_mono Ioo_subset_Icc_self
  have hsin : ∀ x ∈ frontier U, Real.sin (Real.pi * x i) = 0 := by
    intro x hx
    rw [hopen.frontier_eq] at hx
    have hI : x i ∈ Icc (0 : ℝ) 1 := hcl hx.1
    have hn : x i ∉ Ioo (0 : ℝ) 1 := by simpa only [hU, mem_preimage] using hx.2
    rcases eq_or_lt_of_le hI.1 with h0 | h0
    · simp [← h0]
    rcases eq_or_lt_of_le hI.2 with h1 | h1
    · simp [h1, Real.sin_pi]
    · exact (hn ⟨h0,h1⟩).elim
  have hL := mode_L hi hopen ha hb hc
  let v : ℕ → Point n → ℝ := fun k x => ((-Real.pi ^ 2) ^ k * amp) * Real.sin (Real.pi * x i)
  refine ⟨⟨v, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa [v] using (hg hx).symm
  · intro k
    exact ⟨(continuous_const.mul (mode_smooth i).continuous).continuousOn,
      fun x hx => by simp [v, hsin x hx]⟩
  · intro k x hx
    have hfx := const_iter_eq hT (fun ht hmt => hf (show (x,ht) ∈ Q from
      ⟨subset_closure hx, hmt⟩)) k
    rw [hfx, ite_self]
    have hv (j : ℕ) := const_iter_eq hT (fun t ht => hL ((-Real.pi ^ 2) ^ j * amp) hx ht)
      (k - j)
    rw [Finset.sum_eq_single k]
    · rw [hv k]
      simp [v, pow_succ]
      ring
    · intro j hj hjk
      have hjlt : j < k := by
        have := Finset.mem_range.mp hj
        omega
      rw [hv j, if_neg (by omega : k - j ≠ 0), mul_zero]
    · simp
  · apply ContDiff.contDiffOn
    exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
      ((mode_smooth i).comp contDiff_fst)
  · intro x hx t ht
    have he : HasDerivAt (fun s : ℝ => amp * Real.exp (-(Real.pi ^ 2) * s))
        (amp * (Real.exp (-(Real.pi ^ 2) * t) * (-(Real.pi ^ 2)))) t := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul (-(Real.pi ^ 2))).exp.const_mul amp
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    change deriv (fun s => (amp * Real.exp (-(Real.pi ^ 2) * s)) * Real.sin (Real.pi * x i)) t +
      spatial A t (fun y => (amp * Real.exp (-(Real.pi ^ 2) * t)) * Real.sin (Real.pi * y i)) x = f (x,t)
    rw [(he.mul_const _).deriv, hL _ hx ht', hf (show (x,t) ∈ Q from ⟨subset_closure hx, ht'⟩)]
    dsimp
    ring
  · intro x hx t _
    simp [u, hsin x hx]
  · intro x hx
    simpa [u] using (hg (subset_closure hx)).symm
