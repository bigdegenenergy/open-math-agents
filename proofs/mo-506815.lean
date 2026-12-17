import OMAStatements.S_mo_506815

open OMA.S_mo_506815
open scoped Matrix Matrix.Norms.Elementwise

namespace OMA.P_mo_506815

variable {n : ℕ} {c : ℂ}

def outer (p : Pairs n) : Mat n := Matrix.vecMulVec p.1 p.2

lemma outer_eq_of_orbit {p q : Level n c} (h : orbit p q) :
    outer p.val = outer q.val := by
  obtain ⟨s, _, hz, hw⟩ := h
  ext i j
  simp only [outer, Matrix.vecMulVec_apply]
  rw [hz i, hw j]
  ring

def embed : Rotated n c → Mat n :=
  Quotient.lift (fun p => outer p.val) (fun _ _ h => outer_eq_of_orbit h)

lemma trace_outer (p : Level n c) : (outer p.val).trace = c := by
  rw [outer, Matrix.trace_vecMulVec]
  exact p.property

lemma diag_ne_zero {A : Mat n} (h : A.trace = c) (hc : c ≠ 0) :
    ∃ i, A i i ≠ 0 := by
  by_contra! hz
  exact hc (h.symm.trans (by simp [Matrix.trace, hz]))

lemma embed_injective (hc : c ≠ 0) : Function.Injective (embed (n := n) (c := c)) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ p =>
    induction y using Quotient.inductionOn with
    | _ q =>
      intro h
      change outer p.val = outer q.val at h
      obtain ⟨i, hi⟩ := diag_ne_zero (trace_outer p) hc
      have hp : p.val.1 i ≠ 0 := left_ne_zero_of_mul hi
      have hq : q.val.1 i * q.val.2 i ≠ 0 := by
        rw [← show outer q.val i i = q.val.1 i * q.val.2 i from rfl, ← h]
        exact hi
      apply Quotient.sound
      change orbit p q
      have hw (j) : p.val.2 j = (q.val.1 i / p.val.1 i) * q.val.2 j := by
        have hrow := congrArg (fun A : Mat n => A i j) h
        change p.val.1 i * p.val.2 j = q.val.1 i * q.val.2 j at hrow
        rw [div_mul_eq_mul_div, eq_div_iff hp, mul_comm (p.val.2 j)]
        exact hrow
      refine ⟨q.val.1 i / p.val.1 i, div_ne_zero (left_ne_zero_of_mul hq) hp, ?_, hw⟩
      intro k
      have hcol := congrArg (fun A : Mat n => A k i) h
      change p.val.1 k * p.val.2 i = q.val.1 k * q.val.2 i at hcol
      rw [hw i, ← mul_assoc] at hcol
      exact ((mul_comm _ _).trans (mul_right_cancel₀ (right_ne_zero_of_mul hq) hcol)).symm

noncomputable def slice (i : Fin (n + 1)) (A : Mat n) : Pairs n :=
  (fun j => A j i / A i i, fun j => A i j)

lemma outer_slice {A : Mat n} {i : Fin (n + 1)} (hA : A ∈ affineLocus n c)
    (hi : A i i ≠ 0) : outer (slice i A) = A := by
  ext j k
  change (A j i / A i i) * A i k = A j k
  rw [div_mul_eq_mul_div, div_eq_iff hi]
  exact hA.2 j i i k

noncomputable def liftSlice {A : Mat n} {i : Fin (n + 1)} (hA : A ∈ affineLocus n c)
    (hi : A i i ≠ 0) : Level n c :=
  ⟨slice i A, by
    rw [← Matrix.trace_vecMulVec]
    change (outer (slice i A)).trace = c
    rw [outer_slice hA hi]
    exact hA.1⟩

lemma range_embed (hc : c ≠ 0) : Set.range (embed (n := n) (c := c)) = affineLocus n c := by
  ext A
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | _ p =>
      change outer p.val ∈ affineLocus n c
      refine ⟨trace_outer p, fun i j k l => ?_⟩
      simp only [outer, Matrix.vecMulVec_apply]
      ring
  · intro hA
    obtain ⟨i, hi⟩ := diag_ne_zero hA.1 hc
    exact ⟨project (liftSlice hA hi), outer_slice hA hi⟩

lemma entry_analytic (i j : Fin (n + 1)) (A : Mat n) :
    AnalyticAt ℂ (fun B : Mat n => B i j) A := by
  let row : (Fin (n + 1) → V n) →L[ℂ] V n := ContinuousLinearMap.proj i
  let entry : V n →L[ℂ] ℂ := ContinuousLinearMap.proj j
  exact (entry.comp row).analyticAt A

lemma outer_analytic : AnalyticOnNhd ℂ (outer (n := n)) Set.univ := by
  intro p _
  change AnalyticAt ℂ (fun p : Pairs n => fun i j => p.1 i * p.2 j) p
  refine AnalyticAt.pi (fun i => AnalyticAt.pi (fun j => ?_))
  exact (((ContinuousLinearMap.proj (R := ℂ) i).analyticAt p.1).comp analyticAt_fst).mul
    (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt p.2).comp analyticAt_snd)

def patch (i : Fin (n + 1)) : Set (Mat n) := {A | A i i ≠ 0}

lemma patch_open (i : Fin (n + 1)) : IsOpen (patch i) :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr fun A => (entry_analytic i i A).continuousAt)
    continuous_const

lemma slice_analytic (i : Fin (n + 1)) : AnalyticOnNhd ℂ (slice i) (patch i) := by
  intro A hA
  exact (AnalyticAt.pi fun j => (entry_analytic j i A).div (entry_analytic i i A) hA).prod
    (AnalyticAt.pi fun j => entry_analytic i j A)

lemma affine_closed : IsClosed (affineLocus n c) := by
  have ht : Continuous (Matrix.trace : Mat n → ℂ) := by
    unfold Matrix.trace
    exact continuous_finsetSum _ fun i _ =>
      continuous_iff_continuousAt.mpr fun A => (entry_analytic i i A).continuousAt
  have hentry (i j : Fin (n + 1)) : Continuous (fun A : Mat n => A i j) :=
    continuous_iff_continuousAt.mpr fun A => (entry_analytic i j A).continuousAt
  have hm : IsClosed (⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), ⋂ k : Fin (n + 1),
      ⋂ l : Fin (n + 1), {A : Mat n | A i k * A j l = A i l * A j k}) :=
    isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_iInter fun l => isClosed_eq ((hentry i k).mul (hentry j l))
        ((hentry i l).mul (hentry j k))
  convert (isClosed_eq ht (continuous_const (y := c))).inter hm using 1
  ext A
  simp [affineLocus]

lemma embed_continuous : Continuous (embed (n := n) (c := c)) :=
  (outer_analytic.continuous.comp continuous_subtype_val).quotient_lift _

lemma embed_closedEmbedding (hc : c ≠ 0) :
    Topology.IsClosedEmbedding (embed (n := n) (c := c)) := by
  let e := Equiv.ofInjective (embed (n := n) (c := c)) (embed_injective hc)
  have hi : Continuous e.symm := by
    refine continuous_iff_continuousAt.mpr fun A => ?_
    have hA : A.val ∈ affineLocus n c := by
      rw [← range_embed hc]
      exact A.property
    obtain ⟨i, hi⟩ := diag_ne_zero hA.1 hc
    let S : Set (Set.range (embed (n := n) (c := c))) := Subtype.val ⁻¹' patch i
    have hS : IsOpen S := (patch_open i).preimage continuous_subtype_val
    have hk (B : S) : B.val.val ∈ affineLocus n c := by
      rw [← range_embed hc]
      exact B.val.property
    let localInverse (B : S) : Level n c := liftSlice (hk B) B.property
    have hcont : Continuous localInverse := by
      refine Continuous.subtype_mk ?_ _
      exact (continuousOn_iff_continuous_domRestrict.mp (slice_analytic i).continuousOn).comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
          fun B : S => B.property)
    have hlocal : ContinuousOn e.symm S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S.domRestrict e.symm = project ∘ localInverse := by
        funext B
        apply e.injective
        change e (e.symm B.val) = e (project (localInverse B))
        rw [e.apply_symm_apply]
        apply Subtype.ext
        exact (outer_slice (hk B) B.property).symm
      rw [heq]
      exact continuous_quotient_mk'.comp hcont
    exact hlocal.continuousAt (hS.mem_nhds hi)
  let h : Rotated n c ≃ₜ Set.range (embed (n := n) (c := c)) :=
    ⟨e, embed_continuous.subtype_mk _, hi⟩
  exact ⟨Topology.IsEmbedding.subtypeVal.comp h.isEmbedding, by
    rw [range_embed hc]
    exact affine_closed⟩

lemma equivariant (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p : Level n c) :
    embed (project (unitaryLevel g p)) = g.val * embed (project p) * star g.val := by
  change Matrix.vecMulVec (g.val *ᵥ p.val.1) (p.val.2 ᵥ* star g.val) =
    g.val * Matrix.vecMulVec p.val.1 p.val.2 * star g.val
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

lemma inverse_analytic (hc : c ≠ 0) (A : Mat n) (hA : A ∈ Set.range (embed (c := c))) :
    ∃ U : Set (Mat n), IsOpen U ∧ A ∈ U ∧
      ∃ G : Mat n → Pairs n, AnalyticOnNhd ℂ G U ∧
        ∀ B ∈ U ∩ Set.range (embed (c := c)), ∃ p : Level n c,
          p.val = G B ∧ embed (project p) = B := by
  rw [range_embed hc] at hA
  obtain ⟨i, hi⟩ := diag_ne_zero hA.1 hc
  refine ⟨patch i, patch_open i, hi, slice i, slice_analytic i, ?_⟩
  rintro B ⟨hiB, hB⟩
  rw [range_embed hc] at hB
  exact ⟨liftSlice hB hiB, rfl, outer_slice hB hiB⟩

end OMA.P_mo_506815

open OMA.P_mo_506815 in
theorem OMA.solution : type_of% @OMA.S_mo_506815.main := by
  intro n c hc
  exact ⟨embed, embed_closedEmbedding hc, range_embed hc, equivariant,
    ⟨outer, outer_analytic, fun _ => rfl⟩, inverse_analytic hc⟩
