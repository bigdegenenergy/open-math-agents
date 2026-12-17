import OMAStatements.S_mo_445269

open OMA.S_mo_445269
open BoxIntegral BoxIntegral.IntegrationParams MeasureTheory Set Filter
open scoped BoxIntegral

namespace OMA.P_mo_445269

def unitBox (ι : Type) : Box ι :=
  ⟨0, 1, fun _ => zero_lt_one⟩

theorem unitBox_Icc (ι : Type) : (unitBox ι).Icc = Set.Icc 0 1 :=
  rfl

theorem unitBox_face {n : ℕ} (i : Fin (n + 1)) :
    (unitBox (Fin (n + 1))).face i = unitBox (Fin n) :=
  rfl

theorem unitBox_measure (ι : Type) [Fintype ι] :
    (volume : Measure (ι → ℝ)).toBoxAdditive (unitBox ι) = 1 := by
  rw [Box.volume_apply]
  simp [unitBox]

end OMA.P_mo_445269

open OMA.P_mo_445269

theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  classical
  intro E _ _ _ n C hne hclosed hconv f Df S Δ hs hc hd hΔ hmem
  let I := unitBox (Fin (n + 1))
  have hI : I.Icc = Set.Icc 0 1 := rfl
  have hcI : ContinuousOn f I.Icc := hI.symm ▸ hc
  let T := S ∩ I.Icc
  have hT : T.Countable := hs.mono inter_subset_left
  have hdiv := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f Df T hT
    (fun x hx => hcI x hx.2)
    (fun x hx => hd x ⟨hI ▸ hx.1, fun hxs => hx.2 ⟨hxs, hx.1⟩⟩)
  have hface (i : Fin (n + 1)) :
      integral (I.face i) GP (fun x => f (i.insertNth (I.upper i) x) i) BoxAdditiveMap.volume -
        integral (I.face i) GP (fun x => f (i.insertNth (I.lower i) x) i) BoxAdditiveMap.volume =
      Δ i := by
    have hi (z : ℝ) (hz : z ∈ Set.Icc (I.lower i) (I.upper i)) :
        Integrable (I.face i) GP (fun x => f (i.insertNth z x) i) BoxAdditiveMap.volume := by
      exact integrable_of_continuousOn GP
        (continuousOn_pi.mp (Box.continuousOn_face_Icc hcI hz) i) volume
    rw [← integral_sub (hi _ (right_mem_Icc.mpr (I.lower_le_upper i)))
      (hi _ (left_mem_Icc.mpr (I.lower_le_upper i)))]
    have hconst : HasIntegral (I.face i) GP (fun x =>
        f (i.insertNth (I.upper i) x) i - f (i.insertNth (I.lower i) x) i)
        BoxAdditiveMap.volume (Δ i) := by
      apply (hasIntegral_congr _ _ (f₂ := fun _ => Δ i) ?_ (fun _ _ => rfl) _).mpr
      · have hvol : BoxAdditiveMap.volume (I.face i) (Δ i) = Δ i := by
          change (volume : Measure (Fin n → ℝ)).toBoxAdditive (I.face i) • Δ i = Δ i
          rw [unitBox_face i, unitBox_measure, one_smul]
        simpa only [hvol] using
          (hasIntegral_const (I := I.face i) (l := GP) (vol := BoxAdditiveMap.volume) (Δ i))
      · intro x hx
        exact hΔ i x hx
    exact hconst.integral_eq
  simp_rw [hface] at hdiv
  obtain ⟨c, hcmem⟩ := hne
  let g (x : Fin (n + 1) → ℝ) := if x ∈ S then c else ∑ i, Df x (Pi.single i 1) i
  have hg : ∀ x ∈ I.Icc, g x ∈ C := by
    intro x hx
    by_cases hsx : x ∈ S
    · simpa only [g, if_pos hsx] using hcmem
    · simpa only [g, if_neg hsx] using hmem x ⟨hI ▸ hx, hsx⟩
  have hgint : HasIntegral I GP g BoxAdditiveMap.volume (∑ i, Δ i) := by
    refine hdiv.congr_ae ?_ rfl
    filter_upwards [ae_restrict_of_ae (hs.ae_notMem (volume : Measure (Fin (n + 1) → ℝ)))] with x hx
    simp [g, hx]
  apply hclosed.mem_of_tendsto hgint.tendsto
  filter_upwards [GP.eventually_isPartition I] with π hπ
  change integralSum g BoxAdditiveMap.volume π ∈ C
  unfold integralSum
  change (∑ J ∈ π.boxes, (volume : Measure (Fin (n + 1) → ℝ)).toBoxAdditive J • g (π.tag J)) ∈ C
  refine hconv.sum_mem (fun J _ => ENNReal.toReal_nonneg) ?_ (fun J _ => hg _ (π.tag_mem_Icc J))
  change ∑ J ∈ π.toPrepartition.boxes, (volume : Measure (Fin (n + 1) → ℝ)).toBoxAdditive J = 1
  rw [BoxAdditiveMap.sum_partition_boxes _ le_top hπ]
  exact unitBox_measure _
