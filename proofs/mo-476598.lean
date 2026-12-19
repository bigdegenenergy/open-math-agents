import OMAStatements.S_mo_476598

namespace OMA.P_mo_476598

open OMA.S_mo_476598
open FormalMultilinearSeries

private theorem coefficients_eq {f : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 1)
    (hb : HasFPowerSeriesOnBall f (.ofScalars ℂ b) 0 1) : a = b :=
  ofScalars_series_injective ℂ ℂ
    (ha.hasFPowerSeriesAt.eq_formalMultilinearSeries hb.hasFPowerSeriesAt)

private theorem disk_mem (x : ℂ) : x ∈ Metric.eball (0 : ℂ) 1 ↔ ‖x‖ < 1 := by
  change x ∈ Metric.eball (0 : ℂ) (↑(1 : NNReal)) ↔ ‖x‖ < 1
  rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, NNReal.coe_one]

private theorem geometric_expansion (c : ℂ) :
    HasFPowerSeriesOnBall (fun x => c / (1 - x)) (.ofScalars ℂ (fun _ => c)) 0 1 := by
  simpa using Complex.hasFPowerSeriesOnBall_ofScalars_mul_add_zero 0 c

private theorem bounded_expansion (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    HasFPowerSeriesOnBall (ofScalarsSum (E := ℂ) a) (.ofScalars ℂ a) 0 1 := by
  let p := ofScalars ℂ a
  have hr : 1 ≤ p.radius := by
    have h := p.le_radius_of_bound 1 (r := 1) (fun n => by
      simpa [p, ofScalars, norm_smul] using ha n)
    simpa using h
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).mono zero_lt_one hr

private theorem reaches_step_iff (n : ℕ) :
    (∃ k : ℕ, step^[k] (step n) = 0) ↔ (∃ k : ℕ, step^[k] n = 0) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change n = 0 at hk
      subst n
      exact ⟨0, rfl⟩
    | succ k =>
      exact ⟨k, hk⟩

theorem equivalence : type_of% @main := by
  constructor
  · intro h g hg x y hx hy
    obtain ⟨a, ha, hs⟩ := hg y hy
    have hstep := coefficients_eq ha hs
    have hiter (k n : ℕ) : a n = a (step^[k] n) := by
      induction k generalizing n with
      | zero => rfl
      | succ k ih =>
        exact (congrFun hstep n).trans (ih (step n))
    have hc : a = fun _ => a 0 := by
      funext n
      obtain ⟨k, hk⟩ := h n
      simpa [hk] using hiter k n
    have hzero : a 0 = g 0 y := by
      simpa [ofScalars_apply_eq] using ha.coeff_zero (fun _ => (0 : ℂ))
    rw [← hzero]
    rw [hc] at ha
    have hm := (disk_mem x).2 hx
    exact (by simpa only [zero_add] using ha.sum hm :
      g x y = (ofScalars ℂ (fun _ => a 0)).sum x).trans
      (by simpa only [zero_add] using ((geometric_expansion (a 0)).sum hm).symm)
  · intro h n
    classical
    let a : ℕ → ℂ := fun m => if ∃ k : ℕ, step^[k] m = 0 then 1 else 0
    let g : ℂ → ℂ → ℂ := fun x _ => ofScalarsSum a x
    have ha : HasFPowerSeriesOnBall (fun x => g x 0) (.ofScalars ℂ a) 0 1 :=
      bounded_expansion a (fun m => by unfold a; split <;> simp)
    have hg : Stationary g := by
      intro y _
      have heq : (fun m => a (step m)) = a := by
        funext m
        simp [a, reaches_step_iff m]
      refine ⟨a, ha, ?_⟩
      rw [heq]
      exact ha
    have hz : g 0 0 = 1 := by
      have hreach : ∃ k : ℕ, step^[k] 0 = 0 := ⟨0, rfl⟩
      change ofScalarsSum a (0 : ℂ) = 1
      simp [a, hreach]
    have hgeom := geometric_expansion (1 : ℂ)
    have hsame : HasFPowerSeriesOnBall (fun x => g x 0)
        (.ofScalars ℂ (fun _ => (1 : ℂ))) 0 1 := by
      apply hgeom.congr
      intro x hx
      simpa [hz] using (h g hg x 0 ((disk_mem x).1 hx) (by simp)).symm
    have han : a n = 1 := congrFun (coefficients_eq ha hsame) n
    by_contra hn
    simp [a, hn] at han

end OMA.P_mo_476598

theorem OMA.solution : type_of% @OMA.S_mo_476598.main :=
  OMA.P_mo_476598.equivalence
