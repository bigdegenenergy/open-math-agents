import OMAStatements.S_mo_357425
import Mathlib

open OMA.S_mo_357425

namespace OMA.P_mo_357425

theorem transfer (A H : Type) [AddCommGroup A] [AddCommGroup H]
    (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H)
    (ma : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (mb : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (assoc : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (da : ∀ x y, d (x + y) = d x + d y)
    (sa : ∀ x y, σ (x + y) = σ x + σ y)
    (ss : ∀ x, σ (σ x) = x)
    (ds : ∀ x, d (σ x) = -σ (d x))
    (sm : ∀ x y, σ (μ x y) = μ (σ x) (σ y))
    (dm : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (pa : ∀ x y, p (x + y) = p x + p y)
    (ha : ∀ x y, h (x + y) = h x + h y)
    (di : ∀ a, d (i a) = 0) (pd : ∀ x, p (d x) = 0)
    (si : ∀ a, σ (i a) = i (σH a))
    (sdr : ∀ x, d (h x) + h (d x) = x - i (p x)) :
    (∀ a b c, kadeishviliM2 μ i p (kadeishviliM2 μ i p a b) c =
      kadeishviliM2 μ i p a (kadeishviliM2 μ i p b c)) ∧
    (∀ a b c e,
      kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
      kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
      kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e -
      kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e +
      kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e)) ∧
    (∀ a b c u v,
      p (μ (h (μ (i a) (i b)) + i u) (i c) - μ (σ (i a)) (h (μ (i b) (i c)) + i v)) =
      kadeishviliM3 μ σ i p h a b c +
      kadeishviliM2 μ i p u c - kadeishviliM2 μ i p (σH a) v) := by
  have basics {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
      (hf : ∀ x y, f (x + y) = f x + f y) :
      f 0 = 0 ∧ (∀ x, f (-x) = -f x) ∧ (∀ x y, f (x - y) = f x - f y) := by
    let F : X →+ Y := AddMonoidHom.mk' f hf
    exact ⟨F.map_zero, F.map_neg, F.map_sub⟩
  have ⟨hz, _, hs⟩ := basics h ha
  have ⟨_, _, ps⟩ := basics p pa
  have ⟨_, _, dsub⟩ := basics d da
  have ⟨sz, _, ssub⟩ := basics σ sa
  have mlz x := (basics (fun y => μ y x) (fun y z => ma y z x)).1
  have mrz x := (basics (μ x) (mb x)).1
  have mls x y z := (basics (fun t => μ t z) (fun v w => ma v w z)).2.2 x y
  have mrs x := (basics (μ x) (mb x)).2.2
  have mln x y := (basics (fun t => μ t y) (fun v w => ma v w y)).2.1 x
  let J a b := i (p (μ (i a) (i b)))
  let U a b := h (μ (i a) (i b))
  let T a b c := μ (U a b) (i c) - μ (σ (i a)) (U b c)
  have retract x : i (p x) = x - d (h x) - h (d x) := by
    rw [sub_sub, sdr, sub_sub_cancel]
  have dU a b : d (U a b) = μ (i a) (i b) - J a b := by
    have eq := sdr (μ (i a) (i b))
    simpa only [dm, di, mlz, mrz, add_zero, hz] using eq
  have ipair a b : J a b = μ (i a) (i b) - d (U a b) := by
    rw [dU, sub_sub_cancel]
  have dT a b c : d (T a b c) = μ (i a) (J b c) - μ (J a b) (i c) := by
    dsimp only [T]
    simp only [dsub, dm, di, ds, ss, sz, neg_zero, mlz, mrz, add_zero, zero_add,
      dU, mls, mrs, assoc]
    abel
  have left_zero x c : p (μ (d x) (i c)) = 0 := by
    simpa only [dm, di, mrz, add_zero] using pd (μ x (i c))
  have right_zero a x : p (μ (σ (i a)) (d x)) = 0 := by
    simpa only [dm, di, mlz, zero_add] using pd (μ (i a) x)
  have right_zero' a x : p (μ (i a) (d x)) = 0 := by
    simpa only [ss, ← si] using right_zero (σH a) x
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    change p (μ (J a b) (i c)) = p (μ (i a) (J b c))
    rw [ipair, ipair b c, mls, mrs, ps, ps, assoc, left_zero, right_zero']
  · intro a b c e
    simp only [kadeishviliM2, kadeishviliM3, ← si]
    change p (μ (i (p (T a b c))) (i e)) + p (μ (σ (i a)) (i (p (T b c e)))) =
      p (μ (h (μ (J a b) (i c))) (i e) - μ (σ (J a b)) (U c e)) -
      p (μ (h (μ (i a) (J b c))) (i e) - μ (σ (i a)) (h (μ (J b c) (i e)))) +
      p (μ (U a b) (J c e) - μ (σ (i a)) (h (μ (i b) (J c e))))
    rw [← sub_eq_zero, ← pa, ← ps, ← pa, ← ps]
    have zero := pd (μ (σ (U a b)) (U c e) - μ (h (T a b c)) (i e) -
      μ (i a) (h (T b c e)))
    refine (congrArg p ?_).trans zero
    rw [retract (T a b c), retract (T b c e), dT, dT, hs, hs]
    simp only [dsub, dm, di, ds, ss, mln, mlz, mrz, add_zero, zero_add, mls, mrs]
    simp only [dU c e, dU a b, ssub, sm, mls, mrs]
    dsimp only [T]
    simp only [hs, dsub, mls, mrs, assoc]
    abel
  · intro a b c u v
    simp only [ma, mb, ps, pa, kadeishviliM2, kadeishviliM3, ← si]
    abel

end OMA.P_mo_357425

open OMA.P_mo_357425

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357425.main := by
  refine ⟨transfer, ?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros
    all_goals try constructor
    all_goals try constructor
    all_goals try constructor
    all_goals funext j
    all_goals fin_cases j <;>
      norm_num [nfMul, nfDiff, nfSigma, nfSigmaH, nfIncl, nfProj, nfHomotopy,
        kadeishviliM2, kadeishviliM3, nfAlpha, nfBeta, Fin.val_natCast,
        Pi.add_apply, Pi.sub_apply, Pi.zero_apply] <;>
      (first | rfl | change 0 = _ - _; exact (sub_self _).symm | ring)
  · intro A H _ _ μ d σ h σH i p ma mb assoc da sa ss ds sm dm pa ha di pd si sdr
    refine ⟨?_, ?_, ?_⟩
    · intros
      simp only [kadeishviliM2, mat2Mul, mat2Map, Fin.sum_univ_two, pa]
    · intros
      simp only [kadeishviliM3, mat2Mul, mat2Map, Fin.sum_univ_two, Pi.sub_apply,
        ha, ma, mb]
      have ps (x y : A) : p (x - y) = p x - p y := (AddMonoidHom.mk' p pa).map_sub x y
      simp only [ps, pa]
      abel
    · refine (transfer _ _ (mat2Mul μ) (mat2Map d) (mat2Map σ) (mat2Map h)
        (mat2Map σH) (mat2Map i) (mat2Map p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1
      all_goals intros
      all_goals funext r s
      all_goals
        simp only [mat2Mul, mat2Map, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
          Pi.neg_apply, Pi.zero_apply, ma, mb, assoc, da, sa, ss, ds, sm, dm,
          pa, ha, di, pd, si, sdr] <;> abel
