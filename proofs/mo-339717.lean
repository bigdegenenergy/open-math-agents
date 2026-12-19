import OMAStatements.S_mo_339717

open OMA.S_mo_339717

namespace OMA.P_mo_339717

lemma height_succ (a : ℕ → ℚ) (k : ℕ) :
    height a (k + 1) = height a k + a k := by
  exact Finset.sum_range_succ a k

end OMA.P_mo_339717

open OMA.P_mo_339717

theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hclosed n D p q hnonempty
  obtain ⟨x, hxp, hxq⟩ := hnonempty
  obtain ⟨hpD, hpMono, hpBound, _⟩ := hxp
  have hn : height p n = height q n := by
    have hqD : closure (stratum forget n D q) ⊆
        {y | height q n = D} := by
      apply closure_minimal (fun y hy => hy.1)
      by_cases he : height q n = D
      · simpa [he] using (isClosed_univ : IsClosed (Set.univ : Set S))
      · simpa [he] using (isClosed_empty : IsClosed (∅ : Set S))
    exact hpD.trans (hqD hxq).symm
  have hcorner (i : ℕ) (hi : i + 1 < n) (hd : q (i + 1) < q i) :
      height q (i + 1) ≤ height p (i + 1) := by
    have hrange : IsClosed (Set.range (forget (i + 1) (height q (i + 1)))) := by
      simpa only [Set.image_univ] using
        hclosed (i + 1) (height q (i + 1)) Set.univ isClosed_univ
    have hsubset : stratum forget n D q ⊆
        Set.range (forget (i + 1) (height q (i + 1))) :=
      fun y hy => hy.2.2.2 i hi hd
    exact hpBound (i + 1) hi.le _ (closure_minimal hsubset hrange hxq)
  have hslope (i : ℕ) (hi : i + 1 ≤ n)
      (h : height p (i + 1) < height q (i + 1)) : p i < q i := by
    induction i with
    | zero =>
      simpa [height, Finset.sum_range_succ] using h
    | succ i ih =>
      rw [height_succ p, height_succ q] at h
      by_cases hprev : height p (i + 1) < height q (i + 1)
      · have hi' : i + 1 < n := by omega
        have hq : q i ≤ q (i + 1) :=
          le_of_not_gt fun hd => (not_lt_of_ge (hcorner i hi' hd)) hprev
        exact (hpMono i hi').trans_lt ((ih hi'.le hprev).trans_le hq)
      · linarith
  have hpropagate (j : ℕ) (hj : j < n)
      (h : height p j < height q j) : height p (j + 1) < height q (j + 1) := by
    cases j with
    | zero => simp [height] at h
    | succ i =>
      have hq : q i ≤ q (i + 1) :=
        le_of_not_gt fun hd => (not_lt_of_ge (hcorner i hj hd)) h
      have hd := (hpMono i hj).trans_lt ((hslope i hj.le h).trans_le hq)
      rw [height_succ p, height_succ q]
      exact add_lt_add h hd
  refine ⟨hn, fun k hk => ?_⟩
  have hheight : height q k ≤ height p k := by
    by_contra! h
    have hall : ∀ m, k ≤ m → m ≤ n → height p m < height q m := by
      apply Nat.le_induction
      · exact fun _ => h
      · intro m _ ih hm
        have hm' : m < n := by omega
        exact hpropagate m hm' (ih hm'.le)
    exact (ne_of_lt (hall n hk le_rfl)) hn
  exact ⟨hheight, by linarith⟩
