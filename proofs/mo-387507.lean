import OMAStatements.S_mo_387507

open OMA.S_mo_387507

namespace OMA.P_mo_387507

lemma bounds (u : ℝ × ℝ) (h : onE 1 (1/10000) u) :
    |u.1| ≤ 1 ∧ |u.2| ≤ 1/10000 := by
  norm_num [onE] at h
  constructor
  · apply abs_le_of_sq_le_sq
    · nlinarith [sq_nonneg u.2]
    · norm_num
  · apply abs_le_of_sq_le_sq
    · nlinarith [sq_nonneg u.1]
    · norm_num

lemma small_y (u : ℝ × ℝ) (h : onE 1 (1/10000) u)
    (hx : 999/1000 ≤ |u.1|) : |u.2| ≤ 1/100000 := by
  have hh : (999/1000 : ℝ)^2 ≤ u.1^2 := by
    apply sq_le_sq.mpr
    norm_num
    exact hx
  norm_num [onE] at h
  apply abs_le_of_sq_le_sq <;> try norm_num
  nlinarith

lemma abs_diff (u v : ℝ) : |u-v| ≤ |u|+|v| := by
  simpa [sub_eq_add_neg] using abs_add_le u (-v)

lemma side (u v : ℝ × ℝ) (hu : onE 1 (1/10000) u)
    (hv : onE 1 (1/10000) v) : d u v ≤ |u.1-v.1| + 2/10000 := by
  have hy := abs_diff u.2 v.2
  have hby : |u.2-v.2| ≤ 2/10000 := by linarith [(bounds u hu).2, (bounds v hv).2]
  unfold d
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsq : (u.2-v.2)^2 ≤ (2/10000 : ℝ)^2 := by
    apply sq_le_sq.mpr
    norm_num
    norm_num at hby
    exact hby
  nlinarith [sq_abs (u.1-v.1), abs_nonneg (u.1-v.1)]

lemma wide (x y z : ℝ) (h : 3999/1000 ≤ |x-y|+|y-z|+|z-x|) :
    1999/1000 ≤ |x-y| ∨ 1999/1000 ≤ |y-z| ∨ 1999/1000 ≤ |z-x| := by
  by_contra! hn
  obtain ⟨h₁,h₂,h₃⟩ := hn
  rcases le_total x y with hxy|hxy <;>
    rcases le_total y z with hyz|hyz <;>
    rcases le_total z x with hzx|hzx
  all_goals
    first | rw [abs_of_nonneg (by linarith : 0 ≤ x-y)] at h h₁
          | rw [abs_of_nonpos (by linarith : x-y ≤ 0)] at h h₁
    first | rw [abs_of_nonneg (by linarith : 0 ≤ y-z)] at h h₂
          | rw [abs_of_nonpos (by linarith : y-z ≤ 0)] at h h₂
    first | rw [abs_of_nonneg (by linarith : 0 ≤ z-x)] at h h₃
          | rw [abs_of_nonpos (by linarith : z-x ≤ 0)] at h h₃
    linarith

lemma small_pair (u v : ℝ × ℝ) (hu : onE 1 (1/10000) u)
    (hv : onE 1 (1/10000) v) (h : 1999/1000 ≤ |u.1-v.1|) :
    |u.2| ≤ 1/100000 ∧ |v.2| ≤ 1/100000 := by
  have hh := abs_diff u.1 v.1
  exact ⟨small_y u hu (by linarith [(bounds v hv).1]),
    small_y v hv (by linarith [(bounds u hu).1])⟩

lemma area_bound (p : Fin 3 → ℝ × ℝ) (hp : p ∈ triples 1 (1/10000)) :
    area p ≤ |(p 0).2|+|(p 1).2|+|(p 2).2| := by
  have bd (i j k : Fin 3) : |((p i).1-(p j).1)*(p k).2| ≤ 2*|(p k).2| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh := abs_diff (p i).1 (p j).1
    linarith [(bounds _ (hp i)).1, (bounds _ (hp j)).1]
  unfold area
  rw [show ((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) -
      ((p 2).1 - (p 0).1) * ((p 1).2 - (p 0).2) =
      ((p 2).1-(p 1).1)*(p 0).2 + ((p 0).1-(p 2).1)*(p 1).2 +
      ((p 1).1-(p 0).1)*(p 2).2 by ring]
  have h₁ := abs_add_le (((p 2).1-(p 1).1)*(p 0).2 + ((p 0).1-(p 2).1)*(p 1).2)
    (((p 1).1-(p 0).1)*(p 2).2)
  have h₂ := abs_add_le (((p 2).1-(p 1).1)*(p 0).2) (((p 0).1-(p 2).1)*(p 1).2)
  linarith [bd 2 1 0, bd 0 2 1, bd 1 0 2]

end OMA.P_mo_387507

open OMA.P_mo_387507

theorem OMA.solution : type_of% @OMA.S_mo_387507.main := by
  let r : Fin 3 → ℝ × ℝ := ![(1,0),(-3/5,4/50000*1),(-3/5,-4/50000*1)]
  let s : Fin 3 → ℝ × ℝ := ![(1,0),(-1,0),(1,0)]
  have hr : r ∈ triples 1 (1/10000) := by
    intro i
    fin_cases i <;> norm_num [r,onE]
  have hs : s ∈ triples 1 (1/10000) := by
    intro i
    fin_cases i <;> norm_num [s,onE]
  have ar : area r = 128/1000000 := by norm_num [area,r,Matrix.cons_val_two]
  have ps : perim s = 4 := by norm_num [perim,d,s,Matrix.cons_val_two]
  have hc : IsCompact (triples 1 (1/10000)) := by
    apply IsCompact.of_isClosed_subset (s := Set.Icc (fun _ => (-1,-1)) (fun _ => (1,1))) isCompact_Icc
    · rw [show triples 1 (1/10000) = ⋂ i : Fin 3, {p : Fin 3 → ℝ × ℝ | onE 1 (1/10000) (p i)} by ext p; simp [triples]]
      apply isClosed_iInter
      intro i
      unfold onE
      apply isClosed_eq <;> fun_prop
    · intro p hp
      constructor <;> intro i <;> constructor
      · exact (abs_le.mp (bounds _ (hp i)).1).1
      · linarith [(abs_le.mp (bounds _ (hp i)).2).1]
      · exact (abs_le.mp (bounds _ (hp i)).1).2
      · linarith [(abs_le.mp (bounds _ (hp i)).2).2]
  refine ⟨1,1/10000,by norm_num,by norm_num,?_,?_,?_⟩
  · exact hc.exists_isMaxOn ⟨r,hr⟩ (show Continuous area by unfold area; fun_prop).continuousOn
  · exact hc.exists_isMaxOn ⟨s,hs⟩ (show Continuous perim by unfold perim d; fun_prop).continuousOn
  · intro p hp ha hper
    have hA := isMaxOn_iff.mp ha r hr
    have hP := isMaxOn_iff.mp hper s hs
    rw [ar] at hA
    rw [ps,perim] at hP
    have hw : 3999/1000 ≤ |(p 0).1-(p 1).1|+|(p 1).1-(p 2).1|+|(p 2).1-(p 0).1| := by
      linarith [side _ _ (hp 0) (hp 1), side _ _ (hp 1) (hp 2), side _ _ (hp 2) (hp 0)]
    have hb := area_bound p hp
    rcases wide _ _ _ hw with h|h|h
    · obtain ⟨h₁,h₂⟩ := small_pair _ _ (hp 0) (hp 1) h
      linarith [(bounds _ (hp 2)).2]
    · obtain ⟨h₁,h₂⟩ := small_pair _ _ (hp 1) (hp 2) h
      linarith [(bounds _ (hp 0)).2]
    · obtain ⟨h₁,h₂⟩ := small_pair _ _ (hp 2) (hp 0) h
      linarith [(bounds _ (hp 1)).2]
