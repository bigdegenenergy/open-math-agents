import OMAStatements.S_arxiv_2509_26295

open OMA.S_arxiv_2509_26295

namespace OMA.P_arxiv_2509_26295

theorem coefficient_bijective {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (a : B) (ha : IsNilpotent a) (c : K) (hc : c ≠ 0) :
    Function.Bijective (fun x : B => c • x + (a * x - x * a)) := by
  let L : Module.End K B := Algebra.lmul K B a
  let R : Module.End K B := LinearMap.mulRight K a
  have hL : IsNilpotent L := ha.map (Algebra.lmul K B)
  have hR : IsNilpotent R := by
    obtain ⟨n, hn⟩ := ha
    have hp (k : ℕ) (x : B) : (R ^ k) x = x * a ^ k := by
      induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ']
        change (x * a) * a ^ k = x * (a * a ^ k)
        exact mul_assoc _ _ _
    exact ⟨n, LinearMap.ext fun x => by rw [hp, hn, mul_zero, LinearMap.zero_apply]⟩
  have hLR : Commute L R := by
    apply LinearMap.ext
    intro x
    change a * (x * a) = (a * x) * a
    exact (mul_assoc _ _ _).symm
  have hunit : IsUnit (algebraMap K (Module.End K B) c + (L - R)) :=
    (hLR.isNilpotent_sub hL hR).isUnit_add_left_of_commute
      ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K (Module.End K B)))
      (Algebra.commute_algebraMap_right c (L - R))
  have heq : (⇑(algebraMap K (Module.End K B) c + (L - R)) : B → B) =
      (fun x => c • x + (a * x - x * a)) := by
    funext x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
      L, R, Algebra.coe_lmul_eq_mul, LinearMap.mulRight_apply]
    rfl
  rw [← heq]
  exact (Module.End.isUnit_iff _).mp hunit

end OMA.P_arxiv_2509_26295

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_26295.main := by
  intro K _ _ d A hA
  classical
  let B := Matrix (Fin d) (Fin d) K
  let F (m : ℕ) (x : B) := (m : K) • x + (A 0 * x - x * A 0)
  have hF (m : ℕ) (hm : 0 < m) : Function.Bijective (F m) :=
    OMA.P_arxiv_2509_26295.coefficient_bijective (A 0) hA (m : K)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
  let step (m : ℕ) (prev : (i : ℕ) → i < m → B) : B :=
    if hm : 0 < m then
      ((hF m hm).surjective (-∑ i : Fin m, A (m - (i : ℕ)) * prev i i.isLt)).choose
    else 1
  let P (m : ℕ) : B := Nat.strongRecOn m step
  have hrec (m : ℕ) : P m = step m (fun i _ => P i) := Nat.strongRecOn_eq step m
  have hzero : P 0 = 1 := by rw [hrec]; simp [step]
  have hpos (m : ℕ) (hm : 0 < m) :
      F m (P m) = -∑ i : Fin m, A (m - (i : ℕ)) * P i := by
    rw [hrec m]
    simp only [step, dif_pos hm]
    exact ((hF m hm).surjective _).choose_spec
  refine ⟨P, ⟨hzero, hpos⟩, ?_⟩
  rintro Q ⟨hQzero, hQpos⟩
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 0 < m
    · apply (hF m hm).injective
      calc
        F m (Q m) = -∑ i : Fin m, A (m - (i : ℕ)) * Q i := hQpos m hm
        _ = -∑ i : Fin m, A (m - (i : ℕ)) * P i := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => congrArg (A (m - (i : ℕ)) * ·) (ih i i.isLt)
        _ = F m (P m) := (hpos m hm).symm
    · have hz : m = 0 := by omega
      subst m
      exact hQzero.trans hzero.symm
