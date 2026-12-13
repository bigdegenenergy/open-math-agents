import OMAStatements.S_mo_229100
import Mathlib

open OMA.S_mo_229100
open scoped BigOperators

namespace OMA.P_mo_229100

lemma foldl_sum {K A : Type} [AddMonoid K] (f : A → K) (l : List A) (z : K) :
    l.foldl (fun a i => a + f i) z = z + (l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]

lemma fold_fin {K : Type} [AddCommMonoid K] {n : Nat} (f : Fin n → K) :
    (List.finRange n).foldl (fun a i => a + f i) 0 = ∑ i, f i := by
  rw [foldl_sum, zero_add, Fin.sum_univ_def]

lemma constant_on_fibers {K A : Type} [CommRing K] [Fintype A]
    (w : A → Nat) (b : A → K) :
    (∀ a : A → K, (∀ s : Nat, (∑ x, if w x = s then a x else 0) = 0) →
      (∑ x, b x * a x) = 0) ↔ ∃ c : Nat → K, ∀ x, b x = c (w x) := by
  classical
  constructor
  · intro h
    have point (f : A → K) (i : A) :
        (∑ x, f x * (if x = i then 1 else 0)) = f i := by
      simp [mul_ite]
    have same (i j : A) (he : w i = w j) : b i = b j := by
      let a : A → K := fun x => (if x = i then 1 else 0) - (if x = j then 1 else 0)
      have ha (s : Nat) : (∑ x, if w x = s then a x else 0) = 0 := by
        calc
          _ = ∑ x, (if w x = s then 1 else 0) * a x := by
            apply Finset.sum_congr rfl
            intro x _
            split <;> simp_all
          _ = 0 := by
            simp only [a, mul_sub, Finset.sum_sub_distrib, point, he, sub_self]
      have hb := h a ha
      simp only [a, mul_sub, Finset.sum_sub_distrib, point, sub_eq_zero] at hb
      exact hb
    refine ⟨fun s => if he : ∃ x, w x = s then b (Classical.choose he) else 0, ?_⟩
    intro x
    dsimp only
    have he : ∃ y, w y = w x := ⟨x, rfl⟩
    rw [dif_pos he]
    exact same x (Classical.choose he) (Eq.symm (Classical.choose_spec he))
  · rintro ⟨c, hc⟩ a ha
    let S := Finset.univ.image w
    calc
      (∑ x, b x * a x) = ∑ x, ∑ s ∈ S, if w x = s then c s * a x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_ite_eq_of_mem S (w x) _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩), hc]
      _ = ∑ s ∈ S, c s * (∑ x, if w x = s then a x else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp [mul_ite]
      _ = 0 := by simp [ha]

end OMA.P_mo_229100

open OMA.P_mo_229100

theorem OMA.solution : type_of% @OMA.S_mo_229100.main := by
  constructor
  · intro K _ d b
    dsimp only
    simp_rw [fold_fin]
    simp only [← Fintype.sum_prod_type']
    constructor
    · intro h
      have hh := (constant_on_fibers (fun p : Fin (d + 1) × Fin (d + 1) => p.1.val + p.2.val)
        (fun p => b p.1 p.2)).mp (fun a ha => h (fun i j => a (i, j)) ha)
      obtain ⟨c, hc⟩ := hh
      exact ⟨c, fun i j => hc (i, j)⟩
    · rintro ⟨c, hc⟩ a ha
      exact (constant_on_fibers (fun p : Fin (d + 1) × Fin (d + 1) => p.1.val + p.2.val)
        (fun p => b p.1 p.2)).mpr ⟨c, fun p => hc p.1 p.2⟩ (fun p => a p.1 p.2) ha
  · intro K _ Mat2 zeroM idM addM negM smulM mulM powM Y0 Y1 Y2 InB
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · simp [mulM, addM, Y0, Y1, Y2, zeroM]
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
      change a + d = 0 at ht
      have hd : d = -a := by linear_combination ht
      exact ⟨a, -b, c, by simp [addM, smulM, Y0, Y1, Y2, hd]⟩
    · have hp (m : Nat) : powM Y1 m = ((1, 0), (0, (-1 : K) ^ m)) := by
        induction m with
        | zero => simp [powM, idM]
        | succ m ih =>
          change mulM (powM Y1 m) Y1 = _
          simp [ih, mulM, Y1, pow_succ]
      have hs (m : Nat) : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          linear_combination ih
      rintro m ⟨⟨a, b⟩, ⟨c, d⟩⟩
      refine ⟨-a, -(b * (-1 : K) ^ m), c, -(d * (-1 : K) ^ m), ?_⟩
      simp [hp, hs, mulM, addM, smulM, Y0, Y1, Y2, mul_assoc]
    · intro z w
      refine ⟨?_, ?_⟩
      · simp [z, w, mulM, addM, negM, idM, Y0, Y1, Y2]
      · have scalar (M : Mat2) :
            (mulM M Y0 = mulM Y0 M ∧ mulM M Y1 = mulM Y1 M ∧ mulM M Y2 = mulM Y2 M) ↔
            ∃ c : K, M = smulM c idM := by
          constructor
          · rcases M with ⟨⟨a, b⟩, ⟨c, d⟩⟩
            rintro ⟨h0, _, h2⟩
            have hb : b = 0 := by simpa [mulM, Y0] using congrArg (fun A : Mat2 => A.1.1) h0
            have hd : d = a := by simpa [mulM, Y0] using congrArg (fun A : Mat2 => A.2.1) h0
            have hn : (0 : K) = -c := by
              simpa [mulM, Y2] using congrArg (fun A : Mat2 => A.1.1) h2
            have hc : c = 0 := by linear_combination hn
            exact ⟨a, by simp [smulM, idM, hb, hc, hd]⟩
          · rintro ⟨c, rfl⟩
            simp [mulM, smulM, idM, Y0, Y1, Y2, mul_comm]
        intro h n M hM
        rw [scalar]
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero =>
            change (∃ c : K, M = smulM c idM) ↔ M = zeroM
            constructor
            · rintro ⟨c, rfl⟩
              have hc : c + c = 0 := by simpa [InB, smulM, idM] using hM
              simp [smulM, idM, zeroM, h c hc]
            · rintro rfl
              exact ⟨0, by simp [smulM, idM, zeroM]⟩
          | succ n => rfl
