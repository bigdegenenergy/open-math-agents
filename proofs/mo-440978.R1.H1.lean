import OMAReductions.R_mo_440978_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_440978 (IsHarmonic Q BoundedAboveOnPortion)

private theorem constant_of_step {g : ℤ → ℝ} (h : ∀ n, g (n + 1) = g n) (n : ℤ) :
    g n = g 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (h k).trans ih
  | pred k ih =>
    have hk := h (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hk
    exact hk.symm.trans ih

private theorem affine_of_recurrence {f : ℤ → ℝ}
    (h : ∀ n, 2 * f n = f (n + 1) + f (n - 1)) (n : ℤ) :
    f n = (f 1 - f 0) * (n : ℝ) + f 0 := by
  have hd : ∀ k, f (k + 1) - f k = f 1 - f 0 := by
    intro k
    apply constant_of_step (g := fun j => f (j + 1) - f j) _ k
    intro j
    have hj := h (j + 1)
    rw [add_sub_cancel_right] at hj
    linarith
  have he : ∀ k : ℤ,
      f (k + 1) - (f 1 - f 0) * ((k + 1 : ℤ) : ℝ) =
        f k - (f 1 - f 0) * (k : ℝ) := by
    intro k
    push_cast
    linarith [hd k]
  have hn := constant_of_step (g := fun j => f j - (f 1 - f 0) * (j : ℝ)) he n
  norm_num at hn
  linarith

private theorem real_interval_card (l r : ℤ) (h : l ≤ r + 1) :
    ((Finset.Icc l r).card : ℝ) = (r : ℝ) + 1 - (l : ℝ) := by
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  push_cast
  rfl

private theorem rectangle_bound (u : ℤ × ℤ → ℝ) (first : Bool) (N : ℕ)
    (J : Finset ℤ)
    (h : ∀ x ∈ Q N, u x ≤ 1 → (if first then x.1 else x.2) ∈ J) :
    (Set.ncard {x : ℤ × ℤ | x ∈ Q N ∧ u x ≤ 1} : ℝ) ≤
      (J.card : ℝ) * (2 * (N : ℝ) + 1) := by
  let I := Finset.Icc (-(N : ℤ)) N
  let R := if first then J ×ˢ I else I ×ˢ J
  have hI : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by
    dsimp [I]
    rw [real_interval_card _ _ (by omega)]
    push_cast
    ring
  have hR : (R.card : ℝ) = (J.card : ℝ) * (2 * (N : ℝ) + 1) := by
    cases first <;> simp [R, Finset.card_product, Nat.cast_mul, hI, mul_comm]
  rw [← hR]
  have hs : {x : ℤ × ℤ | x ∈ Q N ∧ u x ≤ 1} ⊆ (R : Set (ℤ × ℤ)) := by
    intro x hx
    obtain ⟨hxQ, hxu⟩ := hx
    have hxI : x.1 ∈ I ∧ x.2 ∈ I := Finset.mem_product.mp hxQ
    have hxJ := h x hxQ hxu
    cases first
    · exact Finset.mem_product.mpr ⟨hxI.1, hxJ⟩
    · exact Finset.mem_product.mpr ⟨hxJ, hxI.2⟩
  exact_mod_cast (Set.ncard_coe_finset R ▸ Set.ncard_le_ncard hs R.finite_toSet)

private theorem zero_slope (a b : ℝ) (first : Bool)
    (h : BoundedAboveOnPortion (1 / 4)
      (fun x => a * ((if first then x.1 else x.2 : ℤ) : ℝ) + b)) : a = 0 := by
  let u : ℤ × ℤ → ℝ := fun x => a * ((if first then x.1 else x.2 : ℤ) : ℝ) + b
  change BoundedAboveOnPortion (1 / 4) u at h
  by_contra ha
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 - b) / |a|)
  have hK' : 1 - b < (K : ℝ) * |a| := (div_lt_iff₀ (abs_pos.mpr ha)).mp hK
  obtain ⟨N₀, hN₀⟩ := h
  let N := N₀ + 4 * K + 1
  have hKN : K ≤ N := by dsimp [N]; omega
  have hNs : 4 * K + 1 ≤ N := by dsimp [N]; omega
  have hNs' : (4 : ℝ) * (K : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hNs
  have hportion := hN₀ N (by dsimp [N]; omega)
  have hwidth : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [real_interval_card _ _ (by omega)]
    push_cast
    ring
  simp only [Q, Finset.card_product, Nat.cast_mul, hwidth] at hportion
  have hcap : (Set.ncard {x : ℤ × ℤ | x ∈ Q N ∧ u x ≤ 1} : ℝ) ≤
      ((N : ℝ) + K + 1) * (2 * (N : ℝ) + 1) := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hJ := rectangle_bound u first N (Finset.Icc (-(K : ℤ)) N) (by
        intro x hx hu
        let t := if first then x.1 else x.2
        have hxI := Finset.mem_product.mp hx
        have ht : t ∈ Finset.Icc (-(N : ℤ)) N := by
          cases first
          · exact hxI.2
          · exact hxI.1
        change a * (t : ℝ) + b ≤ 1 at hu
        rw [abs_of_neg hneg] at hK'
        apply Finset.mem_Icc.mpr
        refine ⟨?_, (Finset.mem_Icc.mp ht).2⟩
        by_contra! hlt
        have hreal : (t : ℝ) < -(K : ℝ) := by exact_mod_cast hlt
        have hm := mul_lt_mul_of_neg_left hreal hneg
        linarith)
      rw [real_interval_card _ _ (by omega)] at hJ
      push_cast at hJ
      convert hJ using 1 <;> ring
    · have hJ := rectangle_bound u first N (Finset.Icc (-(N : ℤ)) K) (by
        intro x hx hu
        let t := if first then x.1 else x.2
        have hxI := Finset.mem_product.mp hx
        have ht : t ∈ Finset.Icc (-(N : ℤ)) N := by
          cases first
          · exact hxI.2
          · exact hxI.1
        change a * (t : ℝ) + b ≤ 1 at hu
        rw [abs_of_pos hpos] at hK'
        apply Finset.mem_Icc.mpr
        refine ⟨(Finset.mem_Icc.mp ht).1, ?_⟩
        by_contra! hlt
        have hreal : (K : ℝ) < (t : ℝ) := by exact_mod_cast hlt
        have hm := mul_lt_mul_of_pos_left hreal hpos
        linarith)
      rw [real_interval_card _ _ (by omega)] at hJ
      push_cast at hJ
      convert hJ using 1 <;> ring
  have hw : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hc : (1 - 1 / 4 : ℝ) * (2 * (N : ℝ) + 1) ≤ (N : ℝ) + K + 1 := by
    apply (mul_le_mul_iff_of_pos_right hw).mp
    rw [mul_assoc]
    exact hportion.trans hcap
  linarith

theorem OMA.solution : OMA.R_mo_440978_R1.H1 := by
  intro u hu hcoord hportion
  rcases hcoord with ⟨f, hf⟩ | ⟨f, hf⟩
  · have hrec (n : ℤ) : 2 * f n = f (n + 1) + f (n - 1) := by
      have h := hu n 0
      simp only [hf] at h
      linarith
    have heq : u = fun x => (f 1 - f 0) * (x.1 : ℝ) + f 0 := by
      funext x
      obtain ⟨n, m⟩ := x
      exact (hf n m).trans (affine_of_recurrence hrec n)
    rw [heq] at hportion ⊢
    have hs := zero_slope (f 1 - f 0) (f 0) true hportion
    exact ⟨f 0, by simp [hs]⟩
  · have hrec (m : ℤ) : 2 * f m = f (m + 1) + f (m - 1) := by
      have h := hu 0 m
      simp only [hf] at h
      linarith
    have heq : u = fun x => (f 1 - f 0) * (x.2 : ℝ) + f 0 := by
      funext x
      obtain ⟨n, m⟩ := x
      exact (hf n m).trans (affine_of_recurrence hrec m)
    rw [heq] at hportion ⊢
    have hs := zero_slope (f 1 - f 0) (f 0) false hportion
    exact ⟨f 0, by simp [hs]⟩
