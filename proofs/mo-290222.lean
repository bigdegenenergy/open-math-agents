import OMAStatements.S_mo_290222
import Mathlib.Tactic

open OMA.S_mo_290222

namespace OMA.P_mo_290222

lemma sumcast {L M : ℕ} (hLM : L ≤ M) (g : Fin L → ℚ) :
    (∑ k : Fin M, if h : k.1 < L then g ⟨k.1, h⟩ else 0) = ∑ k : Fin L, g k := by
  symm
  apply Finset.sum_of_injOn (Fin.castLE hLM)
  · intro a _ b _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro a _
    simp
  · intro k _ hk
    rw [dif_neg]
    intro h
    exact hk ⟨⟨k.1, h⟩, by simp, Fin.ext rfl⟩
  · intro a _
    rw [dif_pos (show (Fin.castLE hLM a).1 < L from a.2)]
    rfl

lemma swapsum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) (g : β → α → ℚ) :
    ∑ a, ∑ b, f a b * g b a = ∑ b, ∑ a, g b a * f a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma strAB {M N : ℕ} (A B : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superTrace (A * B) =
      (∑ i : Fin M, ∑ k : Fin M, A (Sum.inl i) (Sum.inl k) * B (Sum.inl k) (Sum.inl i)) +
      (∑ i : Fin M, ∑ l : Fin N, A (Sum.inl i) (Sum.inr l) * B (Sum.inr l) (Sum.inl i)) -
      ((∑ j : Fin N, ∑ k : Fin M, A (Sum.inr j) (Sum.inl k) * B (Sum.inl k) (Sum.inr j)) +
      (∑ j : Fin N, ∑ l : Fin N, A (Sum.inr j) (Sum.inr l) * B (Sum.inr l) (Sum.inr j))) := by
  simp only [superTrace, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]

lemma strBA {M N : ℕ} (A B : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superTrace (B * A) =
      (∑ i : Fin M, ∑ k : Fin M, A (Sum.inl i) (Sum.inl k) * B (Sum.inl k) (Sum.inl i)) +
      (∑ j : Fin N, ∑ k : Fin M, A (Sum.inr j) (Sum.inl k) * B (Sum.inl k) (Sum.inr j)) -
      ((∑ i : Fin M, ∑ l : Fin N, A (Sum.inl i) (Sum.inr l) * B (Sum.inr l) (Sum.inl i)) +
      (∑ j : Fin N, ∑ l : Fin N, A (Sum.inr j) (Sum.inr l) * B (Sum.inr l) (Sum.inr j))) := by
  rw [strAB B A]
  congr 1 <;> congr 1 <;> exact swapsum _ _

lemma str_sub_smul {M N : ℕ} (A B : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (c : ℚ) :
    superTrace (A - c • B) = superTrace A - c * superTrace B := by
  simp only [superTrace, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

lemma homMul {M N : ℕ} {p q : Bool} {X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}
    (hX : isHomog p X) (hY : isHomog q Y) : isHomog (xor p q) (X * Y) := by
  cases p <;> cases q <;> obtain ⟨x1, x2⟩ := hX <;> obtain ⟨y1, y2⟩ := hY <;>
    simp [isHomog, Matrix.mul_apply, Fintype.sum_sum_type, x1, x2, y1, y2]

lemma strhom {M N : ℕ} {p q : Bool} {A B : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}
    (hA : isHomog p A) (hB : isHomog q B) :
    superTrace (A * B) = (if p && q then (-1 : ℚ) else 1) * superTrace (B * A) := by
  rw [strAB A B, strBA A B]
  cases p <;> cases q <;> obtain ⟨a1, a2⟩ := hA <;> obtain ⟨b1, b2⟩ := hB <;>
    simp [a1, a2, b1, b2] <;> ring

lemma e_ll {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin M) :
    embedGL (N := N) A (Sum.inl i) (Sum.inl j) =
      if hi : i.1 < L then (if hj : j.1 < L then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0) else 0 := rfl

lemma e_lr {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i : Fin M) (j : Fin N) :
    embedGL A (Sum.inl i) (Sum.inr j) = 0 := rfl

lemma e_rl {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i : Fin N) (j : Fin M) :
    embedGL A (Sum.inr i) (Sum.inl j) = 0 := rfl

lemma e_rr {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin N) :
    embedGL (M := M) A (Sum.inr i) (Sum.inr j) = 0 := rfl

lemma e_cc {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ) (a b : Fin L) :
    embedGL (N := N) A (Sum.inl (Fin.castLE hLM a)) (Sum.inl (Fin.castLE hLM b)) = A a b := by
  rw [e_ll, dif_pos (show (Fin.castLE hLM a).1 < L from a.2),
    dif_pos (show (Fin.castLE hLM b).1 < L from b.2)]
  rfl

lemma e_outl {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin M) (hi : ¬ i.1 < L) :
    embedGL (N := N) A (Sum.inl i) (Sum.inl j) = 0 := by
  rw [e_ll, dif_neg hi]

lemma e_outr {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin M) (hj : ¬ j.1 < L) :
    embedGL (N := N) A (Sum.inl i) (Sum.inl j) = 0 := by
  rw [e_ll]
  split_ifs <;> rfl

lemma embL {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (i : Fin M) (c : Fin M ⊕ Fin N) :
    (embedGL (M := M) (N := N) A * X) (Sum.inl i) c =
      if hi : i.1 < L then ∑ k : Fin L, A ⟨i.1, hi⟩ k * X (Sum.inl (Fin.castLE hLM k)) c
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [e_lr, zero_mul, Finset.sum_const_zero, add_zero, e_ll]
  by_cases hi : i.1 < L
  · simp only [dif_pos hi]
    rw [← sumcast hLM]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 < L
    · simp only [dif_pos hk]
      rfl
    · simp only [dif_neg hk, zero_mul]
  · simp only [dif_neg hi, zero_mul, Finset.sum_const_zero]

lemma embR {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r : Fin M ⊕ Fin N) (j : Fin M) :
    (X * embedGL (M := M) (N := N) A) r (Sum.inl j) =
      if hj : j.1 < L then ∑ k : Fin L, X r (Sum.inl (Fin.castLE hLM k)) * A k ⟨j.1, hj⟩
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [e_rl, mul_zero, Finset.sum_const_zero, add_zero, e_ll]
  by_cases hj : j.1 < L
  · simp only [dif_pos hj]
    rw [← sumcast hLM]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 < L
    · simp only [dif_pos hk]
      rfl
    · simp only [dif_neg hk, mul_zero]
  · simp only [dif_neg hj, mul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self]

lemma embL' {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (a : Fin L) (c : Fin M ⊕ Fin N) :
    (embedGL (M := M) (N := N) A * X) (Sum.inl (Fin.castLE hLM a)) c =
      ∑ k : Fin L, A a k * X (Sum.inl (Fin.castLE hLM k)) c := by
  rw [embL hLM, dif_pos (show (Fin.castLE hLM a).1 < L from a.2)]
  rfl

lemma embR' {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r : Fin M ⊕ Fin N) (b : Fin L) :
    (X * embedGL (M := M) (N := N) A) r (Sum.inl (Fin.castLE hLM b)) =
      ∑ k : Fin L, X r (Sum.inl (Fin.castLE hLM k)) * A k b := by
  rw [embR hLM, dif_pos (show (Fin.castLE hLM b).1 < L from b.2)]
  rfl

lemma embL_out {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (i : Fin M) (hi : ¬ i.1 < L)
    (c : Fin M ⊕ Fin N) : (embedGL (M := M) (N := N) A * X) (Sum.inl i) c = 0 := by
  rw [embL hLM, dif_neg hi]

lemma embR_out {L M N : ℕ} (hLM : L ≤ M) (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r : Fin M ⊕ Fin N) (j : Fin M)
    (hj : ¬ j.1 < L) : (X * embedGL (M := M) (N := N) A) r (Sum.inl j) = 0 := by
  rw [embR hLM, dif_neg hj]

lemma embL_r {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (i : Fin N) (c : Fin M ⊕ Fin N) :
    (embedGL (M := M) (N := N) A * X) (Sum.inr i) c = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, e_rl, e_rr]

lemma embR_r {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r : Fin M ⊕ Fin N) (j : Fin N) :
    (X * embedGL (M := M) (N := N) A) r (Sum.inr j) = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, e_lr, e_rr]

def E {L : ℕ} (a b : Fin L) : Matrix (Fin L) (Fin L) ℚ :=
  fun p q => if p = a then (if q = b then 1 else 0) else 0

lemma sumE_left {L : ℕ} (a b p : Fin L) (Y : Fin L → ℚ) :
    ∑ k, E a b p k * Y k = if p = a then Y b else 0 := by
  unfold E
  by_cases hp : p = a
  · simp [hp, ite_mul, Finset.sum_ite_eq']
  · simp [hp]

lemma sumE_right {L : ℕ} (a b q : Fin L) (Y : Fin L → ℚ) :
    ∑ k, Y k * E a b k q = if q = b then Y a else 0 := by
  unfold E
  by_cases hq : q = b
  · simp [hq, mul_ite, Finset.sum_ite_eq']
  · simp [hq]

lemma embMul {L M N : ℕ} (hLM : L ≤ M) (A B : Matrix (Fin L) (Fin L) ℚ) :
    embedGL (M := M) (N := N) (A * B) = embedGL A * embedGL B := by
  ext r c
  rcases r with i | i <;> rcases c with j | j
  · by_cases hi : i.1 < L
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin L, Fin.castLE hLM i' = i := ⟨⟨i.1, hi⟩, rfl⟩
      rw [embL' hLM]
      by_cases hj : j.1 < L
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin L, Fin.castLE hLM j' = j := ⟨⟨j.1, hj⟩, rfl⟩
        simp only [e_cc, Matrix.mul_apply]
      · rw [e_outr _ _ _ hj]
        simp only [e_outr _ _ _ hj, mul_zero, Finset.sum_const_zero]
    · rw [e_outl _ _ _ hi, embL_out hLM _ _ _ hi]
  · rw [e_lr, embR_r]
  · rw [e_rl, embL_r]
  · rw [e_rr, embL_r]

lemma str_embed {L M N : ℕ} (hLM : L ≤ M) (C : Matrix (Fin L) (Fin L) ℚ) :
    superTrace (embedGL (M := M) (N := N) C) = Matrix.trace C := by
  rw [Matrix.trace, ← sumcast hLM]
  unfold superTrace
  simp only [e_rr, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 < L
  · simp [e_ll, h]
  · simp [e_ll, h]

lemma commutant {L M N : ℕ} (hLM : L ≤ M) (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    (∀ A : Matrix (Fin L) (Fin L) ℚ,
          embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
        ((∃ c : ℚ, ∀ i j : Fin L,
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = if i = j then c else 0) ∧
         (∀ (i : Fin L) (j : Fin M), L ≤ j.1 →
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inl j) = 0 ∧
            X (Sum.inl j) (Sum.inl (Fin.castLE hLM i)) = 0) ∧
         (∀ (i : Fin L) (j : Fin N),
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inr j) = 0 ∧
            X (Sum.inr j) (Sum.inl (Fin.castLE hLM i)) = 0)) := by
  constructor
  · intro h
    have key : ∀ (a b : Fin L) (r c : Fin M ⊕ Fin N),
        (embedGL (M := M) (N := N) (E a b) * X) r c = (X * embedGL (M := M) (N := N) (E a b)) r c :=
      fun a b r c => congrFun (congrFun (h (E a b)) r) c
    have F1 : ∀ a b : Fin L, X (Sum.inl (Fin.castLE hLM b)) (Sum.inl (Fin.castLE hLM b)) =
        X (Sum.inl (Fin.castLE hLM a)) (Sum.inl (Fin.castLE hLM a)) := by
      intro a b
      have := key a b (Sum.inl (Fin.castLE hLM a)) (Sum.inl (Fin.castLE hLM b))
      rw [embL' hLM, embR' hLM, sumE_left, sumE_right] at this
      simpa using this
    have F2 : ∀ i j : Fin L, i ≠ j →
        X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = 0 := by
      intro i j hij
      have := key i i (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j))
      rw [embL' hLM, embR' hLM, sumE_left, sumE_right] at this
      simpa [Ne.symm hij] using this
    refine ⟨?_, fun i j hj => ⟨?_, ?_⟩, fun i j => ⟨?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos L with hL | hL
      · exact ⟨0, fun i => absurd i.2 (by omega)⟩
      · refine ⟨X (Sum.inl (Fin.castLE hLM ⟨0, hL⟩)) (Sum.inl (Fin.castLE hLM ⟨0, hL⟩)),
          fun i j => ?_⟩
        split_ifs with hij
        · subst hij
          exact F1 _ _
        · exact F2 i j hij
    · have := key i i (Sum.inl (Fin.castLE hLM i)) (Sum.inl j)
      rw [embL' hLM, embR_out hLM _ _ _ _ (by omega), sumE_left] at this
      simpa using this
    · have := key i i (Sum.inl j) (Sum.inl (Fin.castLE hLM i))
      rw [embL_out hLM _ _ _ (by omega), embR' hLM, sumE_right] at this
      simpa using this.symm
    · have := key i i (Sum.inl (Fin.castLE hLM i)) (Sum.inr j)
      rw [embL' hLM, embR_r, sumE_left] at this
      simpa using this
    · have := key i i (Sum.inr j) (Sum.inl (Fin.castLE hLM i))
      rw [embL_r, embR' hLM, sumE_right] at this
      simpa using this.symm
  · rintro ⟨⟨c, hc⟩, h2, h3⟩ A
    ext r col
    rcases r with i | i <;> rcases col with j | j
    · by_cases hi : i.1 < L
      · obtain ⟨i', rfl⟩ : ∃ i' : Fin L, Fin.castLE hLM i' = i := ⟨⟨i.1, hi⟩, rfl⟩
        by_cases hj : j.1 < L
        · obtain ⟨j', rfl⟩ : ∃ j' : Fin L, Fin.castLE hLM j' = j := ⟨⟨j.1, hj⟩, rfl⟩
          rw [embL' hLM, embR' hLM]
          simp [hc, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
        · have hz : ∀ k : Fin L, X (Sum.inl (Fin.castLE hLM k)) (Sum.inl j) = 0 :=
            fun k => (h2 k j (by omega)).1
          rw [embL' hLM, embR_out hLM _ _ _ _ hj]
          simp [hz]
      · by_cases hj : j.1 < L
        · obtain ⟨j', rfl⟩ : ∃ j' : Fin L, Fin.castLE hLM j' = j := ⟨⟨j.1, hj⟩, rfl⟩
          have hz : ∀ k : Fin L, X (Sum.inl i) (Sum.inl (Fin.castLE hLM k)) = 0 :=
            fun k => (h2 k i (by omega)).2
          rw [embL_out hLM _ _ _ hi, embR' hLM]
          simp [hz]
        · rw [embL_out hLM _ _ _ hi, embR_out hLM _ _ _ _ hj]
    · rw [embR_r]
      by_cases hi : i.1 < L
      · obtain ⟨i', rfl⟩ : ∃ i' : Fin L, Fin.castLE hLM i' = i := ⟨⟨i.1, hi⟩, rfl⟩
        have hz : ∀ k : Fin L, X (Sum.inl (Fin.castLE hLM k)) (Sum.inr j) = 0 :=
          fun k => (h3 k j).1
        rw [embL' hLM]
        simp [hz]
      · rw [embL_out hLM _ _ _ hi]
    · rw [embL_r]
      by_cases hj : j.1 < L
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin L, Fin.castLE hLM j' = j := ⟨⟨j.1, hj⟩, rfl⟩
        have hz : ∀ k : Fin L, X (Sum.inr i) (Sum.inl (Fin.castLE hLM k)) = 0 :=
          fun k => (h3 k i).2
        rw [embR' hLM]
        simp [hz]
      · rw [embR_out hLM _ _ _ _ hj]
    · rw [embL_r, embR_r]

lemma sel (n a : ℕ) (ha : a < n) (c : ℚ) (f : Fin n → ℚ) :
    ∑ i : Fin n, (if i.1 = a then c else 0) * f i = c * f ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]
  · simp

lemma sel' (n a : ℕ) (ha : a < n) (c : ℚ) :
    ∑ i : Fin n, (if i.1 = a then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h))]
  · simp

end OMA.P_mo_290222

open OMA.P_mo_290222

theorem OMA.solution : type_of% @OMA.S_mo_290222.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ ι LG LH cG cH JH hG hH h3 h4
    dsimp only
    have hA : ∀ m n : ℤ, (LG m - LH m).comp (LH n) = (LH n).comp (LG m - LH m) := by
      intro m n
      rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_sub_iff_sub_eq_sub]
      exact h3 m n
    have hB : ∀ (a : ι) (m n : ℤ),
        (LG m - LH m).comp (JH a n) = (JH a n).comp (LG m - LH m) := by
      intro a m n
      rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_eq_sub_iff_sub_eq_sub]
      exact h4 a m n
    refine ⟨hA, hB, ?_, ?_, ?_⟩
    · intro m n
      have e1 := hG m n
      have e2 := hH m n
      have e3 := h3 m n
      have e4 := h3 n m
      simp only [LinearMap.sub_comp, LinearMap.comp_sub]
      split_ifs at e1 e2 ⊢ with hmn
      · linear_combination (norm := module) e1 - e2 - e3 + e4
      · linear_combination (norm := module) e1 - e2 - e3 + e4
    · intro hHw v hJ hL h0 m
      refine ⟨fun a n hn => ?_, fun n hn => ?_, ?_⟩
      · have := LinearMap.congr_fun (hB a m n) v
        simp only [LinearMap.comp_apply] at this
        rw [← this, hJ a n hn, map_zero]
      · have := LinearMap.congr_fun (hA m n) v
        simp only [LinearMap.comp_apply] at this
        rw [← this, hL n hn, map_zero]
      · have := LinearMap.congr_fun (hA m 0) v
        simp only [LinearMap.comp_apply] at this
        rw [← this, h0, map_smul]
    · intro hGw hHw d v hL h0H h0G
      refine ⟨?_, ?_⟩
      · rw [LinearMap.sub_apply, h0G, h0H, ← sub_smul]
        congr 1
        ring
      · constructor
        · intro h n hn
          have := h n hn
          rwa [LinearMap.sub_apply, hL n hn, sub_zero] at this
        · intro h n hn
          rw [LinearMap.sub_apply, hL n hn, h n hn, sub_zero]
  · intro M N pX pY pZ X Y Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases pX <;> cases pY <;> simp [superBracket] <;> first | noncomm_ring | abel
    · cases pX <;> cases pY <;> cases pZ <;> simp [superBracket] <;> noncomm_ring
    · intro hX hY
      rw [superBracket, str_sub_smul, strhom hX hY, sub_self]
    · intro hX hY hZ
      have hXZ := homMul hX hZ
      rw [superBracket, superBracket, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        str_sub_smul, str_sub_smul, mul_assoc X Y Z, mul_assoc Y X Z, strhom hY hXZ,
        ← mul_assoc X Z Y]
      cases pX <;> cases pY <;> cases pZ <;> simp <;> ring
  · intro L M N hLM
    refine ⟨?_, fun A B => ⟨embMul hLM A B, ?_, ?_⟩, commutant hLM⟩
    · intro A B hAB
      ext i j
      have := congrFun (congrFun hAB (Sum.inl (Fin.castLE hLM i))) (Sum.inl (Fin.castLE hLM j))
      rwa [e_cc, e_cc] at this
    · simp [isHomog, e_lr, e_rl]
    · rw [← embMul hLM, str_embed hLM]
  · intro M N X
    rw [commutant (le_refl M)]
    constructor
    · rintro ⟨⟨c, hc⟩, -, h3⟩
      have hc' : ∀ i j : Fin M, X (Sum.inl i) (Sum.inl j) = if i = j then c else 0 :=
        fun i j => hc i j
      have h3' : ∀ (i : Fin M) (j : Fin N), X (Sum.inl i) (Sum.inr j) = 0 ∧
          X (Sum.inr j) (Sum.inl i) = 0 := fun i j => h3 i j
      refine ⟨c, Matrix.of fun i j => X (Sum.inr i) (Sum.inr j), ?_⟩
      ext r col
      rcases r with i | i <;> rcases col with j | j
      · simp [hc', Matrix.one_apply]
      · simp [(h3' i j).1]
      · simp [(h3' j i).2]
      · simp
    · rintro ⟨c, D, rfl⟩
      refine ⟨⟨c, fun i j => ?_⟩, fun i j hj => absurd j.2 (by omega), fun i j => ?_⟩
      · simp [Matrix.one_apply]
      · simp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M N hM
      simp only [casimirGLMN]
      rw [sel M 0 (by omega)]
      simp
      ring
    · intro M N hN
      simp only [casimirGLMN]
      rw [sel N (N - 1) (by omega)]
      simp [Nat.cast_sub hN]
      ring
    · intro M N hM hN
      constructor
      · simp only [casimirGLMN]
        rw [sel M 0 (by omega), sel N (N - 1) (by omega)]
        simp [Nat.cast_sub hN]
        ring
      · simp only [u1Charge]
        rw [sel' M 0 (by omega), sel' N (N - 1) (by omega)]
        ring
    · intro M N k lam ν hD hk hK
      simp only [confDimUMN]
      field_simp
      ring
    · intro k q hk hk1
      constructor
      · simp [confDimUMN, casimirGLMN, u1Charge]
        field_simp
      · simp [centralChargeUMN]
    · intro M N k lam ν n
      refine ⟨?_, ?_, ?_⟩
      · simp only [centralChargeUMN, Nat.cast_zero, sub_zero]
        ring
      · simp [cosetConfDim]
      · simp [cosetConfDim, confDimUMN, casimirGLMN, u1Charge] <;> ring
