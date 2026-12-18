import OMAReductions.R_opg_f_d_versus_f_d_1_R2

open OMA.S_opg_f_d_versus_f_d_1
open OMA.S_opg_f_d_versus_f_d_1.Formula

namespace OMA.FdIdentity

lemma am {β : Type} (l : List Formula) (f : Formula → β) :
    (l.attach.map fun φ => f φ.1) = l.map f := List.attach_map_val

lemma size_lit (p : ℕ) (b : Bool) : (lit p b).size = 1 := by rw [Formula.size]
lemma size_conj (l : List Formula) : (conj l).size = 1 + (l.map size).sum := by
  rw [Formula.size, am l size]
lemma size_disj (l : List Formula) : (disj l).size = 1 + (l.map size).sum := by
  rw [Formula.size, am l size]
lemma neg_lit (p : ℕ) (b : Bool) : (lit p b).neg = lit p (!b) := by rw [Formula.neg]
lemma neg_conj (l : List Formula) : (conj l).neg = disj (l.map neg) := by
  rw [Formula.neg, am l neg]
lemma neg_disj (l : List Formula) : (disj l).neg = conj (l.map neg) := by
  rw [Formula.neg, am l neg]

lemma le_foldr_max {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

lemma depth_conj_child {l : List Formula} {ψ : Formula} (h : ψ ∈ l) :
    ψ.depth ≤ (conj l).depth := by
  rw [Formula.depth]
  refine le_trans (Nat.le_add_right _ (if ψ.isConj then 0 else 1)) (le_foldr_max ?_)
  exact List.mem_map.mpr ⟨⟨ψ, h⟩, List.mem_attach _ _, rfl⟩

lemma depth_disj_child {l : List Formula} {ψ : Formula} (h : ψ ∈ l) :
    ψ.depth ≤ (disj l).depth := by
  rw [Formula.depth]
  refine le_trans (Nat.le_add_right _ (if ψ.isDisj then 0 else 1)) (le_foldr_max ?_)
  exact List.mem_map.mpr ⟨⟨ψ, h⟩, List.mem_attach _ _, rfl⟩

lemma mem_le_sum {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

lemma sum_le_len_mul {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) : l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

lemma child_size {l : List Formula} {ψ : Formula} (h : ψ ∈ l) : ψ.size ≤ (l.map size).sum :=
  mem_le_sum (List.mem_map_of_mem h)

lemma splice' {u v : List Sequent} (hu : IsDerivation u) (hv : IsDerivation v) :
    IsDerivation (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons Γ u ih =>
    rw [IsDerivation] at hu
    rw [List.cons_append, IsDerivation]
    exact ⟨ih hu.1, OMA.R_opg_f_d_versus_f_d_1_R2.weakenPrev
      (fun _ ha => List.mem_append_left _ ha) hu.2⟩

lemma seq_size2 (A B : Formula) : Sequent.size [A, B] = A.size + B.size := by
  simp [Sequent.size]

/-- Collect one line per child, each with its own derivation. -/
lemma build (M D : ℕ) (line : Formula → Sequent) :
    ∀ l : List Formula,
    (∀ B ∈ l, ∃ ρ : List Sequent, IsDerivation ρ ∧ Inference ρ (line B) ∧
      (∀ Δ ∈ ρ, Δ.size ≤ M) ∧ (∀ Δ ∈ ρ, ∀ F ∈ Δ, F.depth ≤ D) ∧
      (line B).size ≤ M ∧ (∀ F ∈ line B, F.depth ≤ D) ∧ ρ.length + 1 ≤ 2 * B.size) →
    ∃ σ : List Sequent, IsDerivation σ ∧ (∀ B ∈ l, line B ∈ σ) ∧
      (∀ Δ ∈ σ, Δ.size ≤ M) ∧ (∀ Δ ∈ σ, ∀ F ∈ Δ, F.depth ≤ D) ∧
      σ.length ≤ 2 * (l.map size).sum := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], trivial, by simp, by simp, by simp, by simp⟩
  | cons B l ih =>
    intro h
    obtain ⟨σ, hσ, hmem, hsz, hdep, hlen⟩ := ih (fun B' hB' => h B' (List.mem_cons_of_mem _ hB'))
    obtain ⟨ρ, hρ, hinf, hρsz, hρdep, hlsz, hldep, hρlen⟩ := h B (by simp)
    refine ⟨(line B :: ρ) ++ σ, splice' ⟨hρ, hinf⟩ hσ, ?_, ?_, ?_, ?_⟩
    · intro B' hB'
      rcases List.mem_cons.mp hB' with rfl | hB'
      · simp
      · exact List.mem_append_right _ (hmem B' hB')
    · intro Δ hΔ
      rcases List.mem_append.mp hΔ with hΔ | hΔ
      · rcases List.mem_cons.mp hΔ with rfl | hΔ
        · exact hlsz
        · exact hρsz Δ hΔ
      · exact hsz Δ hΔ
    · intro Δ hΔ
      rcases List.mem_append.mp hΔ with hΔ | hΔ
      · rcases List.mem_cons.mp hΔ with rfl | hΔ
        · exact hldep
        · exact hρdep Δ hΔ
      · exact hdep Δ hΔ
    · rw [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      omega

lemma pair_dep {A B : Formula} {D : ℕ} (ha : A.depth ≤ D) (hb : B.depth ≤ D) :
    ∀ F ∈ [A, B], F.depth ≤ D := by
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact ha
  · exact hb

theorem idA (n : ℕ) : ∀ A : Formula, A.size ≤ n →
    ∃ ρ : List Sequent, ρ.head? = some [A, A.neg] ∧ IsDerivation ρ ∧
      (∀ Δ ∈ ρ, Δ.size ≤ A.size + A.neg.size) ∧
      (∀ Δ ∈ ρ, ∀ F ∈ Δ, F.depth ≤ max A.depth A.neg.depth) ∧
      ρ.length + 1 ≤ 2 * A.size := by
  induction n with
  | zero =>
    intro A hA
    cases A with
    | lit p b => rw [size_lit] at hA; omega
    | conj l => rw [size_conj] at hA; omega
    | disj l => rw [size_disj] at hA; omega
  | succ n ih =>
    intro A hA
    cases A with
    | lit p b =>
      refine ⟨[[lit p b, (lit p b).neg]], rfl, ⟨trivial, Or.inl ?_⟩, ?_, ?_, ?_⟩
      · rw [neg_lit]
        cases b
        · exact ⟨p, by simp, by simp⟩
        · exact ⟨p, by simp, by simp⟩
      · intro Δ hΔ
        rw [List.mem_singleton] at hΔ
        subst hΔ
        rw [seq_size2]
      · intro Δ hΔ
        rw [List.mem_singleton] at hΔ
        subst hΔ
        exact pair_dep (le_max_left _ _) (le_max_right _ _)
      · rw [size_lit]; simp
    | conj l =>
      have hN := neg_conj l
      set N := (conj l).neg with hNdef
      have hs := size_conj l
      have hchild : ∀ B ∈ l, B.size ≤ n := by
        intro B hB; have := child_size hB; omega
      obtain ⟨σ, hσ, hmem, hsz, hdep, hlen⟩ :=
        build ((conj l).size + N.size) (max (conj l).depth N.depth) (fun B => [B, N]) l
          (by
            intro B hB
            obtain ⟨ρ, hh, hρ, hρsz, hρdep, hρlen⟩ := ih B (hchild B hB)
            have hnB : B.neg ∈ l.map neg := List.mem_map_of_mem hB
            have hsB := child_size hB
            have hsnB : B.neg.size ≤ N.size := by
              rw [hN, size_disj]; have := child_size hnB; omega
            have hdB := depth_conj_child hB
            have hdnB : B.neg.depth ≤ N.depth := by rw [hN]; exact depth_disj_child hnB
            refine ⟨ρ, hρ, ?_, ?_, ?_, ?_, ?_, hρlen⟩
            · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l.map neg, ?_, B.neg, hnB,
                [B, B.neg], List.mem_of_mem_head? hh, ?_⟩)))
              · rw [← hN]; simp
              · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
            · intro Δ hΔ; have := hρsz Δ hΔ; omega
            · intro Δ hΔ F hF
              have := hρdep Δ hΔ F hF
              exact le_trans this (max_le_max hdB hdnB)
            · rw [seq_size2]; omega
            · exact pair_dep (le_trans hdB (le_max_left _ _)) (le_max_right _ _))
      refine ⟨[conj l, N] :: σ, rfl, ⟨hσ, ?_⟩, ?_, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inl ⟨l, by simp, fun B hB => ⟨[B, N], hmem B hB, ?_⟩⟩))
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
      · intro Δ hΔ
        rcases List.mem_cons.mp hΔ with rfl | hΔ
        · rw [seq_size2]
        · exact hsz Δ hΔ
      · intro Δ hΔ
        rcases List.mem_cons.mp hΔ with rfl | hΔ
        · exact pair_dep (le_max_left _ _) (le_max_right _ _)
        · exact hdep Δ hΔ
      · rw [List.length_cons]; omega
    | disj l =>
      have hN := neg_disj l
      set N := (disj l).neg with hNdef
      have hs := size_disj l
      have hchild : ∀ B ∈ l, B.size ≤ n := by
        intro B hB; have := child_size hB; omega
      obtain ⟨σ, hσ, hmem, hsz, hdep, hlen⟩ :=
        build ((disj l).size + N.size) (max (disj l).depth N.depth)
          (fun B => [disj l, B.neg]) l
          (by
            intro B hB
            obtain ⟨ρ, hh, hρ, hρsz, hρdep, hρlen⟩ := ih B (hchild B hB)
            have hnB : B.neg ∈ l.map neg := List.mem_map_of_mem hB
            have hsB := child_size hB
            have hsnB : B.neg.size ≤ N.size := by
              rw [hN, size_conj]; have := child_size hnB; omega
            have hdB := depth_disj_child hB
            have hdnB : B.neg.depth ≤ N.depth := by rw [hN]; exact depth_conj_child hnB
            refine ⟨ρ, hρ, ?_, ?_, ?_, ?_, ?_, hρlen⟩
            · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l, by simp, B, hB,
                [B, B.neg], List.mem_of_mem_head? hh, ?_⟩)))
              intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
            · intro Δ hΔ; have := hρsz Δ hΔ; omega
            · intro Δ hΔ F hF
              have := hρdep Δ hΔ F hF
              exact le_trans this (max_le_max hdB hdnB)
            · rw [seq_size2]; omega
            · exact pair_dep (le_max_left _ _) (le_trans hdnB (le_max_right _ _)))
      refine ⟨[disj l, N] :: σ, rfl, ⟨hσ, ?_⟩, ?_, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inl ⟨l.map neg, ?_, fun C hC => ?_⟩))
        · rw [← hN]; simp
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
          refine ⟨[disj l, B.neg], hmem B hB, ?_⟩
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
      · intro Δ hΔ
        rcases List.mem_cons.mp hΔ with rfl | hΔ
        · rw [seq_size2]
        · exact hsz Δ hΔ
      · intro Δ hΔ
        rcases List.mem_cons.mp hΔ with rfl | hΔ
        · exact pair_dep (le_max_left _ _) (le_max_right _ _)
        · exact hdep Δ hΔ
      · rw [List.length_cons]; omega

theorem main : OMA.R_opg_f_d_versus_f_d_1_R2.H2 := by
  intro d Γ hd A hA hnA
  obtain ⟨ρ, hh, hder, hsz, hdep, hlen⟩ := idA A.size A le_rfl
  have hAs : A.size ≤ Γ.size := mem_le_sum (List.mem_map_of_mem hA)
  have hnAs : A.neg.size ≤ Γ.size := mem_le_sum (List.mem_map_of_mem hnA)
  have hdA := hd A hA
  have hdnA := hd A.neg hnA
  refine ⟨Γ :: ρ, rfl, ⟨hder, Or.inr (Or.inl ⟨[A, A.neg], List.mem_of_mem_head? hh, ?_⟩)⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hA
    · exact hnA
  · intro Δ hΔ F hF
    rcases List.mem_cons.mp hΔ with rfl | hΔ
    · exact hd F hF
    · exact le_trans (hdep Δ hΔ F hF) (max_le hdA hdnA)
  · have hp : proofSize ρ ≤ ρ.length * (A.size + A.neg.size) := by
      unfold proofSize
      have := sum_le_len_mul (l := ρ.map Sequent.size) (M := A.size + A.neg.size)
        (fun x hx => by
          obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.mp hx
          exact hsz Δ hΔ)
      rwa [List.length_map] at this
    have hc : proofSize (Γ :: ρ) = Γ.size + proofSize ρ := by
      unfold proofSize; rw [List.map_cons, List.sum_cons]
    rw [hc]
    set N := Γ.size
    have h1 : ρ.length * (A.size + A.neg.size) ≤ (2 * N) * (2 * N) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : N * N ≤ N * (N * N) + 1 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · have := Nat.mul_le_mul_left N (show N ≤ N * N from Nat.le_mul_self N); omega
    have h3 : N + (2 * N) * (2 * N) ≤ (N + 1) ^ 3 := by ring_nf; nlinarith [h2]
    omega

end OMA.FdIdentity

theorem OMA.solution : OMA.R_opg_f_d_versus_f_d_1_R2.H2 := OMA.FdIdentity.main
