import OMAStatements.S_mo_275693

open OMA.S_mo_275693

namespace OMA.P_mo_275693

theorem finSum_ge (n : Nat) : ∀ (p : Nat) (f : Fin p → Nat), (∀ i, n ≤ f i) → n * p ≤ finSum f := by
  intro p
  induction p with
  | zero => intro f _; simp [finSum]
  | succ p ih =>
    intro f hf
    show n * (p + 1) ≤ f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)
    have h1 := ih (fun i => f i.succ) (fun i => hf _)
    have h2 := hf ⟨0, Nat.zero_lt_succ _⟩
    rw [Nat.mul_succ]
    omega

theorem finSum_const (n : Nat) : ∀ (p : Nat), finSum (fun _ : Fin p => n) = n * p := by
  intro p
  induction p with
  | zero => simp [finSum]
  | succ p ih =>
    show n + finSum (fun _ : Fin p => n) = n * (p + 1)
    rw [ih, Nat.mul_succ]
    omega

theorem smash_vanish (n : Nat) (H : BarrattEcclesHomology n) :
    ∀ p, 1 ≤ p → ∀ i, i < n * p → H.H_smash p i := by
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      exact H.base_vanish i (by simpa using hi)
    · apply H.kunneth_step p i hpos
      · intro a b hab
        by_cases ha : a < n * p
        · exact Or.inl (ih hpos a ha)
        · right
          apply H.base_vanish
          rw [Nat.mul_succ] at hi
          omega
      · intro a b hab
        by_cases ha : a < n * p
        · exact Or.inl (ih hpos a ha)
        · right
          apply H.base_vanish
          rw [Nat.mul_succ] at hi
          omega

end OMA.P_mo_275693

open OMA.P_mo_275693 in
theorem OMA.solution : type_of% @OMA.S_mo_275693.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X p q hp hX z
    refine Quot.ind (r := DpRel X p q) (β := fun z => z = dpPt X p q) ?_ z
    intro a
    rcases a with ⟨w, s⟩
    cases s with
    | none => exact Quot.sound (DpRel.base w _)
    | some t => exact absurd (hX _) (t.2 ⟨0, hp⟩)
  · intro X p q _
    let f' : GammaFilt X p q → DpSimplex X p q := fun a =>
      if h : a.1.val = p then cast (congrArg (fun k => DpSimplex X k q) h) a.2 else dpPt X p q
    refine ⟨Quot.lift f' ?_, fun y => Quot.mk _ ⟨⟨p, Nat.lt_succ_self p⟩, y⟩, ?_, ?_⟩
    · intro a b hab
      cases hab with
      | collapse_lower => rename_i h1 h2; simp [f', Nat.ne_of_lt h1, Nat.ne_of_lt h2]
      | collapse_to_top_pt => rename_i h1; simp [f', Nat.ne_of_lt h1]
    · intro x
      obtain ⟨a, rfl⟩ := Quot.exists_rep x
      rcases a with ⟨⟨k, hk⟩, z⟩
      by_cases h : k = p
      · subst h
        simp [f']
        rfl
      · have hlt : k < p := by omega
        simp only [f', h, dite_false]
        exact (Quot.sound (FiltQuotRel.collapse_to_top_pt ⟨⟨k, hk⟩, z⟩ hlt)).symm
    · intro y
      simp [f']
  · intro C n p hC
    refine ⟨fun c => finSum_ge n p _ (fun i => hC _), fun c => ?_⟩
    have := finSum_ge n p (fun i => C.dim (c.2 i)) (fun i => hC _)
    show n * p ≤ c.1 + finSum (fun i => C.dim (c.2 i))
    omega
  · intro n H p i hp hi
    refine ⟨smash_vanish n H p hp i hi, ?_⟩
    apply H.serre_converge
    intro s t hst
    exact H.e2_from_coeff p s t (smash_vanish n H p hp t (by omega))
  · intro n H F _
    have hrel : ∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i := by
      intro p
      induction p with
      | zero => intro i hp; omega
      | succ p ih =>
        intro i _ hi
        rcases Nat.eq_zero_or_pos p with h0 | hpos
        · subst h0; exact F.rel_base i
        · apply F.les_step p i hpos (ih i hpos hi)
          apply H.serre_converge
          intro s t hst
          exact H.e2_from_coeff _ s t (smash_vanish n H (p + 1) (by omega) t (by
            have : 2 * n ≤ n * (p + 1) := by
              rw [Nat.mul_comm 2 n]; exact Nat.mul_le_mul_left n (show 2 ≤ p + 1 by omega)
            omega))
    exact ⟨hrel, fun i hi => F.colimit_step i (fun p hp => hrel p i hp hi)⟩
  · intro n p
    exact ⟨fun _ => Nat.le_refl n, ⟨fun _ => (), finSum_const n p⟩⟩
