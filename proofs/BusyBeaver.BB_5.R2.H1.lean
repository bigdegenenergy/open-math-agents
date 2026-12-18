import OMAReductions.R_BusyBeaver_BB_5_R2

/-! A halting machine that preserves the blank tape visits each live state at most once. -/

-- Credit: @bigdegenenergy
open Turing Turing.BusyBeaver

private theorem move_blank {Γ : Type*} [Inhabited Γ] (d : Dir) :
    (Tape.mk₁ ([] : List Γ)).move d = Tape.mk₁ [] := by
  let L : ListBlank Γ := ListBlank.mk []
  have hcons : L.cons (default : Γ) = L := by
    simpa only [show L.tail = L by rfl, show L.head = (default : Γ) by rfl] using
      ListBlank.cons_head_tail L
  cases d
  · change (⟨default, L, L.cons default⟩ : Tape Γ) = ⟨default, L, L⟩
    rw [hcons]
  · change (⟨default, L.cons default, L⟩ : Tape Γ) = ⟨default, L, L⟩
    rw [hcons]

private theorem blank_run {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ)
    (hblank : ∀ q a p s, M q a = some (p, s) → s.symbol = default)
    (i : ℕ) (c : Cfg Γ Λ)
    (hc : M.multiStep (Machine.init []) i = some c) : c.tape = Tape.mk₁ [] := by
  induction i generalizing c with
  | zero =>
    rw [Machine.multiStep_zero] at hc
    cases Option.some.inj hc
    rfl
  | succ i ih =>
    rw [Machine.multiStep_succ] at hc
    cases he : M.multiStep (Machine.init []) i with
    | none => simp [he] at hc
    | some b =>
      have hb := ih b he
      rcases b with ⟨_ | q, T⟩
      · simp [he, Machine.step] at hc
      · change T = Tape.mk₁ [] at hb
        subst T
        rw [he, Option.bind_some]
          at hc
        cases hh : M q (Tape.mk₁ []).head with
        | none => simp [Machine.step, hh] at hc
        | some ps =>
          rcases ps with ⟨p, a, d⟩
          have ha : a = default := hblank _ _ _ _ hh
          subst a
          simp only [Machine.step, hh, Option.map_some, Option.some.injEq] at hc
          subst c
          change ((Tape.mk₁ []).write default).move d = Tape.mk₁ ([] : List Γ)
          rw [show (default : Γ) = (Tape.mk₁ []).head by rfl, Tape.write_self, move_blank]

private theorem shift_eq {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) {i j : ℕ}
    (h : M.multiStep (Machine.init []) i = M.multiStep (Machine.init []) j) (k : ℕ) :
    M.multiStep (Machine.init []) (i + k) = M.multiStep (Machine.init []) (j + k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, Machine.multiStep_succ,
      Machine.multiStep_succ, ih]

theorem OMA.solution : OMA.R_BusyBeaver_BB_5_R2.H1 := by
  classical
  intro C hblank
  let M := C.M
  have hex : ∃ n, M.HaltsAfter (Machine.init []) n :=
    (Machine.isHalting_iff_exists_haltsAt M).mp C.M_isHalting
  let n := Nat.find hex
  have hn : M.multiStep (Machine.init []) (n + 1) = none := Nat.find_spec hex
  have hmin : ∀ t < n, ¬ M.HaltsAfter (Machine.init []) t :=
    fun _ ht => Nat.find_min hex ht
  have hle : n ≤ 5 := by
    by_contra! hgt
    have hlive (i : Fin 6) : ∃ (q : C.Λ) (T : Tape C.Γ),
        M.multiStep (Machine.init []) i.val = some ⟨some q, T⟩ :=
      M.exists_of_not_haltsAfter _ _ (hmin _ (by omega : i.val < n))
    let f (i : Fin 6) : C.Λ := (hlive i).choose
    have hf (i : Fin 6) :
        M.multiStep (Machine.init []) i.val = some ⟨some (f i), Tape.mk₁ []⟩ := by
      obtain ⟨T, hT⟩ := (hlive i).choose_spec
      have hTape : T = Tape.mk₁ [] := blank_run M hblank _ _ hT
      rw [hT, hTape]
    have no_repeat (i j : Fin 6) (hij : i.val < j.val) (heq : f i = f j) : False := by
      have e : M.multiStep (Machine.init []) i.val = M.multiStep (Machine.init []) j.val := by
        rw [hf i, hf j, heq]
      have hshift := shift_eq M e (n + 1 - j.val)
      rw [show j.val + (n + 1 - j.val) = n + 1 by omega, hn] at hshift
      have hp : i.val + (n + 1 - j.val) - 1 < n := by omega
      apply hmin _ hp
      change M.multiStep (Machine.init []) (i.val + (n + 1 - j.val) - 1 + 1) = none
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i.val + (n + 1 - j.val))]
    have hinj : Function.Injective f := by
      intro i j e
      obtain h | h | h := lt_trichotomy i.val j.val
      · exact (no_repeat i j h e).elim
      · exact Fin.ext h
      · exact (no_repeat j i h e.symm).elim
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, C.Λ_card] at hcard
    omega
  have hbound : M.haltingNumber ≤ (n : ENat) := by
    unfold Machine.haltingNumber
    exact sInf_le ⟨n, hn, rfl⟩
  exact hbound.trans (by exact_mod_cast hle)
