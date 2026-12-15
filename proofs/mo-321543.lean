import OMAStatements.S_mo_321543

open OMA.S_mo_321543
open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := by
  intro h
  have hc := (h ℵ₀ le_rfl).mp isSuccLimit_aleph0
  have hfinite (n : ℕ) : ℵ_ (n : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀ := by
    induction n with
    | zero => simpa only [Nat.cast_zero, aleph_zero] using Cardinal.cantor ℵ₀
    | succ n ih =>
      rw [Nat.cast_succ, aleph_add_one]
      exact hc.succ_lt ih
  have hle : ℵ_ (ω : Ordinal.{0}) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
    apply (isNormal_aleph.le_iff_forall_le isSuccLimit_omega0).2
    intro a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    exact (hfinite n).le
  constructor
  · refine hle.lt_of_ne ?_
    intro he
    have hcof := lt_cof_ord_power (a := (ℵ₀ : Cardinal.{0})) le_rfl Cardinal.one_lt_two
    rw [← he, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at hcof
    exact (lt_irrefl _) hcof
  · have hs : IsStrongLimit (ℶ_ (ω : Ordinal.{0})) :=
      isStrongLimit_beth.mpr isSuccLimit_omega0.isSuccPrelimit
    have hbcof : (ℶ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
      exact (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth)
        isSuccLimit_omega0).trans cof_omega0
    have hbgt : ℵ₀ < ℶ_ (ω : Ordinal.{0}) := by
      rw [← beth_zero]
      exact isNormal_beth.strictMono Ordinal.omega0_pos
    exact ⟨_, hs, ⟨hs.aleph0_le, hbcof.trans_ne hbgt.ne⟩,
      ((h _ hs.aleph0_le).mp hs.isSuccLimit).succ_lt (Cardinal.cantor _)⟩
