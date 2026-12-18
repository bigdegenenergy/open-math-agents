import OMAReductions.R_mse_3286093_R3

-- Credit: @bigdegenenergy.
open OMA.S_mse_3286093 (L)

private theorem leyland_entry {a b : ℕ} (ha : 2 ≤ a) (h : L a b < 2 ^ 30) : b < 30 := by
  by_contra! hb
  have hp : 2 ^ 30 ≤ 2 ^ b := pow_le_pow_right₀ (by decide) hb
  have hq : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha b
  unfold L at h
  omega

private theorem leyland_swap (a b : ℕ) : L a b = L b a := by
  unfold L
  exact Nat.add_comm _ _

private def leylandPairs : List (ℕ × ℕ) :=
  ((List.range 30).flatMap fun a => (List.range 30).map fun b => (a, b)).filter
    (fun p => decide (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ L p.1 p.2 < 2 ^ 30))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem leyland_nodup : (leylandPairs.map (fun p => L p.1 p.2)).Nodup := by
  decide

private theorem leyland_mem {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ≤ b)
    (h : L a b < 2 ^ 30) : (a, b) ∈ leylandPairs := by
  have hbl := leyland_entry ha h
  have hal := leyland_entry hb ((leyland_swap a b) ▸ h)
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨a, List.mem_range.mpr hal, ?_⟩, ?_⟩
  · exact List.mem_map.mpr ⟨b, List.mem_range.mpr hbl, rfl⟩
  · exact decide_eq_true ⟨ha, hab, h⟩

private theorem leyland_sorted {a b m n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hab : a ≤ b) (hmn : m ≤ n)
    (hs : L a b < 2 ^ 30) (he : L a b = L m n) : a = m ∧ b = n := by
  have hp := List.inj_on_of_nodup_map leyland_nodup (leyland_mem ha hb hab hs)
    (leyland_mem hm hn hmn (he ▸ hs)) he
  exact Prod.mk.inj hp

theorem OMA.solution : OMA.R_mse_3286093_R3.H1 := by
  intro a b m n ha hb hm hn hs he
  rcases le_total a b with hab | hba <;> rcases le_total m n with hmn | hnm
  · exact Or.inl (leyland_sorted ha hb hm hn hab hmn hs he)
  · exact Or.inr (leyland_sorted ha hb hn hm hab hnm hs (he.trans (leyland_swap m n)))
  · obtain ⟨hbm, han⟩ := leyland_sorted hb ha hm hn hba hmn ((leyland_swap a b) ▸ hs)
      ((leyland_swap b a).trans he)
    exact Or.inr ⟨han, hbm⟩
  · obtain ⟨hbn, ham⟩ := leyland_sorted hb ha hn hm hba hnm ((leyland_swap a b) ▸ hs)
      ((leyland_swap b a).trans (he.trans (leyland_swap m n)))
    exact Or.inl ⟨ham, hbn⟩
