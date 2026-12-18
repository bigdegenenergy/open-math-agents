import OMAStatements.S_mo_358119

open OMA.S_mo_358119

namespace OMA.P_mo_358119

def BoundedAdm (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ Finset.range (n + 1), q.Prime →
    ∃ r ∈ Finset.range q, ∀ h ∈ S, ¬ q ∣ r + h

instance (n : ℕ) (S : Finset ℕ) : Decidable (BoundedAdm n S) := by
  unfold BoundedAdm
  infer_instance

lemma adm_iff_bounded (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.range n) :
    Adm S ↔ BoundedAdm n S := by
  constructor
  · intro ha q _ hq
    obtain ⟨r, hr⟩ := ha q hq
    refine ⟨r % q, Finset.mem_range.mpr (Nat.mod_lt _ hq.pos), ?_⟩
    intro h hh hd
    have hz := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.add_mod (r % q) h q, Nat.mod_mod, ← Nat.add_mod] at hz
    exact hr h hh (Nat.dvd_iff_mod_eq_zero.mpr hz)
  · intro ha q hq
    by_cases hsmall : q ∈ Finset.range (n + 1)
    · obtain ⟨r, _, hr⟩ := ha q hsmall hq
      exact ⟨r, hr⟩
    · refine ⟨1, ?_⟩
      intro h hh hd
      have hlt := Finset.mem_range.mp (hs hh)
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + h) hd
      simp only [Finset.mem_range] at hsmall
      omega

def counted (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter (fun S => 0 ∈ S ∧ k ∈ S ∧ BoundedAdm n S)

lemma filter_eq (n k : ℕ) :
    open Classical in
    (Finset.range n).powerset.filter (fun S => 0 ∈ S ∧ k ∈ S ∧ Adm S) = counted n k := by
  classical
  ext S
  simp only [counted, Finset.mem_filter, Finset.mem_powerset]
  by_cases hs : S ⊆ Finset.range n
  · simp only [hs, adm_iff_bounded n S hs]
  · simp only [hs, false_and]

end OMA.P_mo_358119

open OMA.P_mo_358119

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  rw [filter_eq, filter_eq]
  decide +kernel
