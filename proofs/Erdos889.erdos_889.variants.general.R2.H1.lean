import OMAReductions.R_Erdos889_erdos_889_variants_general_R2
import Mathlib

-- Credit: @bigdegenenergy.

open Filter Topology Erdos889

private theorem factorial_offset_prime {l m p : ℕ} (hl : l ≤ m.factorial)
    (hp : p.Prime) (hlp : l < p) (hpm : p ≤ m) :
    p ∈ (((m.factorial - l) + l).primeFactors.filter
      (fun q => ∀ i ∈ Finset.range l, ¬ q ∣ (m.factorial - l) + i)) := by
  have heq := Nat.sub_add_cancel hl
  have hd : p ∣ m.factorial := hp.dvd_factorial.mpr hpm
  apply Finset.mem_filter.mpr
  constructor
  · rw [heq]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.factorial_ne_zero m⟩
  · intro i hi hdi
    have hi' := Finset.mem_range.mp hi
    have hdiff : m.factorial - ((m.factorial - l) + i) = l - i := by omega
    have hdiv := Nat.dvd_sub hd hdi
    rw [hdiff] at hdiv
    have hp_le := Nat.le_of_dvd (show 0 < l - i by omega) hdiv
    omega

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R2.H1 := by
  change ∀ l : ℕ, Tendsto (fun m : ℕ => v_l l (m.factorial - l)) atTop (𝓝 ⊤)
  intro l
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro r
  have hInf : {p : ℕ | p.Prime ∧ l < p}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max a l + 1)
    exact ⟨p, ⟨hprime, by omega⟩, by omega⟩
  obtain ⟨s, hs, hcard⟩ := hInf.exists_subset_card_eq (r + 1)
  refine eventually_atTop.mpr ⟨max l (s.sup id), ?_⟩
  intro m hm
  have hl : l ≤ m.factorial := (le_max_left _ _).trans (hm.trans (Nat.self_le_factorial m))
  have hv : s.card ≤ v (m.factorial - l) l := by
    apply Finset.card_le_card
    intro p hp
    have hp' : p.Prime ∧ l < p := hs hp
    have hpm : p ≤ m := (Finset.le_sup (f := id) hp).trans ((le_max_right _ _).trans hm)
    exact factorial_offset_prime hl hp'.1 hp'.2 hpm
  have hrv : r < v (m.factorial - l) l := by omega
  have hcast : (r : ℕ∞) < (v (m.factorial - l) l : ℕ∞) := by exact_mod_cast hrv
  refine hcast.trans_le ?_
  unfold v_l
  exact le_iSup_of_le l (le_iSup_of_le le_rfl le_rfl)
