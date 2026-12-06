import OMAStatements.S_mo_284923

open OMA.S_mo_284923

namespace OMA.P_mo_284923

variable {B I : ℤ → Type*}
  [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (I n)]
  [∀ n, Module ℚ (B n)] [∀ n, Module ℚ (I n)]

lemma total_zero (D : SplitDifferential B I) (n : ℤ) :
    D.total n (0 : B n × I n) = 0 := by
  simp [SplitDifferential.total]

lemma total_sq (D : SplitDifferential B I) (n : ℤ) (x : B n × I n) :
    D.total (n+1) (D.total n x) = 0 := by
  apply Prod.ext
  · exact D.quotient_sq n x.1
  · change D.twisting (n+1) (D.quotient n x.1) +
        D.ideal (n+1) (D.twisting n x.1 + D.ideal n x.2) = 0
    rw [map_add, ← add_assoc, D.twisting_sq, D.ideal_sq, add_zero]

lemma zero_cycle (D : SplitDifferential B I) (m r p n : ℤ) :
    PageCycle D m r p n 0 := by
  simp [PageCycle, InFiltration, total_zero]

lemma vanishes (D : SplitDifferential B I) (m r : ℤ) (hm : 2 ≤ m)
    (hr : 2 ≤ r) (hc : r = m → CorrectionCriterion D) :
    PageDifferentialVanishes D m r := by
  intro p n x hx
  obtain ⟨hx, hd⟩ := hx
  by_cases hh : m < p+r
  · refine ⟨0, 0, zero_cycle D _ _ _ _, zero_cycle D _ _ _ _, ?_⟩
    rw [total_zero, add_zero]
    exact Prod.ext (hd.1 (by omega)) (hd.2 hh)
  by_cases hp : p+1 ≤ 0
  · refine ⟨0, x, zero_cycle D _ _ _ _, ⟨?_, ?_⟩, by simp⟩
    · exact ⟨fun h => False.elim (by omega), fun h => hx.2 (by omega)⟩
    · have he : p + 1 + (r - 1) = p + r := by omega
      simpa only [he] using hd
  by_cases hmid : p+r < m
  · refine ⟨D.total n x, 0, ⟨?_, ?_⟩, zero_cycle D _ _ _ _, ?_⟩
    · exact ⟨fun h => hd.1 (by omega), fun h => False.elim (by omega)⟩
    · rw [total_sq]
      simp [InFiltration]
    · rw [total_zero, add_zero]
  by_cases hpos : 0 < p
  · refine ⟨0, x, zero_cycle D _ _ _ _, ⟨?_, ?_⟩, by simp⟩
    · exact ⟨fun _ => hx.1 hpos, fun h => False.elim (by omega)⟩
    · have he : p + 1 + (r - 1) = p + r := by omega
      simpa only [he] using hd
  have hp0 : p = 0 := by omega
  subst p
  have hrm : r = m := by omega
  have hq : D.quotient n x.1 = 0 := hd.1 (by omega)
  obtain ⟨i, hi⟩ := hc hrm n x.1 hq
  refine ⟨0, (0, i + x.2), zero_cycle D _ _ _ _, ⟨?_, ?_⟩, ?_⟩
  · simp [InFiltration]
    omega
  · refine ⟨fun _ => by simp [SplitDifferential.total], fun h => False.elim (by omega)⟩
  · simp [SplitDifferential.total, hq, hi]

end OMA.P_mo_284923

open OMA.P_mo_284923

theorem OMA.solution : type_of% @OMA.S_mo_284923.main := by
  intro B I _ _ _ _ D m hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h n b hb
    have hx : PageCycle D m m 0 n (b, 0) := by
      simp [PageCycle, InFiltration, SplitDifferential.total, hb]
    obtain ⟨u, v, hu, hv, he⟩ := h m hm 0 n (b, 0) hx
    have hu0 : u = 0 := Prod.ext (hu.1.1 (by omega)) (hu.1.2 (by omega))
    have hv0 : v.1 = 0 := hv.1.1 (by omega)
    refine ⟨v.2, ?_⟩
    have h2 := congrArg Prod.snd he
    simpa [hu0, hv0, SplitDifferential.total] using h2.symm
  · intro h r hr
    exact vanishes D m r hm hr (fun _ => h)
  · intro r hr
    exact vanishes D m r hm (by omega) (fun h => False.elim (by omega))
