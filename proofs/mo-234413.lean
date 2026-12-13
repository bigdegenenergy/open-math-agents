import OMAStatements.S_mo_234413

open OMA.S_mo_234413

namespace OMA.P_mo_234413

theorem prod_conj {G : Type} [Group G] (k : G) (l : List G) :
    (l.map (fun x => k * x * k⁻¹)).prod = k * l.prod * k⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp [mul_assoc]

end OMA.P_mo_234413

theorem OMA.solution : type_of% @OMA.S_mo_234413.main := by
  intro G inst S hsym hnormal hgen
  have bound (g : G) (l : List G) (hl : ∀ x ∈ l, x ∈ S) (hp : l.prod = g) :
      wordNorm S g ≤ l.length := by
    unfold wordNorm
    apply Nat.sInf_le
    exact ⟨l, rfl, hl, hp⟩
  have realized (g : G) :
      ∃ l : List G, l.length = wordNorm S g ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
    obtain ⟨l, hl, hp⟩ := hgen g
    have hn : {n : ℕ | ∃ w : List G, w.length = n ∧ (∀ x ∈ w, x ∈ S) ∧
        w.prod = g}.Nonempty := ⟨l.length, l, rfl, hl, hp⟩
    exact Nat.sInf_mem hn
  have inv_le (g : G) : wordNorm S g⁻¹ ≤ wordNorm S g := by
    obtain ⟨l, hlen, hl, hp⟩ := realized g
    rw [← hlen]
    calc
      wordNorm S g⁻¹ ≤ ((l.map (fun x => x⁻¹)).reverse).length := by
        apply bound
        · intro x hx
          rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, hy, rfl⟩
          exact hsym y (hl y hy)
        · rw [← List.prod_inv_reverse, hp]
      _ = l.length := by simp
  have conj_le (g k : G) : wordNorm S (k * g * k⁻¹) ≤ wordNorm S g := by
    obtain ⟨l, hlen, hl, hp⟩ := realized g
    rw [← hlen]
    calc
      wordNorm S (k * g * k⁻¹) ≤ (l.map (fun x => k * x * k⁻¹)).length := by
        apply bound
        · intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact hnormal y (hl y hy) k
        · rw [OMA.P_mo_234413.prod_conj, hp]
      _ = l.length := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hz
      obtain ⟨l, hlen, _, hp⟩ := realized g
      have he : l = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
      simpa [he] using hp.symm
    · rintro rfl
      exact Nat.le_zero.mp (bound 1 [] (by simp) (by simp))
  · intro g
    exact le_antisymm (inv_le g) (by simpa using inv_le g⁻¹)
  · intro g h
    obtain ⟨l, hlen, hl, hp⟩ := realized g
    obtain ⟨m, hmlen, hm, hmp⟩ := realized h
    rw [← hlen, ← hmlen, ← List.length_append]
    apply bound
    · intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hm x)
    · rw [List.prod_append, hp, hmp]
  · intro g k
    exact le_antisymm (conj_le g k) (by simpa [mul_assoc] using conj_le (k * g * k⁻¹) k⁻¹)
