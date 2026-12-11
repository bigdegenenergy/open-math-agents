import OMAStatements.S_mo_127913

open OMA.S_mo_127913

namespace OMA.P_mo_127913

variable {I : Type*}

lemma alt_l (f σ : Equiv.Perm I) (i : I) :
    alternate f σ (Sum.inl i) = Sum.inr (f i) := rfl

lemma alt_r (f σ : Equiv.Perm I) (i : I) :
    alternate f σ (Sum.inr i) = Sum.inl (σ (f.symm i)) := rfl

lemma alt_two (f σ : Equiv.Perm I) (i : I) :
    (alternate f σ ^ 2) (Sum.inl i) = Sum.inl (σ i) := by
  rw [pow_two, Equiv.Perm.mul_apply, alt_l, alt_r, f.symm_apply_apply]

lemma alt_even (f σ : Equiv.Perm I) (k : ℕ) (i : I) :
    (alternate f σ ^ (2 * k)) (Sum.inl i) = Sum.inl ((σ ^ k) i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, alt_two, ih,
      pow_succ, Equiv.Perm.mul_apply]

lemma alt_odd (f σ : Equiv.Perm I) (k : ℕ) (i : I) :
    (alternate f σ ^ (2 * k + 1)) (Sum.inl i) = Sum.inr (f ((σ ^ k) i)) := by
  rw [pow_succ', Equiv.Perm.mul_apply, alt_even, alt_l]

lemma alt_visits (f σ : Equiv.Perm I) :
    visitsAll (alternate f σ) ↔ visitsAll σ := by
  constructor
  · intro h i j
    obtain ⟨n, hn⟩ := h (Sum.inl i) (Sum.inl j)
    have hn' : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases hn' with he | ho
    · rw [he, alt_even] at hn
      exact ⟨n / 2, Sum.inl.inj hn⟩
    · rw [ho, alt_odd] at hn
      cases hn
  · intro h
    have fromLeft : ∀ (i : I) (j : I ⊕ I), ∃ n : ℕ,
        (alternate f σ ^ n) (Sum.inl i) = j := by
      intro i j
      cases j with
      | inl j =>
        obtain ⟨k, hk⟩ := h i j
        exact ⟨2 * k, by rw [alt_even, hk]⟩
      | inr j =>
        obtain ⟨k, hk⟩ := h i (f.symm j)
        exact ⟨2 * k + 1, by rw [alt_odd, hk, f.apply_symm_apply]⟩
    intro i j
    cases i with
    | inl i => exact fromLeft i j
    | inr i =>
      obtain ⟨k, hk⟩ := fromLeft (σ (f.symm i)) j
      exact ⟨k + 1, by rw [pow_succ, Equiv.Perm.mul_apply, alt_r, hk]⟩

lemma alt_switch (f σ : Equiv.Perm I) : switchesParity (alternate f σ) :=
  ⟨fun i => ⟨f i, alt_l f σ i⟩, fun i => ⟨σ (f.symm i), alt_r f σ i⟩⟩

lemma switch_alt (X : Equiv.Perm (I ⊕ I)) (h : switchesParity X) :
    ∃ f σ : Equiv.Perm I, X = alternate f σ := by
  classical
  choose f hf using h.1
  choose g hg using h.2
  have hf' : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Sum.inl.inj
      apply X.injective
      rw [hf, hf, hij]
    · intro j
      obtain ⟨i, hi⟩ := X.surjective (Sum.inr j)
      cases i with
      | inl i => exact ⟨i, Sum.inr.inj ((hf i).symm.trans hi)⟩
      | inr i => rw [hg] at hi; cases hi
  have hg' : Function.Bijective g := by
    constructor
    · intro i j hij
      apply Sum.inr.inj
      apply X.injective
      rw [hg, hg, hij]
    · intro j
      obtain ⟨i, hi⟩ := X.surjective (Sum.inl j)
      cases i with
      | inl i => rw [hf] at hi; cases hi
      | inr i => exact ⟨i, Sum.inl.inj ((hg i).symm.trans hi)⟩
  let F := Equiv.ofBijective f hf'
  let G := Equiv.ofBijective g hg'
  refine ⟨F, F.trans G, ?_⟩
  ext i
  cases i with
  | inl i =>
    rw [alt_l]
    exact hf i
  | inr i =>
    rw [alt_r, Equiv.trans_apply, F.apply_symm_apply]
    exact hg i

end OMA.P_mo_127913

open OMA.P_mo_127913

theorem OMA.solution : type_of% @OMA.S_mo_127913.main := by
  intro m A B X
  constructor
  · rintro ⟨hv, hs, he⟩
    obtain ⟨f, σ, hx⟩ := switch_alt X hs
    subst X
    refine ⟨f, σ, (alt_visits f σ).mp hv, rfl, ?_⟩
    simpa only [pow_two, mul_assoc] using congrArg (fun z => A * z) he
  · rintro ⟨f, σ, hv, hx, he⟩
    subst X
    refine ⟨(alt_visits f σ).mpr hv, alt_switch f σ, ?_⟩
    apply mul_left_cancel (a := A)
    simpa only [pow_two, mul_assoc] using he
