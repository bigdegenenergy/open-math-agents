import OMAReductions.R_mo_316921_R2

/- Credit: @bigdegenenergy. -/

namespace OMA.MO316921Small

private theorem injectiveTwo {α : Type*} {f : Fin 2 → α} (h01 : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim

private theorem injectiveThree {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 h).elim
    | exact (h01 h.symm).elim
    | exact (h02 h).elim
    | exact (h02 h.symm).elim
    | exact (h12 h).elim
    | exact (h12 h.symm).elim

-- A proper coloring of a three-by-three array has a rainbow transversal.
private theorem rainbowThree {α : Type*} (f : Fin 3 → Fin 3 → α)
    (hr : ∀ i, Function.Injective (f i))
    (hc : ∀ j, Function.Injective (fun i => f i j)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i => f i (σ i)) := by
  classical
  by_contra h
  have bad (σ : Equiv.Perm (Fin 3)) :
      f 0 (σ 0) = f 1 (σ 1) ∨ f 0 (σ 0) = f 2 (σ 2) ∨ f 1 (σ 1) = f 2 (σ 2) := by
    by_contra! hd
    exact h ⟨σ, injectiveThree (f := fun i => f i (σ i)) hd.1 hd.2.1 hd.2.2⟩
  have b012 : f 0 0 = f 1 1 ∨ f 0 0 = f 2 2 ∨ f 1 1 = f 2 2 := bad (Equiv.refl _)
  have b021 : f 0 0 = f 1 2 ∨ f 0 0 = f 2 1 ∨ f 1 2 = f 2 1 := by
    simpa [Equiv.swap_apply_def] using bad (Equiv.swap 1 2)
  have b102 : f 0 1 = f 1 0 ∨ f 0 1 = f 2 2 ∨ f 1 0 = f 2 2 := by
    simpa [Equiv.swap_apply_def] using bad (Equiv.swap 0 1)
  have b210 : f 0 2 = f 1 1 ∨ f 0 2 = f 2 0 ∨ f 1 1 = f 2 0 := by
    simpa [Equiv.swap_apply_def] using bad (Equiv.swap 0 2)
  have b120 : f 0 1 = f 1 2 ∨ f 0 1 = f 2 0 ∨ f 1 2 = f 2 0 := by
    simpa [Equiv.swap_apply_def] using bad ((Equiv.swap 0 1).trans (Equiv.swap 0 2))
  have b201 : f 0 2 = f 1 0 ∨ f 0 2 = f 2 1 ∨ f 1 0 = f 2 1 := by
    simpa [Equiv.swap_apply_def] using bad ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
  have r001 : f 0 0 ≠ f 0 1 := (hr 0).ne (by decide)
  have r002 : f 0 0 ≠ f 0 2 := (hr 0).ne (by decide)
  have r012 : f 0 1 ≠ f 0 2 := (hr 0).ne (by decide)
  have r101 : f 1 0 ≠ f 1 1 := (hr 1).ne (by decide)
  have r102 : f 1 0 ≠ f 1 2 := (hr 1).ne (by decide)
  have r112 : f 1 1 ≠ f 1 2 := (hr 1).ne (by decide)
  have r201 : f 2 0 ≠ f 2 1 := (hr 2).ne (by decide)
  have r202 : f 2 0 ≠ f 2 2 := (hr 2).ne (by decide)
  have r212 : f 2 1 ≠ f 2 2 := (hr 2).ne (by decide)
  have c001 : f 0 0 ≠ f 1 0 := (hc 0).ne (by decide)
  have c002 : f 0 0 ≠ f 2 0 := (hc 0).ne (by decide)
  have c012 : f 1 0 ≠ f 2 0 := (hc 0).ne (by decide)
  have c101 : f 0 1 ≠ f 1 1 := (hc 1).ne (by decide)
  have c102 : f 0 1 ≠ f 2 1 := (hc 1).ne (by decide)
  have c112 : f 1 1 ≠ f 2 1 := (hc 1).ne (by decide)
  have c201 : f 0 2 ≠ f 1 2 := (hc 2).ne (by decide)
  have c202 : f 0 2 ≠ f 2 2 := (hc 2).ne (by decide)
  have c212 : f 1 2 ≠ f 2 2 := (hc 2).ne (by decide)
  grind only

private theorem pairChoice {G : Type*} [Group G] {x y : G} (hxy : x ≠ y)
    (hcube : Function.Injective (fun t : G => t ^ (3 : ℕ))) :
    x ≠ y ^ (2 : ℕ) ∨ y ≠ x ^ (2 : ℕ) := by
  by_contra! h
  have h4 : x = x ^ (4 : ℕ) := calc
    x = y ^ (2 : ℕ) := h.1
    _ = (x ^ (2 : ℕ)) ^ (2 : ℕ) := congrArg (fun t : G => t ^ (2 : ℕ)) h.2
    _ = _ := (pow_mul x 2 2).symm
  have hh : x ^ (3 : ℕ) * x = 1 * x := by
    simpa only [one_mul, ← pow_succ] using h4.symm
  have hx : x = 1 := hcube (by simpa only [one_pow] using mul_right_cancel hh)
  exact hxy (by simpa only [hx, one_pow] using h.2.symm)

private theorem powerColumn {G : Type*} [Group G] {x : G} (hx : x ≠ 1)
    (hsq : Function.Injective (fun t : G => t ^ (2 : ℕ))) :
    Function.Injective (fun i : Fin 3 => x ^ ((i : ℕ) + 1)) := by
  apply injectiveThree
  · change x ^ (1 : ℕ) ≠ x ^ (2 : ℕ)
    intro h
    have hh : x * 1 = x * x := by simpa only [mul_one, ← pow_two, pow_one] using h
    exact hx (mul_left_cancel hh).symm
  · change x ^ (1 : ℕ) ≠ x ^ (3 : ℕ)
    intro h
    have hh : 1 * x = x ^ (2 : ℕ) * x := by simpa only [one_mul, ← pow_succ, pow_one] using h
    exact hx (hsq (by simpa only [one_pow] using (mul_right_cancel hh).symm))
  · change x ^ (2 : ℕ) ≠ x ^ (3 : ℕ)
    intro h
    have hh : x ^ (2 : ℕ) * 1 = x ^ (2 : ℕ) * x := by simpa only [mul_one, ← pow_succ] using h
    exact hx (mul_left_cancel hh).symm

private theorem powersWithLastOne {G : Type*} [Group G] {b : Fin 3 → G}
    (hb : Function.Injective b) (h2 : b 2 = 1) (h01 : b 0 ≠ b 1 ^ (2 : ℕ))
    (hsq : Function.Injective (fun t : G => t ^ (2 : ℕ))) :
    Function.Injective (fun i : Fin 3 => b i ^ ((i : ℕ) + 1)) := by
  apply injectiveThree
  · change b 0 ^ (1 : ℕ) ≠ b 1 ^ (2 : ℕ)
    simpa only [pow_one] using h01
  · change b 0 ^ (1 : ℕ) ≠ b 2 ^ (3 : ℕ)
    rw [pow_one, h2, one_pow, ← h2]
    exact hb.ne (by decide)
  · change b 1 ^ (2 : ℕ) ≠ b 2 ^ (3 : ℕ)
    rw [h2, one_pow, ← one_pow (M := G) 2, ← h2]
    exact hsq.ne (hb.ne (by decide))

private theorem twoOrder {G : Type*} [Group G] {a : Fin 2 → G}
    (ha : Function.Injective a)
    (hcube : Function.Injective (fun t : G => t ^ (3 : ℕ))) :
    ∃ σ : Equiv.Perm (Fin 2), Function.Injective (fun i => a (σ i) ^ ((i : ℕ) + 1)) := by
  rcases pairChoice (ha.ne (show (0 : Fin 2) ≠ 1 by decide)) hcube with h | h
  · refine ⟨Equiv.refl _, injectiveTwo ?_⟩
    change a 0 ^ (1 : ℕ) ≠ a 1 ^ (2 : ℕ)
    simpa only [pow_one] using h
  · refine ⟨Equiv.swap 0 1, injectiveTwo ?_⟩
    change a 1 ^ (1 : ℕ) ≠ a 0 ^ (2 : ℕ)
    simpa only [pow_one] using h

private theorem threeOrder {G : Type*} [Group G] {a : Fin 3 → G}
    (ha : Function.Injective a)
    (hsq : Function.Injective (fun t : G => t ^ (2 : ℕ)))
    (hcube : Function.Injective (fun t : G => t ^ (3 : ℕ))) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i => a (σ i) ^ ((i : ℕ) + 1)) := by
  classical
  by_cases h : ∃ j, a j = 1
  · obtain ⟨j, hj⟩ := h
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 j
    let b : Fin 3 → G := a ∘ σ
    have hb : Function.Injective b := ha.comp σ.injective
    have h2 : b 2 = 1 := by simpa [b, σ] using hj
    rcases pairChoice (hb.ne (show (0 : Fin 3) ≠ 1 by decide)) hcube with h01 | h10
    · exact ⟨σ, powersWithLastOne hb h2 h01 hsq⟩
    · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have ht : Function.Injective (b ∘ τ) := hb.comp τ.injective
      exact ⟨τ.trans σ, powersWithLastOne ht h2 h10 hsq⟩
  · let f := fun i j : Fin 3 => a j ^ ((i : ℕ) + 1)
    have hr (i : Fin 3) : Function.Injective (f i) := by
      fin_cases i
      · intro j k he
        apply ha
        change a j ^ (1 : ℕ) = a k ^ (1 : ℕ) at he
        simpa only [pow_one] using he
      · exact hsq.comp ha
      · exact hcube.comp ha
    exact rainbowThree f hr (fun j => powerColumn (fun hj => h ⟨j, hj⟩) hsq)

private theorem ofPermutation {G : Type*} [Group G] {A : Finset G} {n : ℕ}
    (hn : A.card = n)
    (h : ∀ a : Fin n → G, Function.Injective a →
      ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => a (σ i) ^ ((i : ℕ) + 1))) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin A.card => a i ^ ((i : ℕ) + 1)) := by
  subst n
  let e : Fin A.card ≃ ↥A := (Finset.equivFinOfCardEq rfl).symm
  obtain ⟨σ, hσ⟩ := h (fun i => (e i : G)) (Subtype.val_injective.comp e.injective)
  let e' := σ.trans e
  refine ⟨fun i => (e' i : G), Subtype.val_injective.comp e'.injective, ?_, hσ⟩
  ext x
  change (∃ i, (e' i : G) = x) ↔ x ∈ A
  constructor
  · rintro ⟨i, rfl⟩
    exact (e' i).property
  · intro hx
    obtain ⟨i, hi⟩ := e'.surjective (⟨x, hx⟩ : ↥A)
    exact ⟨i, congrArg Subtype.val hi⟩

end OMA.MO316921Small

open OMA.MO316921Small in
theorem OMA.solution : OMA.R_mo_316921_R2.H1 := by
  intro G _ _ _ A hpos hsmall hp
  have powerInj (m : ℕ) (hm : m ≠ 0) (hlt : m < (Fintype.card G).minFac) :
      Function.Injective (fun t : G => t ^ m) := by
    have hcop : (Nat.card G).Coprime m := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.coprime_of_lt_minFac hm hlt
    exact (hcop.pow_left_bijective (G := G)).1
  have hsizes : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hsizes with h1 | h2 | h3
  · apply ofPermutation h1
    intro a ha
    exact ⟨Equiv.refl _, fun _ _ _ => Subsingleton.elim _ _⟩
  · apply ofPermutation h2
    intro a ha
    exact twoOrder ha (powerInj 3 (by decide) (by omega))
  · apply ofPermutation h3
    intro a ha
    exact threeOrder ha (powerInj 2 (by decide) (by omega)) (powerInj 3 (by decide) (by omega))
