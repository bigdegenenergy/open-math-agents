import OMAStatements.S_mo_339690
import Mathlib

open OMA.S_mo_339690

namespace OMA.P_mo_339690

theorem embed2_apply (x : ZMod 2) : embed2 x = if x = 0 then 0 else 2 := rfl

theorem z2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem two_lift {G : Type} [AddCommGroup G] (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4)
    (h : IsDual4Lift ψ χ) : VanishesOnTwoTorsion ψ := by
  intro g hg
  have h1 := h g
  rw [← map_add, hg, map_zero] at h1
  by_contra hx
  have h2 : ψ g = 1 := (z2_cases _).resolve_left hx
  rw [h2, embed2_apply] at h1
  exact absurd h1 (by decide)

theorem nat_embed (n : ℕ) : ((n : ZMod 4) + n) = embed2 (n : ZMod 2) := by
  rw [← ZMod.natCast_mod n 4, ← ZMod.natCast_mod n 2]
  have : n % 2 = n % 4 % 2 := (Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 4)).symm
  rw [this]
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at hr ⊢
  interval_cases r <;> simp [embed2_apply] <;> decide

theorem psi_apply {m : ℕ} [NeZero m] (ψ : ZMod m →+ ZMod 2) (g : ZMod m) :
    ψ g = (g.val : ZMod 2) * ψ 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val g]
  rw [← nsmul_one, map_nsmul, nsmul_eq_mul]

theorem z2_add : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide

theorem z2_self : ∀ x : ZMod 2, x + x = 0 := by decide

theorem z2_mul : ∀ x y : ZMod 2, y * x = if x = 1 then y else 0 := by decide

theorem z2_split : ∀ x y : ZMod 2,
    y = (if x = 0 then y else 0) + (if x = 1 then y else 0) := by decide

theorem part1b : ∀ (m : ℕ), 1 ≤ m → ∀ ψ : ZMod m →+ ZMod 2,
    (∃ χ : ZMod m →+ ZMod 4, IsDual4Lift ψ χ) ↔ VanishesOnTwoTorsion ψ := by
  intro m hm ψ
  haveI : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨χ, hχ⟩
    exact two_lift ψ χ hχ
  · intro hv
    rcases z2_cases (ψ 1) with h1 | h1
    · refine ⟨0, fun g => ?_⟩
      rw [psi_apply, h1, mul_zero]
      simp [embed2_apply]
    · have h2 : 2 ∣ m := by
        have := map_nsmul ψ m 1
        rw [nsmul_one, ZMod.natCast_self, map_zero, h1, nsmul_one] at this
        exact (ZMod.natCast_eq_zero_iff _ _).1 this.symm
      obtain ⟨k, hk⟩ := h2
      have h4 : 4 ∣ m := by
        have hg : ((k : ℕ) : ZMod m) + (k : ZMod m) = 0 := by
          rw [← Nat.cast_add, show k + k = m by omega, ZMod.natCast_self]
        have := hv _ hg
        rw [psi_apply, h1, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
        obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).1 this
        exact ⟨j, by omega⟩
      refine ⟨(ZMod.castHom h4 (ZMod 4)).toAddMonoidHom, fun g => ?_⟩
      show (ZMod.cast g : ZMod 4) + ZMod.cast g = _
      rw [psi_apply, h1, mul_one, ZMod.cast_eq_val]
      exact nat_embed _

theorem part1c : ∀ (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (ψ : G₁ × G₂ →+ ZMod 2),
    (∃ χ : G₁ × G₂ →+ ZMod 4, IsDual4Lift ψ χ) ↔
      (∃ χ₁ : G₁ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inl G₁ G₂)) χ₁) ∧
      (∃ χ₂ : G₂ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inr G₁ G₂)) χ₂) := by
  intro G₁ G₂ _ _ ψ
  constructor
  · rintro ⟨χ, hχ⟩
    exact ⟨⟨χ.comp (AddMonoidHom.inl G₁ G₂), fun g => hχ _⟩,
      ⟨χ.comp (AddMonoidHom.inr G₁ G₂), fun g => hχ _⟩⟩
  · rintro ⟨⟨χ₁, h₁⟩, ⟨χ₂, h₂⟩⟩
    refine ⟨χ₁.coprod χ₂, fun g => ?_⟩
    obtain ⟨g1, g2⟩ := g
    have e : ((g1, g2) : G₁ × G₂) = AddMonoidHom.inl G₁ G₂ g1 + AddMonoidHom.inr G₁ G₂ g2 := by
      simp
    have a1 : χ₁ g1 + χ₁ g1 = embed2 (ψ (AddMonoidHom.inl G₁ G₂ g1)) := h₁ g1
    have a2 : χ₂ g2 + χ₂ g2 = embed2 (ψ (AddMonoidHom.inr G₁ G₂ g2)) := h₂ g2
    show χ₁ g1 + χ₂ g2 + (χ₁ g1 + χ₂ g2) = embed2 (ψ (g1, g2))
    rw [e, map_add ψ, map_add embed2, ← a1, ← a2]
    abel

theorem part1d : ∀ m : ℕ, 1 ≤ m →
    ((∃ χ : ZMod m →+ ZMod 4, Function.Surjective χ) ↔ 4 ∣ m) := by
  intro m hm
  haveI : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨χ, hχ⟩
    obtain ⟨g, hg⟩ := hχ 1
    have := map_nsmul χ m g
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero, hg, nsmul_one] at this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this.symm
  · intro h4
    exact ⟨(ZMod.castHom h4 (ZMod 4)).toAddMonoidHom, ZMod.castHom_surjective h4⟩

theorem part2 : ∀ (t : ℕ) (R : Matrix (Fin t) (Fin t) (ZMod 2)),
      IsRedeiMatrix R →
      (∀ i : Fin t, ∑ j : Fin t, R i j = 0) ∧
      Matrix.mulVec R (fun _ => (1 : ZMod 2)) = 0 ∧
      (∀ v : Fin t → ZMod 2, IsRedeiSplitting R v ↔ Matrix.mulVec R v = 0) := by
  intro t R hR
  have row : ∀ i, ∑ j, R i j = 0 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hR i]
    exact z2_self _
  have key : ∀ (v : Fin t → ZMod 2) i, (Matrix.mulVec R v) i =
      ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
    intro v i
    rw [Finset.sum_filter]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => z2_mul _ _
  have comp : ∀ (v : Fin t → ZMod 2) i,
      ∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j =
        ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
    intro v i
    have hs : ∑ j, R i j = ∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j +
        ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => z2_split _ _
    rw [row i] at hs
    exact z2_add _ _ hs
  refine ⟨row, ?_, ?_⟩
  · funext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    exact row i
  · intro v
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      rw [key, Pi.zero_apply]
      rcases z2_cases (v i) with hv | hv
      · exact h0 i hv
      · rw [← comp]
        exact h1 i hv
    · intro h
      have h' : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j = 0 := fun i => by
        rw [← key, h]
        rfl
      exact ⟨fun i _ => h' i, fun i _ => by rw [comp]; exact h' i⟩

theorem bnd {D a b c : ℤ} (h : IsReducedForm D a b c) : 3 * a ^ 2 ≤ D := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hac : a * a ≤ a * c := by nlinarith
  nlinarith

theorem red15 : ∀ a b c : ℤ, IsReducedForm 15 a b c ↔ (a, b, c) = (1, 1, 4) ∨ (a, b, c) = (2, 1, 2) := by
  intro a b c
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    have hb := bnd h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have ha : a ≤ 2 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num [IsReducedForm]

theorem red20 : ∀ a b c : ℤ, IsReducedForm 20 a b c ↔ (a, b, c) = (1, 0, 5) ∨ (a, b, c) = (2, 2, 3) := by
  intro a b c
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    have hb := bnd h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have ha : a ≤ 2 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num [IsReducedForm]

theorem red39 : ∀ a b c : ℤ, IsReducedForm 39 a b c ↔
        (a, b, c) = (1, 1, 10) ∨ (a, b, c) = (2, -1, 5) ∨
        (a, b, c) = (2, 1, 5) ∨ (a, b, c) = (3, 3, 4) := by
  intro a b c
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    have hb := bnd h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have ha : a ≤ 3 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      norm_num [IsReducedForm]

theorem red56 : ∀ a b c : ℤ, IsReducedForm 56 a b c ↔
        (a, b, c) = (1, 0, 14) ∨ (a, b, c) = (2, 0, 7) ∨
        (a, b, c) = (3, -2, 5) ∨ (a, b, c) = (3, 2, 5) := by
  intro a b c
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    have hb := bnd h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have ha : a ≤ 4 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      norm_num [IsReducedForm]

theorem part4a : ∀ (p : ℕ) [Fact (Nat.Prime p)], p % 4 = 1 →
    ∀ a : ZMod p, a ≠ 0 → (∃ x : ZMod p, x ^ 4 = a) → a ^ ((p - 1) / 4) = 1 := by
  intro p _ hp a ha hx
  obtain ⟨x, hx⟩ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply ha
    rw [← hx]
    simp
  rw [← hx, ← pow_mul]
  have : 4 * ((p - 1) / 4) = p - 1 := by omega
  rw [this]
  exact ZMod.pow_card_sub_one_eq_one hx0

end OMA.P_mo_339690

open OMA.P_mo_339690

theorem OMA.solution : type_of% @OMA.S_mo_339690.main := by
  refine ⟨⟨fun G _ ψ χ h => two_lift ψ χ h, part1b, part1c, part1d⟩, part2,
    ⟨red15, by decide, by decide, red20, by norm_num, red39, ⟨6, by decide⟩, ⟨1, by decide⟩,
      red56, ⟨1, by decide⟩, by norm_num⟩,
    ⟨part4a, ⟨by decide, by decide⟩, ⟨by decide, ⟨18, by decide⟩⟩⟩⟩
