import OMAStatements.S_mo_261940

open OMA.S_mo_261940

namespace OMA.P_mo_261940

abbrev V (m : ℕ) := Fin m → ZMod 3
abbrev L (m : ℕ) := V m ≃ₗ[ZMod 3] V m
abbrev G (m : ℕ) := V m ≃ᵃ[ZMod 3] V m
abbrev negL (m : ℕ) : L m := LinearEquiv.neg (ZMod 3)

def K (m : ℕ) : Subgroup (L m) where
  carrier := {a | a = 1 ∨ a = negL m}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · left
      apply LinearEquiv.ext
      intro x
      simp [negL, LinearEquiv.neg_apply]
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr rfl

lemma knormal (m : ℕ) : (K m).Normal := by
  constructor
  intro a ha b
  rcases ha with rfl | rfl
  · exact Or.inl (by simp)
  · right
    apply LinearEquiv.ext
    intro x
    simp [negL, LinearEquiv.neg_apply]

def H (m : ℕ) : Subgroup (G m) := (K m).comap AffineEquiv.linearHom

lemma form (m : ℕ) (a : G m) (x : V m) : a x = a.linear x + a 0 := by
  simpa using a.map_vadd (0 : V m) x

def equivG (m : ℕ) : G m ≃ L m × V m where
  toFun a := (a.linear, a 0)
  invFun p := AffineEquiv.ofLinearEquiv p.1 0 p.2
  left_inv a := by
    apply AffineEquiv.ext
    intro x
    simpa using (form m a x).symm
  right_inv p := by simp

lemma neg_ne (m : ℕ) (hm : 2 ≤ m) : negL m ≠ 1 := by
  intro h
  have hh := congrArg (fun a : L m => a (fun _ => 1) ⟨0, by omega⟩) h
  have hc : (-1 : ZMod 3) ≠ 1 := by decide
  exact hc (by simpa [negL, LinearEquiv.neg_apply] using hh)

noncomputable def equivK (m : ℕ) (hm : 2 ≤ m) : Bool ≃ K m := by
  classical
  refine Equiv.ofBijective (fun b => if b then ⟨negL m, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩) ?_
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [Subtype.ext_iff, neg_ne m hm, Ne.symm (neg_ne m hm)]
  · rintro ⟨a, ha⟩
    rcases ha with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

def equivH (m : ℕ) : H m ≃ K m × V m where
  toFun a := (⟨a.1.linear, a.2⟩, a.1 0)
  invFun p := ⟨AffineEquiv.ofLinearEquiv p.1.1 0 p.2, by
    change (AffineEquiv.ofLinearEquiv p.1.1 (0 : V m) p.2).linear ∈ K m
    simpa using p.1.2⟩
  left_inv a := by
    apply Subtype.ext
    apply (equivG m).left_inv a.1
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · simp

lemma central (m : ℕ) : Subgroup.centralizer (H m : Set (G m)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  have hc := Subgroup.mem_centralizer_iff.mp ha
  have ht (x : V m) : AffineEquiv.constVAdd (ZMod 3) (V m) x ∈ H m := Or.inl rfl
  have hs : (negL m).toAffineEquiv ∈ H m := Or.inr rfl
  have hx (x : V m) : a x = x + a 0 := by
    have e := congrArg (fun b : G m => b 0) (hc _ (ht x))
    simpa using e.symm
  have e := congrArg (fun b : G m => b 0) (hc _ hs)
  have e0 : a 0 = -a 0 := by
    simpa [negL, LinearEquiv.neg_apply] using e.symm
  have hz : a 0 = 0 := by
    funext i
    have h := congrFun e0 i
    exact (show ∀ t : ZMod 3, t = -t → t = 0 by decide) _ h
  rw [Subgroup.mem_bot]
  apply AffineEquiv.ext
  intro x
  change a x = x
  rw [hx x, hz, add_zero]

end OMA.P_mo_261940

open OMA.P_mo_261940

theorem OMA.solution : type_of% @OMA.S_mo_261940.main := by
  intro m hm
  classical
  letI : Finite (G m) := Finite.of_injective (fun a : G m => a.toEquiv) AffineEquiv.toEquiv_injective
  have hv : Nat.card (V m) = 3 ^ m := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  have hh : Nat.card (H m) = 2 * 3 ^ m := by
    rw [Nat.card_congr (equivH m), Nat.card_prod, ← Nat.card_congr (equivK m hm), hv]
    simp [Nat.card_eq_fintype_card]
  have hl : Nat.card (L m) = ∏ i : Fin m, (3 ^ m - 3 ^ (i : ℕ)) := by
    rw [← (Nat.card_congr ((Matrix.GeneralLinearGroup.toLin (n := Fin m) (R := ZMod 3)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) (V m))).toEquiv), Matrix.card_GL_field]
    simp [ZMod.card]
  have hb : 3 ^ ((m - 1) * m) ≤ Nat.card (L m) := by
    rw [hl, pow_mul]
    have heq : (3 ^ (m - 1)) ^ m = ∏ _ : Fin m, (3 : ℕ) ^ (m - 1) := by
      simp
    rw [heq]
    apply Finset.prod_le_prod'
    intro i hi
    have hi' : (i : ℕ) ≤ m - 1 := by omega
    have hp : 3 ^ (i : ℕ) ≤ 3 ^ (m - 1) := pow_le_pow_right' (by decide) hi'
    have he : 3 ^ m = 3 ^ (m - 1) * 3 := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
    omega
  have hg : 3 ^ (m * m) ≤ Nat.card (G m) := by
    rw [Nat.card_congr (equivG m), Nat.card_prod, hv,
      show m * m = (m - 1) * m + m by
        calc
          m * m = (m - 1 + 1) * m := by congr 1; omega
          _ = (m - 1) * m + m := by rw [Nat.add_mul, one_mul], pow_add]
    exact Nat.mul_le_mul_right _ hb
  refine ⟨G m, inferInstance, inferInstance, H m, (knormal m).comap _ |>.isSubnormal, ?_, central m, hh, hg⟩
  intro ht
  have hlt : 2 * 3 ^ m < 3 ^ (m * m) := by
    have hm' : m + 1 ≤ m * m := by nlinarith
    have hp : 0 < 3 ^ m := by positivity
    calc
      2 * 3 ^ m < 3 ^ (m + 1) := by rw [pow_succ]; omega
      _ ≤ 3 ^ (m * m) := pow_le_pow_right' (by decide) hm'
  rw [ht, Subgroup.card_top] at hh
  omega
