import OMAReductions.R_mo_255318_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_255318 (Word relations wordValue)

private theorem twoStrandRelations (r : ℕ) :
    relations 2 r = Set.range (fun i : Fin 1 => FreeGroup.of i ^ (2 * r)) := by
  ext x
  change (x ∈ ({w | ∃ i j : Fin 1, i.val + 1 < j.val ∧
      w = (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
    {w | ∃ i j : Fin 1, i.val + 1 = j.val ∧
      w = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}) ∪
    Set.range (fun i : Fin 1 => FreeGroup.of i ^ (2 * r))) ↔ _
  constructor
  · rintro ((⟨i, j, hij, _⟩ | ⟨i, j, hij, _⟩) | h)
    · have := j.isLt
      omega
    · have := j.isLt
      omega
    · exact h
  · exact Or.inr

private theorem foldl_signed {A M : Type*} [AddMonoid M] (f : A → M)
    (w : List A) (s : M) :
    w.foldl (fun a x => a + f x) s = s + w.foldl (fun a x => a + f x) 0 := by
  induction w generalizing s with
  | nil => simp
  | cons x w ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (s + f x), ih (f x), add_assoc]

theorem OMA.solution : OMA.R_mo_255318_R1.H1 := by
  intro r _
  let g : PresentedGroup (relations 2 r) := PresentedGroup.of (0 : Fin 1)
  let z : Multiplicative (ZMod (2 * r)) := Multiplicative.ofAdd 1
  have hg : g ^ (2 * r) = 1 := by
    have hm : (FreeGroup.of (0 : Fin 1)) ^ (2 * r) ∈ relations 2 r := by
      rw [twoStrandRelations]
      exact ⟨0, rfl⟩
    simpa only [map_pow, PresentedGroup.of, g] using PresentedGroup.one_of_mem hm
  have hz : z ^ (2 * r) = 1 := by
    change (2 * r) • (1 : ZMod (2 * r)) = 0
    rw [Nat.smul_one_eq_cast, ZMod.natCast_self]
  have hrel : ∀ x ∈ relations 2 r, FreeGroup.lift (fun _ : Fin 1 => z) x = 1 := by
    rw [twoStrandRelations]
    rintro _ ⟨i, rfl⟩
    simpa only [map_pow, FreeGroup.lift_apply_of] using hz
  let f := PresentedGroup.toGroup hrel
  have hf (i : Fin 1) : f (PresentedGroup.of i) = z := PresentedGroup.toGroup.of hrel
  let b : {h : ℤ →+ Additive (PresentedGroup (relations 2 r)) // h (2 * r : ℕ) = 0} :=
    ⟨zmultiplesHom _ (Additive.ofMul g), by
      rw [zmultiplesHom_apply]
      change g ^ ((2 * r : ℕ) : ℤ) = 1
      rw [zpow_natCast, hg]⟩
  let back : Multiplicative (ZMod (2 * r)) →* PresentedGroup (relations 2 r) :=
    (ZMod.lift (2 * r) b).toMultiplicativeLeft
  have hback : back z = g := by
    change (ZMod.lift (2 * r) b (1 : ZMod (2 * r))).toMul = g
    rw [← Int.cast_one (R := ZMod (2 * r))]
    change (ZMod.lift (2 * r) b (Int.castAddHom (ZMod (2 * r)) 1)).toMul = g
    rw [ZMod.lift_castAddHom]
    change g ^ (1 : ℤ) = g
    exact zpow_one g
  have hleft : back.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    change back (f (PresentedGroup.of i)) = PresentedGroup.of i
    have hi : (i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [hf, hback, hi]
  have hinj : Function.Injective f := by
    apply Function.LeftInverse.injective (g := back)
    intro x
    exact DFunLike.congr_fun hleft x
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    refine ⟨g ^ k, ?_⟩
    rw [map_zpow, show f g = z from hf 0]
    change k • (1 : ZMod (2 * r)) = x.toAdd
    rwa [zsmul_one]
  let e := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  have he (i : Fin 1) : e (PresentedGroup.of i) = z := hf i
  refine ⟨e, ?_⟩
  let sign (a : Fin 1 × Bool) : ZMod (2 * r) := if a.2 then 1 else -1
  change ∀ w : Word 2, (e (wordValue r w)).toAdd = w.foldl (fun a x => a + sign x) 0
  intro w
  induction w with
  | nil =>
    change (e 1).toAdd = 0
    rw [map_one]
    rfl
  | cons a w ih =>
    have hw : wordValue r (a :: w) =
        (if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹) * wordValue r w := rfl
    rw [hw, map_mul, List.foldl_cons, foldl_signed sign, zero_add, ← ih]
    have ha : (e (if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹)).toAdd =
        sign a := by
      cases h : a.2 <;> simp [h, he, sign, z]
    change _ + (e (wordValue r w)).toAdd = _
    rw [ha]
