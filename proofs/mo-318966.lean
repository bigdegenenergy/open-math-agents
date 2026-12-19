import OMAStatements.S_mo_318966

open OMA.S_mo_318966
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_318966.main := by
  constructor
  · intro R _ I hcomplete f hf
    let d : R → R := fun a => f a - a
    have dsub (a b : R) : d (a - b) = d a - d b := by
      dsimp [d]
      rw [map_sub]
      ring
    have dadd (a b : R) : d (a + b) = d a + d b := by
      dsimp [d]
      rw [map_add]
      ring
    have htop (a : R) : a ∈ I ^ (0 : ℕ) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have liftPower (n : ℕ) (a : R) (ha : a ∈ I ^ n) : d a ∈ I ^ (n + 1) := by
      induction n generalizing a with
      | zero =>
        exact Ideal.pow_le_pow_right (by decide : 0 + 1 ≤ 2) (hf a)
      | succ n ih =>
        rw [Submodule.pow_succ] at ha
        refine Submodule.mul_induction_on (C := fun z => d z ∈ I ^ (n + 1 + 1)) ha ?_ ?_
        · intro x hx y hy
          have hfy : f y ∈ I := by
            have hm := I.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) (hf y)) hy
            rwa [sub_add_cancel] at hm
          have h₁ : d x * f y ∈ I ^ (n + 1 + 1) := by
            rw [Submodule.pow_succ]
            exact Ideal.mul_mem_mul (ih x hx) hfy
          have h₂ : x * d y ∈ I ^ (n + 1 + 1) := by
            rw [show n + 1 + 1 = n + 2 by omega, Ideal.IsTwoSided.pow_add]
            exact Ideal.mul_mem_mul hx (hf y)
          have heq : d (x * y) = d x * f y + x * d y := by
            dsimp [d]
            rw [map_mul]
            ring
          rw [heq]
          exact (I ^ (n + 1 + 1)).add_mem h₁ h₂
        · intro x y hx hy
          rw [dadd]
          exact (I ^ (n + 1 + 1)).add_mem hx hy
    refine ⟨?_, ?_⟩
    · intro a b hab
      apply sub_eq_zero.mp
      apply hcomplete.1
      intro n
      induction n with
      | zero => exact htop _
      | succ n ih =>
        have h := (I ^ (n + 1)).neg_mem (liftPower n (a - b) ih)
        simpa [d, map_sub, hab] using h
    · intro y
      let u : ℕ → R := Nat.rec 0 (fun _ z => y - d z)
      have step (n : ℕ) : u (n + 1) = y - d (u n) := rfl
      have hstep (n : ℕ) : u (n + 1) - u n ∈ I ^ n := by
        induction n with
        | zero => exact htop _
        | succ n ih =>
          have h := (I ^ (n + 1)).neg_mem (liftPower n _ ih)
          rw [dsub] at h
          rw [step (n + 1), step n]
          convert h using 1 <;> ring
      have hcauchy (m n : ℕ) (hmn : m ≤ n) : u n - u m ∈ I ^ m := by
        induction hmn with
        | refl => simpa using (I ^ m).zero_mem
        | @step n hmn ih =>
          have h := (I ^ m).add_mem (Ideal.pow_le_pow_right hmn (hstep n)) ih
          simpa only [sub_add_sub_cancel] using h
      obtain ⟨x, hx⟩ := hcomplete.2 u hcauchy
      refine ⟨x, sub_eq_zero.mp (hcomplete.1 (f x - y) ?_)⟩
      intro n
      have h := (I ^ n).add_mem
        (Ideal.pow_le_pow_right (Nat.le_succ n) (hx (n + 1)))
        (Ideal.pow_le_pow_right (Nat.le_succ n) (liftPower n _ (hx n)))
      rw [dsub, step n] at h
      convert h using 1 <;> dsimp [d] <;> ring
  · intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M h
    let s : Arrow.mk (F.map a) ≅ Arrow.mk (G.map b) := Arrow.isoMk L M h
    let i : image (F.map a) ≅ image (G.map b) := (Limits.im (C := E)).mapIso s
    let e := (PreservesImage.iso F a).symm ≪≫ i ≪≫ PreservesImage.iso G b
    refine ⟨e, ?_⟩
    intro W _ stalk φ
    exact (φ.naturality e.hom).symm
