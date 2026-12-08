import OMAStatements.S_mo_155179

open OMA.S_mo_155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ x hx
  constructor
  · rintro ⟨m, ha, hb, hc, hl, hr⟩
    apply Nat.dvd_antisymm (AddMonoid.addOrder_dvd_exponent x)
    apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
    intro a
    let f : A →+ A := AddMonoidHom.mk' (fun b => m b a) (fun b c => hc b c a)
    have h := f.map_nsmul (addOrderOf x) x
    rw [addOrderOf_nsmul_eq_zero, map_zero] at h
    change 0 = addOrderOf x • m x a at h
    rw [hl] at h
    exact h.symm
  · intro he
    classical
    let n := addOrderOf x
    have hn : 0 < n := hx
    letI : NeZero n := ⟨hn.ne'⟩
    have hz (a : A) : n • a = 0 := by
      change addOrderOf x • a = 0
      rw [he]
      exact AddMonoid.exponent_nsmul_eq_zero a
    letI : Module (ZMod n) A := AddCommGroup.zmodModule hz
    let j : ℤ →+ A := AddMonoidHom.mk' (fun k => k • x) (fun a b => add_zsmul x a b)
    let j' : {f : ℤ →+ A // f n = 0} := ⟨j, by change (n : ℤ) • x = 0; simpa using hz x⟩
    let i : ZMod n →+ A := ZMod.lift n j'
    have hi : Function.Injective i := by
      apply (ZMod.lift_injective n).mpr
      intro k hk
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mpr
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
    obtain ⟨g, hg⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
      i hi (ZMod.toAddCircle : ZMod n →+ UnitAddCircle)
    have hgr (a : A) : ∃ v : ZMod n, ZMod.toAddCircle v = g a := by
      have h : n • g a = 0 := by rw [← map_nsmul, hz, map_zero]
      obtain ⟨k, hk, hk'⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp h
      exact ⟨(k : ZMod n), by simpa [ZMod.toAddCircle_natCast] using hk'⟩
    let r : A →+ ZMod n :=
      { toFun := fun a => (hgr a).choose
        map_zero' := ZMod.toAddCircle_injective n (by rw [(hgr 0).choose_spec, map_zero, map_zero])
        map_add' := fun a b => ZMod.toAddCircle_injective n (by
          rw [(hgr (a+b)).choose_spec, map_add, map_add, (hgr a).choose_spec, (hgr b).choose_spec]) }
    let f := r
    have hf : f x = 1 := by
      apply ZMod.toAddCircle_injective n
      change ZMod.toAddCircle (hgr x).choose = _
      rw [(hgr x).choose_spec]
      have hh := DFunLike.congr_fun hg (1 : ZMod n)
      change g (i (1 : ZMod n)) = _ at hh
      have hi1 : i (1 : ZMod n) = x := by
        change ZMod.lift n j' (1 : ZMod n) = x
        rw [← Int.cast_one (R := ZMod n)]
        rw [ZMod.lift_coe]
        change (1 : ℤ) • x = x
        simp
      rwa [hi1] at hh
    let m (a b : A) := f a • b + f b • a - (f a * f b) • x
    have hm (a b : A) : f (m a b) = f a * f b := by
      simp [m, map_sub, map_add, ZMod.map_smul, hf, smul_eq_mul] <;> ring
    refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      change f (m a b) • c + f c • m a b - (f (m a b) * f c) • x =
        f a • m b c + f (m b c) • a - (f a * f (m b c)) • x
      rw [hm, hm]
      simp only [m]
      module
    · intro a b c
      simp only [m, map_add, smul_add, add_smul, mul_add]
      module
    · intro a b c
      simp only [m, map_add, smul_add, add_smul, add_mul]
      module
    · intro a
      simp [m, hf]
    · intro a
      simp [m, hf]
