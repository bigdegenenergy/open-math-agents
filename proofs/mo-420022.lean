import OMAStatements.S_mo_420022

open OMA.S_mo_420022

namespace OMA.P_mo_420022

theorem cohom_dim {k A B C : Type} [Field k]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : g.comp f = 0) :
    Module.finrank k (Cohom f g) + Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) = Module.finrank k B := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    have := LinearMap.congr_fun h x
    simpa using this
  have h1 := ((LinearMap.range f).comap (LinearMap.ker g).subtype).finrank_quotient_add_finrank
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  unfold Cohom
  omega

theorem rank_zero_eq {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] (f : V →ₗ[k] W)
    (h : Module.finrank k (LinearMap.range f) = 0) : f = 0 := by
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)

theorem finrank_range_zero {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] :
    Module.finrank k (LinearMap.range (0 : V →ₗ[k] W)) = 0 := by
  rw [LinearMap.range_zero]; simp

end OMA.P_mo_420022

open OMA.P_mo_420022 in
theorem OMA.solution : type_of% @OMA.S_mo_420022.main := by
  refine ⟨fun f g h => cohom_dim f g h, ?_⟩
  intro k _ E1 _ _ _ d1_00 d1_10 d1_01 d1_11 d1_02 d1_12 d2_01 d2_02 b_pos b_neg c1_sq c2
    hc1 hc2 hc3 h00 hz00 hz10 hS hz02 hz12 hr11 hr02 b0 b1 b2 b3 b4 hpl hb2 hc2' hN hSig hbp
  have e0 : b0 = Module.finrank k (LinearMap.ker d1_00) := rfl
  have e1 : b1 = Module.finrank k (Cohom d1_00 d1_10) +
      Module.finrank k (LinearMap.ker d2_01) := rfl
  have e2 : b2 = Module.finrank k ((E1 2 0 ⧸ LinearMap.range d1_10) ⧸ LinearMap.range d2_01) +
      Module.finrank k (Cohom d1_01 d1_11) + Module.finrank k (LinearMap.ker d2_02) := rfl
  have e3 : b3 = Module.finrank k ((E1 2 1 ⧸ LinearMap.range d1_11) ⧸ LinearMap.range d2_02) +
      Module.finrank k (Cohom d1_02 d1_12) := rfl
  have e4 : b4 = Module.finrank k (E1 2 2 ⧸ LinearMap.range d1_12) := rfl
  have s10 : Module.finrank k (E1 1 0) = Module.finrank k (E1 1 2) := hS 1 0
  have s01 : Module.finrank k (E1 0 1) = Module.finrank k (E1 2 1) := hS 0 1
  have s02 : Module.finrank k (E1 0 2) = Module.finrank k (E1 2 0) := hS 0 2
  have s00 : Module.finrank k (E1 0 0) = Module.finrank k (E1 2 2) := hS 0 0
  have z00 : Module.finrank k (LinearMap.range d1_00) = 0 := by rw [hz00]; exact finrank_range_zero
  have z10 : Module.finrank k (LinearMap.range d1_10) = 0 := by rw [hz10]; exact finrank_range_zero
  have z02 : Module.finrank k (LinearMap.range d1_02) = 0 := by rw [hz02]; exact finrank_range_zero
  have z12 : Module.finrank k (LinearMap.range d1_12) = 0 := by rw [hz12]; exact finrank_range_zero
  have k00 := LinearMap.finrank_range_add_finrank_ker d1_00
  have k01 := LinearMap.finrank_range_add_finrank_ker d1_01
  have k02 := LinearMap.finrank_range_add_finrank_ker d1_02
  have k21 := LinearMap.finrank_range_add_finrank_ker d2_01
  have k22 := LinearMap.finrank_range_add_finrank_ker d2_02
  have c0 := cohom_dim d1_00 d1_10 hc1
  have c1 := cohom_dim d1_01 d1_11 hc2
  have c2' := cohom_dim d1_02 d1_12 hc3
  have q1 := (LinearMap.range d1_10).finrank_quotient_add_finrank
  have q2 := (LinearMap.range d2_01).finrank_quotient_add_finrank
  have q3 := (LinearMap.range d1_11).finrank_quotient_add_finrank
  have q4 := (LinearMap.range d2_02).finrank_quotient_add_finrank
  have q5 := (LinearMap.range d1_12).finrank_quotient_add_finrank
  clear_value b0 b1 b2 b3 b4
  clear hS
  have r1 : Module.finrank k (LinearMap.range d1_01) = 0 := by omega
  have r2 : Module.finrank k (LinearMap.range d2_01) = 0 := by omega
  have r3 : Module.finrank k (LinearMap.range d1_11) = 0 := by omega
  have r4 : Module.finrank k (LinearMap.range d2_02) = 0 := by omega
  refine ⟨rank_zero_eq d1_01 r1, rank_zero_eq d1_11 r3, rank_zero_eq d2_01 r2,
    rank_zero_eq d2_02 r4, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rcases Nat.lt_or_ge (Module.finrank k (E1 1 0)) (Module.finrank k (E1 0 1)) with hlt | hge
  · right; refine ⟨by omega, by omega, by omega⟩
  · left; refine ⟨by omega, by omega, by omega⟩
