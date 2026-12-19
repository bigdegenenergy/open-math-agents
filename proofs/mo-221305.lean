import OMAStatements.S_mo_221305

namespace OMA.P_mo_221305

open OMA.S_mo_221305
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev P := PadicInt 2
private abbrev G₂ := Multiplicative P

local instance : DistribMulAction G₂ ℤ where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

local instance : ContinuousSMul G₂ ℤ := ⟨continuous_snd⟩

private def intPoint (H : Subgroup G₂) (z : ℤ) : fixed (A := ℤ) H :=
  ⟨z, fun _ _ => rfl⟩

private theorem trivial_norm (K H : Subgroup G₂) (hi : H.relIndex K ≠ 0)
    (a : fixed (A := ℤ) H) :
    norm K H a = H.relIndex K • (a : ℤ) := by
  classical
  have hf : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero hi
  unfold OMA.S_mo_221305.norm
  rw [dif_pos hf]
  let _ := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  change (∑ _ : K ⧸ H.subgroupOf K, (a : ℤ)) = H.relIndex K • (a : ℤ)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

private theorem proTwo : IsProP (G := G₂) 2 := by
  intro H hH _
  have hball := Metric.isOpen_iff.mp hH (1 : G₂) H.one_mem
  obtain ⟨ε, hε, hsub⟩ := hball
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  let f := (PadicInt.toZModPow (p := 2) n).toAddMonoidHom.toMultiplicative
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    refine ⟨Multiplicative.ofAdd (z : P), Multiplicative.toAdd.injective ?_⟩
    change PadicInt.toZModPow n (z : P) = _
    simpa only [map_intCast] using hz
  have hle : f.ker ≤ H := by
    intro x hx
    apply hsub
    change dist x.toAdd (0 : P) < ε
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ hn
    apply (PadicInt.norm_le_pow_iff_mem_span_pow x.toAdd n).mpr
    rw [← PadicInt.ker_toZModPow]
    exact hx
  have hindex : f.ker.index = 2 ^ n := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]
    exact Nat.card_zmod (2 ^ n)
  apply IsPGroup.of_card_dvd_pow (n := n)
  rw [← H.index_eq_card, ← hindex]
  exact Subgroup.index_dvd_of_le hle

private theorem classField : ClassFieldAxiom (G := G₂) (A := ℤ) := by
  intro K H _ _ _ hi _ _
  have hnorms : norms (A := ℤ) K H =
      (AddSubgroup.zmultiples (H.relIndex K : ℤ)).comap (fixed K).subtype := by
    ext b
    change (∃ a : fixed (A := ℤ) H, norm K H a = (b : ℤ)) ↔
      (b : ℤ) ∈ AddSubgroup.zmultiples (H.relIndex K : ℤ)
    rw [Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨(a : ℤ), by simpa only [trivial_norm K H hi, nsmul_eq_mul] using ha.symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨intPoint H z, (trivial_norm K H hi _).trans ?_⟩
      change H.relIndex K • z = (b : ℤ)
      simpa only [nsmul_eq_mul] using hz.symm
  constructor
  · have hs : Function.Surjective ((fixed (A := ℤ) K).subtype) :=
      fun z => ⟨intPoint K z, rfl⟩
    rw [hnorms, AddSubgroup.index_comap_of_surjective _ hs, Int.index_zmultiples]
    simp
  · have hker : (norm (A := ℤ) K H).ker = ⊥ := by
      have hn : (H.relIndex K : ℤ) ≠ 0 := by exact_mod_cast hi
      ext a
      simp only [AddMonoidHom.mem_ker, trivial_norm K H hi, nsmul_eq_mul,
        mul_eq_zero, hn, false_or, AddSubgroup.mem_bot]
      exact ⟨fun e => Subtype.ext e,
        fun e => congrArg (fun b : fixed (A := ℤ) H => (b : ℤ)) e⟩
    rw [hker, AddSubgroup.map_bot]
    apply le_antisymm bot_le
    apply (AddSubgroup.closure_le _).mpr
    rintro b ⟨g, _, a, rfl⟩
    change (a : ℤ) - (a : ℤ) ∈ (⊥ : AddSubgroup ℤ)
    simp

private noncomputable def triple : P →+ P where
  toFun x := 3 * x
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private theorem triple_surjective : Function.Surjective triple := by
  have hunit : IsUnit (3 : P) := by
    by_contra hu
    have h := (PadicInt.not_isUnit_iff.mp hu)
    have hd : (2 : ℤ) ∣ 3 := (PadicInt.norm_int_lt_one_iff_dvd (p := 2) 3).mp h
    norm_num at hd
  obtain ⟨u, hu⟩ := hunit
  intro x
  refine ⟨↑(u⁻¹) * x, ?_⟩
  change 3 * (↑(u⁻¹) * x) = x
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

private noncomputable def val : fixed (A := ℤ) (⊤ : Subgroup G₂) →+ P :=
  (Int.castAddHom P).comp (fixed ⊤).subtype

private theorem val_intPoint (z : ℤ) : val (intPoint ⊤ z) = (z : P) := rfl

private theorem value_quotient (n : ℕ) :
    ∃ e : (val.range ⧸ (multiple (2 ^ n) : val.range →+ val.range).range) ≃+ ZMod (2 ^ n),
      ∀ (z : ℤ) (hz : (z : P) ∈ val.range),
        e (QuotientAddGroup.mk (⟨(z : P), hz⟩ : val.range)) = (z : ZMod (2 ^ n)) := by
  let red : val.range →+ ZMod (2 ^ n) :=
    (PadicInt.toZModPow n).toAddMonoidHom.comp val.range.subtype
  have hred (z : ℤ) (hz : (z : P) ∈ val.range) :
      red ⟨(z : P), hz⟩ = (z : ZMod (2 ^ n)) := by
    change PadicInt.toZModPow n (z : P) = _
    exact map_intCast _ _
  have hs : Function.Surjective red := by
    intro y
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨⟨(z : P), ⟨intPoint ⊤ z, rfl⟩⟩, hred z _⟩
  have hk : (multiple (2 ^ n) : val.range →+ val.range).range = red.ker := by
    ext x
    have hmul (a : val.range) :
        ((multiple (2 ^ n) a : val.range) : P) = (2 ^ n : ℕ) • (a : P) := rfl
    obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp x.property
    have hx : (↑(b : ℤ) : P) = (x : P) := hb
    have hredx : red x = (↑(b : ℤ) : ZMod (2 ^ n)) := by
      change PadicInt.toZModPow n (x : P) = _
      rw [← hx, map_intCast]
    rw [AddMonoidHom.mem_ker, hredx, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp y.property
      have hya : (↑(a : ℤ) : P) = (y : P) := ha
      have heq := congrArg (fun z : val.range => (z : P)) hy
      rw [hmul, ← hya, ← hx, nsmul_eq_mul] at heq
      exact ⟨(a : ℤ), by exact_mod_cast heq.symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨⟨(z : P), ⟨intPoint ⊤ z, rfl⟩⟩, Subtype.ext ?_⟩
      rw [hmul, ← hx, nsmul_eq_mul]
      change (↑(2 ^ n : ℕ) : P) * (z : P) = (↑(b : ℤ) : P)
      exact_mod_cast hz.symm
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective red hs), ?_⟩
  intro z hz
  exact hred z hz

private theorem henselian : Henselian (MonoidHom.id G₂) val := by
  refine ⟨fun z => ⟨intPoint ⊤ z, rfl⟩, value_quotient, ?_⟩
  intro H _ hH
  have hrel : H.relIndex ⊤ ≠ 0 := by rwa [Subgroup.relIndex_top_right]
  have hnorm (a : fixed (A := ℤ) H) :
      norm (⊤ : Subgroup G₂) H a = H.index • (a : ℤ) := by
    rw [trivial_norm _ _ hrel, Subgroup.relIndex_top_right]
  have hdegree : degree (MonoidHom.id G₂) H = H.index := by
    simp [degree]
  rw [hdegree]
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp hb
    refine ⟨(↑(a : ℤ) : P), ⟨intPoint ⊤ (a : ℤ), rfl⟩, ?_⟩
    rw [hnorm] at ha
    change H.index • (↑(a : ℤ) : P) = (↑(b : ℤ) : P)
    exact (map_nsmul (Int.castAddHom P) H.index (a : ℤ)).symm.trans
      (congrArg (Int.castAddHom P) ha)
  · rintro ⟨y, ⟨b, rfl⟩, rfl⟩
    refine ⟨intPoint ⊤ (H.index • (b : ℤ)), ⟨intPoint H (b : ℤ), ?_⟩, ?_⟩
    · exact hnorm _
    · exact map_nsmul (Int.castAddHom P) H.index (b : ℤ)

private theorem residue :
    IsNormResidue (MonoidHom.id G₂) triple.toMultiplicative val (triple.comp val) := by
  intro n H _ _ _ g _ hg a b _ hb
  change PadicInt.toZModPow n (triple (val b)) = PadicInt.toZModPow n (triple g.toAdd)
  rw [hb, ← hg]
  rfl

private theorem residue_at_one
    (r : fixed (A := ℤ) (⊤ : Subgroup G₂) →+ P)
    (hr : IsNormResidue (MonoidHom.id G₂) triple.toMultiplicative val r) :
    r (intPoint ⊤ 1) = (3 : P) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hd : degree (MonoidHom.id G₂) ⊤ = 1 := by simp [degree]
  have hn : norm (⊤ : Subgroup G₂) ⊤ (intPoint ⊤ 1) = (1 : ℤ) := by
    rw [trivial_norm _ _ (by simp), Subgroup.relIndex_self, one_nsmul]
    rfl
  have hu (g : G₂) (_ : g ∈ (⊤ : Subgroup G₂)) (hg : MonoidHom.id G₂ g = 1) :
      PadicInt.toZModPow n (triple.toMultiplicative g).toAdd = 0 := by
    change g = 1 at hg
    subst g
    change PadicInt.toZModPow n (triple 0) = 0
    rw [map_zero, map_zero]
  calc
    _ = PadicInt.toZModPow n (triple.toMultiplicative (Multiplicative.ofAdd (1 : P))).toAdd :=
      hr n ⊤ isClosed_univ (by simp) hu (Multiplicative.ofAdd (1 : P)) (by simp)
        (by simp [hd]) (intPoint ⊤ 1) (intPoint ⊤ 1) hn (by simp [val_intPoint, hd])
    _ = PadicInt.toZModPow n (3 : P) := by
      change PadicInt.toZModPow n ((3 : P) * 1) = PadicInt.toZModPow n (3 : P)
      rw [mul_one]

/- The same integral normalization fails for the profinite completion of ℤ.
Use the completion as G with the trivial module ℤ, and change coordinates by
the unit with 2-adic component 3 and all other components 1. If an ordinary
integer times this unit were 1, the 3-adic component would force the integer
to equal 1, and then the 2-adic component would contradict the equality. -/
private theorem failure
    (r : fixed (A := ℤ) (⊤ : Subgroup G₂) →+ P)
    (hr : IsNormResidue (MonoidHom.id G₂) triple.toMultiplicative val r) :
    ¬ Henselian triple.toMultiplicative r := by
  intro h
  obtain ⟨b, hb⟩ := h.1 1
  have he : b = (b : ℤ) • intPoint ⊤ 1 := by
    apply Subtype.ext
    change (b : ℤ) = (b : ℤ) • (1 : ℤ)
    simp
  have hrb : r b = (3 : P) * (↑(b : ℤ) : P) := calc
    r b = r ((b : ℤ) • intPoint ⊤ 1) := congrArg r he
    _ = (b : ℤ) • (3 : P) := by rw [map_zsmul, residue_at_one r hr]
    _ = _ := by rw [zsmul_eq_mul, mul_comm]
  change r b = (1 : P) at hb
  rw [hrb] at hb
  have heq : (3 : ℤ) * (b : ℤ) = 1 := by exact_mod_cast hb
  omega

theorem counterexample : ¬ (type_of% @OMA.S_mo_221305.main) := by
  intro h
  have ht : Continuous triple.toMultiplicative := by
    change Continuous (fun x : P => (3 : P) * x)
    exact continuous_const.mul continuous_id
  have hs : Function.Surjective triple.toMultiplicative := triple_surjective
  exact failure (triple.comp val) residue (h 2 G₂ ℤ proTwo classField (MonoidHom.id G₂) triple.toMultiplicative
    continuous_id ht Function.surjective_id hs val (triple.comp val) henselian residue)

end OMA.P_mo_221305

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221305.main) :=
  OMA.P_mo_221305.counterexample
