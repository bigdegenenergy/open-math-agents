import OMAStatements.S_mo_373181

open OMA.S_mo_373181

namespace OMA.P_mo_373181

theorem red_prim {R S : Type*} [CommRing R] [IsDomain R] [Field S] (n : ℕ) [NeZero n]
    (f : R →+* S) (ζ : R) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : S)) :
    IsPrimitiveRoot (f ζ) n := by
  haveI : NeZero (n : S) := ⟨hn.ne_zero⟩
  have h1 : (Polynomial.cyclotomic n R).IsRoot ζ := hζ.isRoot_cyclotomic (NeZero.pos n)
  rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic n f]
  exact h1.map

theorem pow_mod_n {M : Type*} [Monoid M] (n : ℕ) (z : M) (hz : z ^ n = 1) (m : ℕ) :
    z ^ (m % n) = z ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hz, one_pow, mul_one]

theorem exp_mod {S : Type*} [Field S] (n a p : ℕ) [NeZero n] (z : S)
    (hz : IsPrimitiveRoot z n) (h : z ^ a = z ^ p) : a % n = p % n :=
  hz.pow_inj (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n))
    (by rw [pow_mod_n n z hz.pow_eq_one, pow_mod_n n z hz.pow_eq_one, h])

end OMA.P_mo_373181

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ hζ hιζ hS hU hσ hτ hinj hP hQ hpq
  obtain ⟨a, -, ha⟩ := hιζ.eq_pow_of_pow_eq_one (ξ := σ (ι ζ))
    (by rw [← map_pow, hιζ.pow_eq_one, map_one])
  obtain ⟨b, -, hb⟩ := hιζ.eq_pow_of_pow_eq_one (ξ := τ (ι ζ))
    (by rw [← map_pow, hιζ.pow_eq_one, map_one])
  have hzp : zp = ζ ^ a := hinj (by rw [hσ, map_pow, ha])
  have hzq : zq = ζ ^ b := hinj (by rw [hτ, map_pow, hb])
  have h1 : a % n = p % n :=
    OMA.P_mo_373181.exp_mod n a p (redP ζ) (OMA.P_mo_373181.red_prim n redP ζ hζ hS)
      (by rw [← hP, hzp, map_pow])
  have h2 : b % n = q % n :=
    OMA.P_mo_373181.exp_mod n b q (redQ ζ) (OMA.P_mo_373181.red_prim n redQ ζ hζ hU)
      (by rw [← hQ, hzq, map_pow])
  have hpq' : p % n = q % n := hpq
  have hab : a % n = b % n := by rw [h1, h2, hpq']
  have hpow : (ι ζ) ^ a = (ι ζ) ^ b := by
    rw [← OMA.P_mo_373181.pow_mod_n n (ι ζ) hιζ.pow_eq_one a,
      ← OMA.P_mo_373181.pow_mod_n n (ι ζ) hιζ.pow_eq_one b, hab]
  have hgen : σ (ι ζ) = τ (ι ζ) := by rw [← ha, ← hb, hpow]
  have key : (σ : L →ₐ[ℚ] L) = (τ : L →ₐ[ℚ] L) :=
    (hιζ.powerBasis ℚ).algHom_ext (by rw [IsPrimitiveRoot.powerBasis_gen]; exact hgen)
  exact AlgEquiv.coe_algHom_injective key
