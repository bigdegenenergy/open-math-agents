import OMAReductions.R_mo_243973_R1
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.FieldDivision

-- Credit: @bigdegenenergy
open OMA.S_mo_243973

section

private theorem unit_subring_iff {K : Type*} [Field K] (S : Subring K) (x : S)
    (hx : (x : K) ≠ 0) : IsUnit x ↔ (x : K)⁻¹ ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have e : (x : K) * (y : K) = 1 := congrArg (fun z : S => (z : K)) hy
    rw [inv_eq_of_mul_eq_one_right e]
    exact y.property
  · intro h
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, h⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

private theorem const_mem {F : Type*} [Field F] (c : F) :
    algebraMap F (RatFunc F) c ∈ valSubringAtZero F := by
  refine ⟨Polynomial.C c, 1, by simp, ?_⟩
  simpa only [Polynomial.C_eq_algebraMap, map_one, div_one] using
    (RatFunc.algebraMap_apply (K := F) c)

-- Localize the polynomial constant-coefficient map at the denominators
-- with nonzero constant coefficient.
private theorem coordinate_place (F : Type*) [Field F] :
    IsValSubring (valSubringAtZero F) ∧ HasDim1 (valSubringAtZero F) ∧
    ∃ e : valSubringAtZero F →+* F, IsResidueMap (valSubringAtZero F) e ∧
      ∀ (c : F) (hc : algebraMap F (RatFunc F) c ∈ valSubringAtZero F),
        e ⟨algebraMap F (RatFunc F) c, hc⟩ = c := by
  classical
  let S := valSubringAtZero F
  let A := algebraMap (Polynomial F) (RatFunc F)
  let C : Polynomial F →+* F := Polynomial.constantCoeff
  have hA := IsFractionRing.injective (Polynomial F) (RatFunc F)
  let g := A.codRestrict S (fun p => ⟨p, 1, by simp, by simp [A]⟩)
  let M : Submonoid (Polynomial F) := (nonZeroDivisors F).comap C.toMonoidHom
  have hM (q : Polynomial F) : q ∈ M ↔ q.coeff 0 ≠ 0 := by
    change C q ∈ nonZeroDivisors F ↔ _
    exact mem_nonZeroDivisors_iff_ne_zero
  have nz (q : Polynomial F) (hq : q.coeff 0 ≠ 0) : A q ≠ 0 := by
    intro h
    exact hq (by rw [hA (h.trans (map_zero A).symm)]; simp)
  have gu (q : Polynomial F) (hq : q.coeff 0 ≠ 0) : IsUnit (g q) := by
    apply (unit_subring_iff S (g q) (nz q hq)).2
    refine ⟨1, q, hq, ?_⟩
    change (A q)⁻¹ = A 1 / A q
    rw [map_one, one_div]
  have rep (x : S) : ∃ p q : Polynomial F, q.coeff 0 ≠ 0 ∧ x * g q = g p := by
    obtain ⟨p, q, hq, he⟩ := x.property
    exact ⟨p, q, hq, Subtype.ext ((eq_div_iff (nz q hq)).mp he)⟩
  let : Algebra (Polynomial F) S := g.toAlgebra
  let : IsLocalization M S := {
    map_units := fun q => gu q ((hM q).1 q.property)
    surj := fun x => by
      obtain ⟨p, q, hq, he⟩ := rep x
      exact ⟨(p, ⟨q, (hM q).2 hq⟩), he⟩
    exists_of_eq := fun h => by
      have eq := hA (congrArg (fun z : S => (z : RatFunc F)) h)
      exact ⟨1, by rw [eq]⟩ }
  have hC (q : M) : IsUnit (C q) := isUnit_iff_ne_zero.mpr ((hM q).1 q.property)
  let e : S →+* F := IsLocalization.lift hC
  have eg (q : Polynomial F) : e (g q) = C q := IsLocalization.lift_eq hC q
  have ec (c : F) (hc : algebraMap F (RatFunc F) c ∈ S) :
      e ⟨algebraMap F (RatFunc F) c, hc⟩ = c := by
    have eq : (⟨algebraMap F (RatFunc F) c, hc⟩ : S) = g (Polynomial.C c) := by
      apply Subtype.ext
      change algebraMap F (RatFunc F) c = A (Polynomial.C c)
      simpa only [Polynomial.C_eq_algebraMap, map_one, div_one, A] using
        (RatFunc.algebraMap_apply (K := F) c)
    rw [eq, eg]
    exact Polynomial.coeff_C_zero
  have zero_test (x : S) (p q : Polynomial F) (hq : q.coeff 0 ≠ 0)
      (he : x * g q = g p) : e x = 0 ↔ C p = 0 := by
    have eq := congrArg e he
    rw [map_mul, eg, eg] at eq
    rw [← eq, mul_eq_zero]
    exact ⟨Or.inl, fun h => h.resolve_right hq⟩
  refine ⟨?_, ?_, e, ⟨fun c => ⟨⟨_, const_mem c⟩, ec c _⟩, ?_⟩, ec⟩
  · intro x
    by_cases hd : x.denom.coeff 0 = 0
    · have hn : x.num.coeff 0 ≠ 0 := by
        intro hn0
        obtain ⟨a, b, h⟩ := (RatFunc.isCoprime_num_denom x).map C
        rw [show C x.num = 0 from hn0, show C x.denom = 0 from hd,
          mul_zero, mul_zero, add_zero] at h
        exact zero_ne_one h
      exact Or.inr ⟨x.denom, x.num, hn, by
        simpa only [inv_div] using congrArg Inv.inv (RatFunc.num_div_denom x).symm⟩
    · exact Or.inl ⟨x.num, x.denom, hd, (RatFunc.num_div_denom x).symm⟩
  · refine ⟨RingHom.ker e, RingHom.ker_isPrime e, ?_, ?_⟩
    · apply bot_lt_iff_ne_bot.mpr
      intro h
      have hx : g Polynomial.X ∈ RingHom.ker e := by
        rw [RingHom.mem_ker, eg]
        exact Polynomial.coeff_X_zero
      have eq := congrArg (fun z : S => (z : RatFunc F)) (Ideal.mem_bot.mp (h ▸ hx))
      exact Polynomial.X_ne_zero (hA (eq.trans (map_zero A).symm))
    · intro P hp
      by_cases hb : P = ⊥
      · exact Or.inl hb
      right
      let Q := Ideal.comap g P
      have : Q.IsPrime := Ideal.comap_isPrime g P
      have test (x : S) (p q : Polynomial F) (hq : q.coeff 0 ≠ 0)
          (he : x * g q = g p) : x ∈ P ↔ p ∈ Q := by
        change x ∈ P ↔ g p ∈ P
        rw [← he]
        exact ⟨P.mul_mem_right (g q), fun h => (hp.mem_or_mem h).resolve_right
          (fun h' => hp.ne_top (P.eq_top_of_isUnit_mem h' (gu q hq)))⟩
      have hQ : Q ≠ ⊥ := by
        intro h
        obtain ⟨x, hx, hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hb)
        obtain ⟨p, q, hq, he⟩ := rep x
        have hp0 := Ideal.mem_bot.mp (h ▸ (test x p q hq he).1 hx)
        have hprod : x * g q = 0 := by rw [he, hp0, map_zero]
        exact hx0 (Ideal.mem_bot.mpr ((mul_eq_zero.mp hprod).resolve_right (gu q hq).ne_zero))
      have hle : Q ≤ RingHom.ker C := by
        intro p hp'
        apply RingHom.mem_ker.mpr
        by_contra hn
        exact hp.ne_top (P.eq_top_of_isUnit_mem hp' (gu p hn))
      have eq : Q = RingHom.ker C :=
        (IsPrime.to_maximal_ideal hQ).eq_of_le (RingHom.ker_isPrime C).ne_top hle
      ext x
      obtain ⟨p, q, hq, he⟩ := rep x
      rw [test x p q hq he, eq, RingHom.mem_ker, RingHom.mem_ker]
      exact (zero_test x p q hq he).symm
  · intro x
    constructor
    · intro h hu
      exact (hu.map e).ne_zero h
    · intro hu
      obtain ⟨p, q, hq, he⟩ := rep x
      by_contra hn
      have hnp : p.coeff 0 ≠ 0 := fun hz => hn ((zero_test x p q hq he).2 hz)
      exact hu (isUnit_of_mul_isUnit_left (he.symm ▸ gu p hnp))

-- A nonzero pullback prime contains the kernel: in the outer ring, each
-- kernel element is in the radical of the ideal generated by any nonzero
-- element of the prime. Multiply once more to get a pullback coefficient.
private theorem kernel_in_prime {K k : Type*} [Field K] [Field k]
    {V : Subring K} {e : V →+* k} {W : Subring k}
    (hV : HasDim1 V) (he : IsResidueMap V e)
    (P : Ideal (pullbackSubring V e W)) (hp : P.IsPrime) (hb : P ≠ ⊥)
    (y : pullbackSubring V e W) (hyV : (y : K) ∈ V)
    (hy : e ⟨(y : K), hyV⟩ = 0) : y ∈ P := by
  rcases hV with ⟨I, hi, hit, hcases⟩
  have hki : RingHom.ker e = I := by
    have hle : I ≤ RingHom.ker e := fun b h => RingHom.mem_ker.mpr
      ((he.2 b).2 (fun hu => hi.ne_top (I.eq_top_of_isUnit_mem h hu)))
    exact (hcases _ (RingHom.ker_isPrime e)).resolve_left (fun eq =>
      (not_le_of_gt hit) (eq ▸ hle))
  obtain ⟨a, ha, ha0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hb)
  let av : V := ⟨(a : K), a.property.choose⟩
  let yv : V := ⟨(y : K), hyV⟩
  have haV : av ≠ 0 := fun h => ha0 (Ideal.mem_bot.mpr
    (Subtype.ext (congrArg (fun t : V => (t : K)) h)))
  have hyI : yv ∈ I := hki ▸ RingHom.mem_ker.mpr hy
  have hyrad : yv ∈ (Ideal.span ({av} : Set V)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    rcases hcases J hJ.2 with hbot | rfl
    · exact (haV (Ideal.mem_bot.mp (hbot ▸ hJ.1 (Ideal.mem_span_singleton_self av)))).elim
    · exact hyI
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hyrad
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
  have hzy : (↑(z * yv) : K) ∈ pullbackSubring V e W := ⟨(z * yv).property, by
    change e (z * yv) ∈ W
    rw [map_mul, show e yv = 0 from hy, mul_zero]
    exact W.zero_mem⟩
  let zy : pullbackSubring V e W := ⟨_, hzy⟩
  have eq : zy * a = y ^ (n + 1) := by
    apply Subtype.ext
    change ((z : K) * (y : K)) * (a : K) = (y : K) ^ (n + 1)
    have h := congrArg (fun t : V => (t : K)) hz
    change (z : K) * (a : K) = (y : K) ^ n at h
    rw [pow_succ, ← h, mul_right_comm]
  exact hp.mem_of_pow_mem _ (eq ▸ P.mul_mem_left zy ha)

private theorem two_places {K k l : Type*} [Field K] [Field k] [Field l]
    (V : Subring K) (e : V →+* k) (W : Subring k) (f : W →+* l)
    (hv : IsValSubring V) (hw : IsValSubring W)
    (he : IsResidueMap V e) (hf : IsResidueMap W f)
    (dv : HasDim1 V) (dw : HasDim1 W) :
    IsValSubring (pullbackSubring V e W) ∧ HasDim2 (pullbackSubring V e W) ∧
      ∃ τ : pullbackSubring V e W →+* l, IsResidueMap (pullbackSubring V e W) τ := by
  classical
  let R := pullbackSubring V e W
  have hle : R ≤ V := fun _ hx => hx.choose
  let j : R →+* V := Subring.inclusion hle
  let s : R →+* W := (e.comp j).codRestrict W (fun x => x.property.choose_spec)
  have hs : Function.Surjective s := by
    intro w
    obtain ⟨v, hv'⟩ := he.1 (w : k)
    exact ⟨⟨(v : K), ⟨v.property, hv'.symm ▸ w.property⟩⟩, Subtype.ext hv'⟩
  have lift_inv (x : V) (h : e x ≠ 0) :
      ∃ hi : (x : K)⁻¹ ∈ V, e ⟨(x : K)⁻¹, hi⟩ = (e x)⁻¹ := by
    have hu : IsUnit x := not_not.mp (fun hn => h ((he.2 x).2 hn))
    have hx : (x : K) ≠ 0 := fun eq => hu.ne_zero (Subtype.ext eq)
    have hi := (unit_subring_iff V x hx).1 hu
    have eq : x * (⟨(x : K)⁻¹, hi⟩ : V) = 1 := Subtype.ext (mul_inv_cancel₀ hx)
    have ee := congrArg e eq
    rw [map_mul, map_one] at ee
    exact ⟨hi, (inv_eq_of_mul_eq_one_right ee).symm⟩
  refine ⟨?_, ?_, f.comp s, ⟨hf.1.comp hs, ?_⟩⟩
  · have step (x : K) (hx : x ∈ V) : x ∈ R ∨ x⁻¹ ∈ R := by
      let v : V := ⟨x, hx⟩
      by_cases h : e v = 0
      · exact Or.inl ⟨hx, h.symm ▸ W.zero_mem⟩
      · rcases hw (e v) with h' | h'
        · exact Or.inl ⟨hx, h'⟩
        · obtain ⟨hi, eq⟩ := lift_inv v h
          exact Or.inr ⟨hi, eq.symm ▸ h'⟩
    intro x
    rcases hv x with hx | hx
    · exact step x hx
    · simpa only [inv_inv] using (step x⁻¹ hx).symm
  · obtain ⟨J, hj, hjt, hJ⟩ := dw
    have hker : (⊥ : Ideal R) < Ideal.comap s ⊥ := by
      obtain ⟨I, hi, hit, _⟩ := dv
      obtain ⟨v, hv', hv0⟩ := SetLike.exists_of_lt hit
      have hz := (he.2 v).2 (fun hu => hi.ne_top (I.eq_top_of_isUnit_mem hv' hu))
      let x : R := ⟨(v : K), ⟨v.property, hz.symm ▸ W.zero_mem⟩⟩
      have hx : x ∈ Ideal.comap s (⊥ : Ideal W) :=
        Ideal.mem_bot.mpr (Subtype.ext hz)
      apply bot_lt_iff_ne_bot.mpr
      intro eq
      have hx0 := Ideal.mem_bot.mp (eq ▸ hx)
      exact hv0 (Ideal.mem_bot.mpr (Subtype.ext (congrArg (fun t : R => (t : K)) hx0)))
    have : (⊥ : Ideal W).IsPrime := Ideal.bot_prime
    refine ⟨Ideal.comap s ⊥, Ideal.comap s J, Ideal.comap_isPrime s _,
      Ideal.comap_isPrime s J, hker, (Ideal.orderEmbeddingOfSurjective s hs).strictMono hjt, ?_⟩
    intro P hp
    by_cases hb : P = ⊥
    · exact Or.inl hb
    right
    have hkp : RingHom.ker s ≤ P := by
      intro y hy
      exact kernel_in_prime dv he P hp hb y (hle y.property)
        (congrArg (fun t : W => (t : k)) (RingHom.mem_ker.mp hy))
    have eq : Ideal.comap s (Ideal.map s P) = P := by
      rw [Ideal.comap_map_of_surjective s hs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hkp]
    have hprime := Ideal.map_isPrime_of_surjective hs hkp
    rcases hJ _ hprime with h | h
    · exact Or.inl (eq.symm.trans (congrArg (Ideal.comap s) h))
    · exact Or.inr (eq.symm.trans (congrArg (Ideal.comap s) h))
  · intro x
    change f (s x) = 0 ↔ ¬ IsUnit x
    constructor
    · intro hz hu
      exact ((hu.map s).map f).ne_zero hz
    · intro hn
      by_contra hz
      have hu : IsUnit (s x) := not_not.mp (fun h => hz ((hf.2 (s x)).2 h))
      have hxk : (s x : k) ≠ 0 := fun eq => hu.ne_zero (Subtype.ext eq)
      have hx : (x : K) ≠ 0 := fun eq => hxk (by
        have e0 : x = 0 := Subtype.ext eq
        rw [e0, map_zero]
        rfl)
      obtain ⟨hi, eq⟩ := lift_inv (j x) hxk
      exact hn ((unit_subring_iff R x hx).2
        ⟨hi, eq.symm ▸ (unit_subring_iff W (s x) hxk).1 hu⟩)

end

theorem OMA.solution : OMA.R_mo_243973_R1.H1 := by
  intro F _
  obtain ⟨hx, dx, ex, rex, _⟩ := coordinate_place F
  obtain ⟨hy, dy, ey, rey, hconst⟩ := coordinate_place (RatFunc F)
  obtain ⟨hv, hd, hr⟩ := two_places _ ey _ ex hy hx rey rex dy dx
  refine ⟨pullbackSubring _ ey _, hv, hd, hr, ?_⟩
  intro c
  refine ⟨const_mem _, ?_⟩
  rw [hconst]
  exact const_mem c
