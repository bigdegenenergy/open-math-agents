import OMAStatements.S_mo_181734
import Mathlib

open OMA.S_mo_181734

namespace OMA.P_mo_181734

open MvPolynomial

/-- A descending chain of submodules: top, then `K`, then bottom. -/
def chain {R V : Type} [Semiring R] [AddCommMonoid V] [Module R V] (K : Submodule R V) :
    ℕ → Submodule R V
  | 0 => ⊤
  | 1 => K
  | _ + 2 => ⊥

lemma chain_le {R V : Type} [Semiring R] [AddCommMonoid V] [Module R V] (K : Submodule R V) :
    ∀ i, chain K (i + 1) ≤ chain K i
  | 0 => by simp [chain]
  | 1 => by simp [chain]
  | n + 2 => by
      show (⊥ : Submodule R V) ≤ ⊥
      exact le_rfl

theorem part1 (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasFiniteLocallyFreeResolution R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := LinearMap.ker f
  let N := chain K
  refine ⟨1, fun i => ↥(N i), fun i => inferInstance, fun i => inferInstance,
    fun i => Module.Projective.of_basis (Submodule.basisOfPid (Pi.basisFun R (Fin n)) (N i)).2,
    fun i => Module.Finite.of_basis (Submodule.basisOfPid (Pi.basisFun R (Fin n)) (N i)).2,
    f ∘ₗ (N 0).subtype, fun i => Submodule.inclusion (chain_le K i), ?_, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨v, rfl⟩ := hf m
    exact ⟨⟨v, show v ∈ (⊤ : Submodule R (Fin n → R)) from Submodule.mem_top⟩, rfl⟩
  · ext ⟨v, hv⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w, hw⟩, h⟩
      have hwv : w = v := congrArg Subtype.val h
      rw [← hwv]
      exact LinearMap.mem_ker.mp (show w ∈ K from hw)
    · intro h
      exact ⟨⟨v, show v ∈ K from LinearMap.mem_ker.mpr h⟩, rfl⟩
  · intro i
    rw [Submodule.ker_inclusion, LinearMap.range_eq_bot]
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    have hv0 : v = 0 := by
      have hb : chain K (i + 1 + 1) = ⊥ := rfl
      have hv' : v ∈ chain K (i + 1 + 1) := hv
      rw [hb] at hv'
      exact (Submodule.mem_bot R).mp hv'
    apply Subtype.ext
    simp [hv0]
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    show Subsingleton ↥(⊥ : Submodule R (Fin n → R))
    infer_instance

/-! ### The invariant: exactness of multiplication by `a` and `b`. -/

def ZS {A B : Type} [CommRing A] [AddCommGroup B] [Module A B] (a b : A)
    (N : Submodule A B) : Prop :=
  ∀ v ∈ N, a • v = 0 → ∃ w ∈ N, v = b • w

lemma ZS_of_subsingleton {A B : Type} [CommRing A] [AddCommGroup B] [Module A B]
    [Subsingleton B] (a b : A) (N : Submodule A B) : ZS a b N :=
  fun _ _ _ => ⟨0, N.zero_mem, Subsingleton.elim _ _⟩

lemma key {A B C : Type} [CommRing A] [AddCommGroup B] [Module A B] [AddCommGroup C]
    [Module A C] (a b : A) (hab : a * b = 0) (f : B →ₗ[A] C)
    (hB : ZS a b (⊤ : Submodule A B)) (hK : ZS b a (LinearMap.ker f)) :
    ZS a b (LinearMap.range f) := by
  rintro c ⟨v, rfl⟩ hc
  have h1 : a • v ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_smul, hc]
  have h2 : b • (a • v) = 0 := by rw [smul_smul, mul_comm, hab, zero_smul]
  obtain ⟨u, hu, hu'⟩ := hK _ h1 h2
  have h3 : a • (v - u) = 0 := by rw [smul_sub, ← hu', sub_self]
  obtain ⟨w, -, hw⟩ := hB _ Submodule.mem_top h3
  refine ⟨f w, LinearMap.mem_range_self f w, ?_⟩
  have hv : v = b • w + u := by rw [← hw, sub_add_cancel]
  rw [hv, map_add, map_smul, LinearMap.mem_ker.mp hu, add_zero]

lemma proj_Z {A P : Type} [CommRing A] [AddCommGroup P] [Module A P] [hP : Module.Projective A P]
    (a b : A) (hring : ∀ r : A, a * r = 0 → ∃ r', r = b * r') :
    ZS a b (⊤ : Submodule A P) := by
  classical
  intro v _ hv
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  have hsv : ∀ i, a * s v i = 0 := by
    intro i
    have h := map_smul s a v
    rw [hv, map_zero] at h
    have h' := DFunLike.congr_fun h i
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h'
    exact h'.symm
  let c : A → A := fun r =>
    if r = 0 then 0 else if h : a * r = 0 then Classical.choose (hring r h) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hcs : ∀ i, s v i = b * c (s v i) := by
    intro i
    by_cases h0 : s v i = 0
    · simp [h0, c]
    · show s v i = b * (if s v i = 0 then 0 else
        if h : a * s v i = 0 then Classical.choose (hring (s v i) h) else 0)
      rw [if_neg h0, dif_pos (hsv i)]
      exact Classical.choose_spec (hring _ (hsv i))
  let g : P →₀ A := Finsupp.mapRange c hc0 (s v)
  have hsg : s v = b • g := by
    ext i
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact hcs i
  refine ⟨Finsupp.linearCombination A id g, Submodule.mem_top, ?_⟩
  calc v = Finsupp.linearCombination A id (s v) := (hs v).symm
    _ = _ := by rw [hsg, map_smul]

/-! ### The nodal ring. -/

noncomputable def xN (k : Type) [Field k] : NodalCurveRing k := Ideal.Quotient.mk _ (X 0)
noncomputable def yN (k : Type) [Field k] : NodalCurveRing k := Ideal.Quotient.mk _ (X 1)

variable {k : Type} [Field k]

lemma xN_def : xN k = Ideal.Quotient.mk _ (X 0) := rfl
lemma yN_def : yN k = Ideal.Quotient.mk _ (X 1) := rfl

lemma m_def : nodalMaximalIdeal k = Ideal.span {xN k, yN k} := rfl

lemma mk_eq_zero_iff (f : MvPolynomial (Fin 2) k) :
    (Ideal.Quotient.mk (Ideal.span {X 0 * X 1}) f = 0) ↔ X 0 * X 1 ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma X1_not_dvd_X0 : ¬ (X 1 : MvPolynomial (Fin 2) k) ∣ X 0 := by
  rintro ⟨g, hg⟩
  have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → k)) hg
  simp at h

lemma xy_zero : xN k * yN k = 0 := by
  rw [xN_def, yN_def, ← map_mul, mk_eq_zero_iff]

lemma yx_zero : yN k * xN k = 0 := by
  rw [mul_comm, xy_zero]

lemma ringA : ∀ r : NodalCurveRing k, xN k * r = 0 → ∃ r', r = yN k * r' := by
  intro r h
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [xN_def, ← map_mul, mk_eq_zero_iff] at h
  obtain ⟨g, rfl⟩ := (mul_dvd_mul_iff_left (X_ne_zero 0)).mp h
  exact ⟨Ideal.Quotient.mk _ g, by rw [yN_def, map_mul]⟩

lemma ringB : ∀ r : NodalCurveRing k, yN k * r = 0 → ∃ r', r = xN k * r' := by
  intro r h
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [yN_def, ← map_mul, mk_eq_zero_iff, mul_comm (X 0)] at h
  obtain ⟨g, rfl⟩ := (mul_dvd_mul_iff_left (X_ne_zero 1)).mp h
  exact ⟨Ideal.Quotient.mk _ g, by rw [xN_def, map_mul]⟩

lemma p_prime : (Ideal.span {xN k}).IsPrime := by
  haveI h1 : (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
  have h2 : RingHom.ker (Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}))
      ≤ Ideal.span {X 0} := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_span_singleton]
    exact dvd_mul_right _ _
  have := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective h2
  rwa [Ideal.map_span, Set.image_singleton] at this

lemma q_prime : (Ideal.span {yN k}).IsPrime := by
  haveI h1 : (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero 1)).mpr X_prime
  have h2 : RingHom.ker (Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}))
      ≤ Ideal.span {X 1} := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_span_singleton]
    exact dvd_mul_left _ _
  have := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective h2
  rwa [Ideal.map_span, Set.image_singleton] at this

lemma inf_eq : Ideal.span {xN k} ⊓ Ideal.span {yN k} = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  obtain ⟨hp, hq⟩ := Submodule.mem_inf.mp hr
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hq
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.mem_bot]
  rw [xN_def, yN_def, ← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
  have h1 : (X 1 : MvPolynomial (Fin 2) k) ∣ g * X 0 := by
    have h3 : (X 1 : MvPolynomial (Fin 2) k) ∣ h * X 1 - g * X 0 :=
      dvd_trans (dvd_mul_left _ _) hb
    have h4 := dvd_sub (dvd_mul_left (X 1 : MvPolynomial (Fin 2) k) h) h3
    simpa using h4
  have h2 : (X 1 : MvPolynomial (Fin 2) k) ∣ g :=
    ((X_prime).dvd_or_dvd h1).resolve_right X1_not_dvd_X0
  obtain ⟨c, rfl⟩ := h2
  rw [xN_def, ← map_mul, mk_eq_zero_iff]
  exact ⟨c, by ring⟩

lemma p_ne_q : Ideal.span {xN k} ≠ Ideal.span {yN k} := by
  intro hpq
  have hx : xN k ∈ Ideal.span {yN k} := hpq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [xN_def, yN_def, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at ha
  apply X1_not_dvd_X0 (k := k)
  have h1 : (X 1 : MvPolynomial (Fin 2) k) ∣ g * X 1 - X 0 := dvd_trans (dvd_mul_left _ _) ha
  have h2 := dvd_sub (dvd_mul_left (X 1 : MvPolynomial (Fin 2) k) g) h1
  simpa using h2

lemma xN_mem : xN k ∈ nodalMaximalIdeal k := by
  rw [m_def]; exact Ideal.subset_span (by simp)

lemma yN_mem : yN k ∈ nodalMaximalIdeal k := by
  rw [m_def]; exact Ideal.subset_span (by simp)

lemma m_ne_top : nodalMaximalIdeal k ≠ ⊤ := by
  let ε : NodalCurveRing k →+* k :=
    Ideal.Quotient.lift _ (MvPolynomial.constantCoeff) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      simp)
  have hle : nodalMaximalIdeal k ≤ RingHom.ker ε := by
    rw [m_def, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · simp [ε, xN_def]
    · simp [ε, yN_def]
  intro htop
  have h1 : (1 : NodalCurveRing k) ∈ RingHom.ker ε := hle (htop ▸ Submodule.mem_top)
  simp at h1

lemma smul_quot_zero (r : NodalCurveRing k) (hr : r ∈ nodalMaximalIdeal k)
    (w : NodalCurveRing k ⧸ nodalMaximalIdeal k) : r • w = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ hr

lemma no_res : ¬ HasFiniteProjectiveResolution (NodalCurveRing k)
    (NodalCurveRing k ⧸ nodalMaximalIdeal k) := by
  rintro ⟨n, P, iA, iM, iP, aug, d, hsurj, h0, hex, hsub⟩
  have Pz1 : ∀ i, ZS (xN k) (yN k) (⊤ : Submodule (NodalCurveRing k) (P i)) :=
    fun i => proj_Z _ _ ringA
  have Pz2 : ∀ i, ZS (yN k) (xN k) (⊤ : Submodule (NodalCurveRing k) (P i)) :=
    fun i => proj_Z _ _ ringB
  have hker : ∀ t j, n ≤ j + t →
      ZS (xN k) (yN k) (LinearMap.ker (d j)) ∧ ZS (yN k) (xN k) (LinearMap.ker (d j)) := by
    intro t
    induction t with
    | zero =>
      intro j hj
      haveI : Subsingleton (P (j + 1)) := hsub _ (by omega)
      exact ⟨ZS_of_subsingleton _ _ _, ZS_of_subsingleton _ _ _⟩
    | succ t ih =>
      intro j hj
      obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
      rw [← hex j]
      exact ⟨key _ _ xy_zero (d (j + 1)) (Pz1 _) h2, key _ _ yx_zero (d (j + 1)) (Pz2 _) h1⟩
  obtain ⟨k1, k2⟩ := hker n 0 (by omega)
  have r2 : ZS (yN k) (xN k) (LinearMap.ker aug) := by
    rw [← h0]; exact key _ _ yx_zero (d 0) (Pz2 _) k1
  have m1 : ZS (xN k) (yN k) (LinearMap.range aug) := key _ _ xy_zero aug (Pz1 0) r2
  rw [LinearMap.range_eq_top.mpr hsurj] at m1
  obtain ⟨w, -, hw⟩ := m1 (1 : NodalCurveRing k ⧸ nodalMaximalIdeal k) Submodule.mem_top
    (smul_quot_zero _ xN_mem _)
  rw [smul_quot_zero _ yN_mem] at hw
  have hw' : Ideal.Quotient.mk (nodalMaximalIdeal k) 1 = 0 := by
    rw [map_one]; exact hw
  exact m_ne_top ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hw'))

theorem part2 (k : Type) [Field k] :
    IsReduced (NodalCurveRing k) ∧
      (∃ p q : Ideal (NodalCurveRing k), p.IsPrime ∧ q.IsPrime ∧ p ≠ q ∧ p ⊓ q = ⊥) ∧
      (∀ e : NodalCurveRing k, e * e = e → e = 0 ∨ e = 1) ∧
      Module.Finite (NodalCurveRing k) (NodalCurveRing k ⧸ nodalMaximalIdeal k) ∧
      ¬ HasFiniteProjectiveResolution (NodalCurveRing k)
          (NodalCurveRing k ⧸ nodalMaximalIdeal k) := by
  have hp := p_prime (k := k)
  have hq := q_prime (k := k)
  have hpm : Ideal.span {xN k} ≤ nodalMaximalIdeal k :=
    (Ideal.span_singleton_le_iff_mem _).mpr xN_mem
  have hqm : Ideal.span {yN k} ≤ nodalMaximalIdeal k :=
    (Ideal.span_singleton_le_iff_mem _).mpr yN_mem
  refine ⟨?_, ⟨_, _, hp, hq, p_ne_q, inf_eq⟩, ?_, ?_, no_res⟩
  · constructor
    rintro r ⟨n, hn⟩
    have h1 : r ∈ Ideal.span {xN k} :=
      hp.mem_of_pow_mem n (by rw [hn]; exact Submodule.zero_mem _)
    have h2 : r ∈ Ideal.span {yN k} :=
      hq.mem_of_pow_mem n (by rw [hn]; exact Submodule.zero_mem _)
    have h3 : r ∈ Ideal.span {xN k} ⊓ Ideal.span {yN k} := ⟨h1, h2⟩
    rwa [inf_eq, Ideal.mem_bot] at h3
  · intro e he
    have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have hzp : e * (1 - e) ∈ Ideal.span {xN k} := by rw [h0]; exact Submodule.zero_mem _
    have hzq : e * (1 - e) ∈ Ideal.span {yN k} := by rw [h0]; exact Submodule.zero_mem _
    rcases hp.mem_or_mem hzp with h1 | h1 <;> rcases hq.mem_or_mem hzq with h2 | h2
    · left
      have h3 : e ∈ Ideal.span {xN k} ⊓ Ideal.span {yN k} := ⟨h1, h2⟩
      rwa [inf_eq, Ideal.mem_bot] at h3
    · exfalso
      apply m_ne_top (k := k)
      have h3 : e + (1 - e) ∈ nodalMaximalIdeal k := Ideal.add_mem _ (hpm h1) (hqm h2)
      rw [add_sub_cancel] at h3
      exact (Ideal.eq_top_iff_one _).mpr h3
    · exfalso
      apply m_ne_top (k := k)
      have h3 : (1 - e) + e ∈ nodalMaximalIdeal k := Ideal.add_mem _ (hpm h1) (hqm h2)
      rw [sub_add_cancel] at h3
      exact (Ideal.eq_top_iff_one _).mpr h3
    · right
      have h3 : 1 - e ∈ Ideal.span {xN k} ⊓ Ideal.span {yN k} := ⟨h1, h2⟩
      rw [inf_eq, Ideal.mem_bot, sub_eq_zero] at h3
      exact h3.symm
  · first
      | infer_instance
      | exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

end OMA.P_mo_181734

theorem OMA.solution : type_of% @OMA.S_mo_181734.main := by
  exact ⟨fun R _ _ _ M _ _ _ => OMA.P_mo_181734.part1 R M, fun k _ => OMA.P_mo_181734.part2 k⟩
