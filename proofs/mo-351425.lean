import OMAStatements.S_mo_351425
import Mathlib

open OMA.S_mo_351425

namespace OMA.P_mo_351425

lemma frob_entry {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (s n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (frobGL R p s n A).1 i j = (A.1 i j) ^ (p ^ s) := rfl

lemma map_entry {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (mapGL φ n A).1 i j = φ (A.1 i j) := rfl

lemma frob_map {R S : Type} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime] [CharP R p]
    [CharP S p] (φ : R →+* S) (s n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) R) :
    frobGL S p s n (mapGL φ n A) = mapGL φ n (frobGL R p s n A) :=
  Units.ext <| Matrix.ext fun i j => by
    rw [frob_entry, map_entry, map_entry, frob_entry, map_pow]

lemma gl1_comm {R : Type} [CommRing R] (x y : Matrix.GeneralLinearGroup (Fin 1) R) :
    x * y = y * x :=
  Units.ext <| Matrix.ext fun i j => by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    ring

lemma gl1_pow {R : Type} [CommRing R] (x : Matrix.GeneralLinearGroup (Fin 1) R) (k : ℕ)
    (i j : Fin 1) : (x ^ k).1 i j = (x.1 i j) ^ k := by
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

lemma frob1 {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (s : ℕ)
    (x : Matrix.GeneralLinearGroup (Fin 1) R) : frobGL R p s 1 x = x ^ (p ^ s) :=
  Units.ext <| Matrix.ext fun i j => by rw [frob_entry, gl1_pow]

lemma det_frob {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (s n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (frobGL R p s n A) =
      (Matrix.GeneralLinearGroup.det A) ^ (p ^ s) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val,
    Matrix.GeneralLinearGroup.val_det_apply]
  change Matrix.det ((RingHom.mapMatrix (iterateFrobenius R p s)) A.1) = _
  rw [← RingHom.map_det, iterateFrobenius_def]

lemma iter_per {K : Type} [CommRing K] (p : ℕ) (x : K) (d k : ℕ) (h : x ^ (p ^ d) = x) :
    x ^ (p ^ (d * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]


lemma part3 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (G : Type) [Group G] [Finite G] (n : ℕ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K),
    ∃ s : ℕ, 0 < s ∧ ∀ g : G, frobGL K p s n (ρ g) = ρ g := by
  intro p _ K _ _ _ _ G _ _ n ρ
  have hper : ∀ x : K, ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x := by
    intro x
    have hint : IsIntegral (ZMod p) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have : Module.Finite (ZMod p) (Algebra.adjoin (ZMod p) {x}) :=
      Algebra.finite_adjoin_simple_of_isIntegral hint
    have : Finite (Algebra.adjoin (ZMod p) {x}) := Module.finite_of_finite (ZMod p)
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨x ^ (p ^ k), Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)) _⟩ :
        Algebra.adjoin (ZMod p) {x}))
    have he' : x ^ (p ^ a) = x ^ (p ^ b) := congrArg Subtype.val he
    have key : ∀ a b : ℕ, a < b → x ^ (p ^ a) = x ^ (p ^ b) → x ^ (p ^ (b - a)) = x := by
      intro a b hlt h
      apply (iterateFrobenius K p a).injective
      rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
        Nat.sub_add_cancel hlt.le, h]
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨b - a, Nat.sub_pos_of_lt h, key a b h he'⟩
    · exact ⟨a - b, Nat.sub_pos_of_lt h, key b a h he'.symm⟩
  choose d hd hdx using hper
  haveI : Fintype G := Fintype.ofFinite G
  let f : G × Fin n × Fin n → ℕ := fun t => d ((ρ t.1).1 t.2.1 t.2.2)
  refine ⟨∏ t, f t, Finset.prod_pos (fun t _ => hd _), fun g => ?_⟩
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [frob_entry]
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ (g, i, j))
  rw [hk]
  exact iter_per p _ _ _ (hdx _)

lemma part2c : ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [IsDomain S] [CharP S p] (s n : ℕ),
      0 < s → ∀ (h A B : Matrix.GeneralLinearGroup (Fin n) S),
      frobGL S p s n A = h * A →
      frobGL S p s n B = h * B →
      frobGL S p s n (A⁻¹ * B) = A⁻¹ * B ∧
      (∀ i j : Fin n, (A⁻¹ * B).1 i j ∈ frobFixSet S p s) ∧
      (frobFixSet S p s).Finite ∧ Set.ncard (frobFixSet S p s) ≤ p ^ s := by
  classical
  intro p _ S _ _ _ s n hs h A B hA hB
  have h1 : frobGL S p s n (A⁻¹ * B) = A⁻¹ * B := by
    rw [map_mul, map_inv, hA, hB]
    group
  have hp1 : 1 < p ^ s := Nat.one_lt_pow hs.ne' (Fact.out : p.Prime).one_lt
  set P : Polynomial S := Polynomial.X ^ (p ^ s) - Polynomial.X with hPdef
  have hdeg : P.natDegree = p ^ s := by
    have h1' : (Polynomial.X : Polynomial S).degree < (Polynomial.X ^ (p ^ s) : Polynomial S).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X]
      exact_mod_cast hp1
    rw [hPdef, Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_sub_eq_left_of_degree_lt h1'), Polynomial.natDegree_X_pow]
  have hP : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : frobFixSet S p s ⊆ (P.roots.toFinset : Set S) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hP]
    simp only [hPdef, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact sub_eq_zero.mpr hx
  refine ⟨h1, fun i j => ?_, (P.roots.toFinset.finite_toSet).subset hsub, ?_⟩
  · show ((A⁻¹ * B).1 i j) ^ (p ^ s) = (A⁻¹ * B).1 i j
    rw [← frob_entry, h1]
  · calc Set.ncard (frobFixSet S p s) ≤ Set.ncard (P.roots.toFinset : Set S) :=
          Set.ncard_le_ncard hsub (P.roots.toFinset.finite_toSet)
      _ = P.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ = p ^ s := hdeg

end OMA.P_mo_351425

open OMA.P_mo_351425

theorem OMA.solution : type_of% @OMA.S_mo_351425.main := by
  have part2a : ∀ (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CharP R p] [CommRing S]
      [CharP S p] (φ : R →+* S) (ι : Type) (s n : ℕ)
      (g : ι → ι → Matrix.GeneralLinearGroup (Fin n) R)
      (h : ι → Matrix.GeneralLinearGroup (Fin n) R),
      (∀ i j : ι, frobGL R p s n (g i j) = h i * g i j * (h j)⁻¹) →
      (∀ (i j : ι) (Ai : Matrix.GeneralLinearGroup (Fin n) S),
        frobGL S p s n Ai = mapGL φ n (h i) * Ai →
        frobGL S p s n ((mapGL φ n (g i j))⁻¹ * Ai) =
          mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * Ai)) := by
    intro p _ R S _ _ _ _ φ ι s n g h hh i j Ai hAi
    rw [map_mul, map_inv, frob_map, hh, hAi, map_mul, map_mul, map_inv]
    group
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro p _ R _ _ ι s n g g₁ g₂
    refine ⟨fun hg i j k => ?_, ?_⟩
    · simp only
      rw [← map_mul, hg]
    · rintro ⟨h, hh⟩
      exact ⟨fun i => frobGL R p s n (h i), fun i j => by simp only [hh, map_mul, map_inv]⟩
  · intro p _ R _ _ ι s g
    have hpos : 1 ≤ p ^ s := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have key : ∀ (x a b : Matrix.GeneralLinearGroup (Fin 1) R),
        (frobGL R p s 1 x = a * x * b⁻¹ ↔ x ^ (p ^ s - 1) = a * b⁻¹) := by
      intro x a b
      have e1 : x ^ (p ^ s) = x ^ (p ^ s - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      have e2 : a * x * b⁻¹ = a * b⁻¹ * x := by
        rw [mul_assoc, gl1_comm x, ← mul_assoc]
      rw [frob1, e1, e2, mul_left_inj]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h, fun i j => (key _ _ _).1 (hh i j)⟩
    · rintro ⟨h, hh⟩
      exact ⟨h, fun i j => (key _ _ _).2 (hh i j)⟩
  · intro p _ R S _ _ _ _ φ ι s n g h hg hh
    refine ⟨part2a p R S φ ι s n g h hh, ?_⟩
    rintro ⟨i₀, A₀, hA₀⟩
    refine ⟨fun j => (mapGL φ n (g i₀ j))⁻¹ * A₀, fun i j => ?_,
      fun j => part2a p R S φ ι s n g h hh i₀ j A₀ hA₀⟩
    dsimp only
    rw [← hg i₀ i j, map_mul]
    group
  · exact part2c
  · intro p _ R _ _ s hs a
    have hd : Polynomial.derivative
        (Polynomial.X ^ (p ^ s) - Polynomial.C (a : R) * Polynomial.X) =
          - Polynomial.C (a : R) := by
      simp [Polynomial.derivative_X_pow, CharP.cast_eq_zero, hs.ne']
    refine ⟨hd, ?_⟩
    rw [hd]
    exact (a.isUnit.map Polynomial.C).neg
  · exact part3
  · intro p _ R _ _ ι s n g ⟨h, hh⟩
    refine ⟨fun i => Matrix.GeneralLinearGroup.det (h i), fun i j => ?_⟩
    have hpos : 1 ≤ p ^ s := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have e := congrArg Matrix.GeneralLinearGroup.det (hh i j)
    have e1 : (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s) =
        (Matrix.GeneralLinearGroup.det (g i j)) ^ (p ^ s - 1) *
          Matrix.GeneralLinearGroup.det (g i j) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    simp only at e
    rw [det_frob, map_mul, map_mul, map_inv, e1,
      mul_right_comm (Matrix.GeneralLinearGroup.det (h i))] at e
    exact mul_right_cancel e
  · intro p _ s hs h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
    have := Nat.one_lt_pow hs.ne' (Fact.out : p.Prime).one_lt
    omega
