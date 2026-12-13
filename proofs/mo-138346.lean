import OMAStatements.S_mo_138346
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

open OMA.S_mo_138346
open scoped BigOperators

namespace OMA.P_mo_138346

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def horner {R : Type*} [CommRing R] {A : Type*} (f : A → R) : List A → Polynomial R
  | [] => 0
  | a :: as => Polynomial.C (f a) + Polynomial.X * horner f as

noncomputable def lift : (n : ℕ) → MPoly n → P n
  | 0, c => MvPolynomial.C c
  | n + 1, ps => (MvPolynomial.finSuccEquiv ℚ n).symm (horner (lift n) ps)

theorem horner_coeff {R A : Type*} [CommRing R] (f : A → R) (ps : List A) (i : ℕ) :
    (horner f ps).coeff i = (ps[i]?.map f).getD 0 := by
  induction ps generalizing i with
  | nil => simp [horner]
  | cons p ps ih =>
    cases i <;> simp [horner, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih]

theorem lift_onto (n : ℕ) : Function.Surjective (lift n) := by
  induction n with
  | zero =>
    intro p
    refine ⟨MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0) p, ?_⟩
    rw [lift, ← MvPolynomial.isEmptyAlgEquiv_symm_apply]
    exact (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).symm_apply_apply p
  | succ n ih =>
    intro p
    classical
    let q := MvPolynomial.finSuccEquiv ℚ n p
    let a (i : ℕ) := Classical.choose (ih (q.coeff i))
    refine ⟨List.ofFn (fun i : Fin (q.natDegree + 1) => a i), ?_⟩
    apply (MvPolynomial.finSuccEquiv ℚ n).injective
    simp only [lift, AlgEquiv.apply_symm_apply, ← show MvPolynomial.finSuccEquiv ℚ n p = q from rfl]
    change horner (lift n) (List.ofFn _) = q
    apply Polynomial.ext
    intro i
    rw [horner_coeff, List.getElem?_ofFn]
    change (Option.map (lift n) (if h : i < q.natDegree + 1 then some (a i) else none)).getD 0 = _
    split
    · exact Classical.choose_spec (ih (q.coeff i))
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)).symm

theorem lift_coeff (n : ℕ) (p : MPoly n) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (lift n p) = coeff p d := by
  induction n with
  | zero =>
    have hd : d = 0 := Finsupp.ext fun i => Fin.elim0 i
    simp [hd, lift, coeff]
  | succ n ih =>
    rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [lift, AlgEquiv.apply_symm_apply, horner_coeff, coeff, Finsupp.cons_zero]
    have hd : (fun i => (Finsupp.cons (d 0) d.tail) i.succ) = (d.tail : Fin n → ℕ) :=
      funext fun i => Finsupp.cons_succ i _ _
    rw [hd]
    cases h : p[d 0]? <;> simp [h, ih]

theorem lift_eval (n : ℕ) (p : MPoly n) (a : Fin n → ℚ) :
    MvPolynomial.eval a (lift n p) = eval p a := by
  induction n with
  | zero => simp [lift, eval]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, MvPolynomial.eval_eq_eval_mv_eval']
    simp only [lift, AlgEquiv.apply_symm_apply, ← Polynomial.eval₂_eq_eval_map]
    induction p with
    | nil => simp [horner, eval, evalList]
    | cons p ps hp =>
      simp only [horner, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, ih, eval, evalList, Fin.cons_zero, Fin.cons_succ]
      rw [hp]
      simp only [eval, Fin.cons_zero, Fin.cons_succ]

theorem horner_add {R : Type*} {A : Type} [CommRing R] (f : A → R) (add : A → A → A)
    (hf : ∀ a b, f (add a b) = f a + f b) (ps qs : List A) :
    horner f (addList add ps qs) = horner f ps + horner f qs := by
  induction ps generalizing qs with
  | nil => simp [horner, addList]
  | cons p ps ih =>
    cases qs with
    | nil => simp [horner, addList]
    | cons q qs => simp [horner, addList, hf, ih, mul_add] <;> abel

@[simp] theorem lift_zero (n : ℕ) : lift n (zeroP n) = 0 := by
  cases n <;> simp [lift, zeroP, horner]

@[simp] theorem lift_const (n : ℕ) (r : ℚ) : lift n (constP n r) = MvPolynomial.C r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv ℚ n).injective
    simp [lift, constP, horner, ih, MvPolynomial.finSuccEquiv_apply]

@[simp] theorem lift_one (n : ℕ) : lift n (oneP n) = 1 := by
  have h : oneP n = constP n 1 := by induction n <;> simp [oneP, constP, *]
  simp [h]

@[simp] theorem lift_var (n : ℕ) (i : Fin n) : lift n (varP i) = MvPolynomial.X i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv ℚ n).injective
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero]
      change (MvPolynomial.finSuccEquiv ℚ n)
        ((MvPolynomial.finSuccEquiv ℚ n).symm (horner (lift n) [zeroP n, oneP n])) = _
      simp [horner]
    · rw [MvPolynomial.finSuccEquiv_X_succ]
      change (MvPolynomial.finSuccEquiv ℚ n)
        ((MvPolynomial.finSuccEquiv ℚ n).symm (horner (lift n) [varP j])) = _
      simp [horner, ih]

@[simp] theorem lift_add (n : ℕ) (p q : MPoly n) : lift n (addP p q) = lift n p + lift n q := by
  induction n with
  | zero => simp [lift, addP]
  | succ n ih => simp [lift, addP, horner_add _ _ ih, map_add]

@[simp] theorem lift_neg (n : ℕ) (p : MPoly n) : lift n (negP p) = -lift n p := by
  induction n with
  | zero => simp [lift, negP]
  | succ n ih =>
    have h (ps : List (MPoly n)) :
        horner (lift n) (ps.map negP) = -horner (lift n) ps := by
      induction ps <;> simp [horner, ih, *, add_comm]
    simp [lift, negP, h, map_neg]

@[simp] theorem lift_mul (n : ℕ) (p q : MPoly n) : lift n (mulP p q) = lift n p * lift n q := by
  induction n with
  | zero => simp [lift, mulP]
  | succ n ih =>
    have h (a : MPoly n) (qs : List (MPoly n)) :
        horner (lift n) (qs.map (mulP a)) = Polynomial.C (lift n a) * horner (lift n) qs := by
      induction qs <;> simp [horner, ih, *, mul_add] <;> ring
    have hm (ps qs : List (MPoly n)) :
        horner (lift n) (mulList (zeroP n) addP mulP ps qs) = horner (lift n) ps * horner (lift n) qs := by
      induction ps <;> simp [mulList, horner_add _ _ (lift_add n), horner, h, *, add_mul, mul_assoc]
    simp [lift, mulP, hm, map_mul]

theorem lift_grid {n : ℕ} (i : Fin n) (s : List ℚ) (hs : s.Nodup) :
    lift n (vanishingPoly i s) = ∏ r ∈ s.toFinset, (MvPolynomial.X i - MvPolynomial.C r) := by
  rw [List.prod_toFinset _ hs]
  induction s with
  | nil => simp [vanishingPoly]
  | cons r s ih => simp [vanishingPoly, subP, sub_eq_add_neg, ih (List.nodup_cons.mp hs).2]

theorem lift_sum {n : ℕ} (s : Fin n → List ℚ) (h : Fin n → MPoly n) (k : ℕ) (hk : k ≤ n) :
    lift n (idealSum s h k hk) =
      ∑ i : Fin k, lift n (h ⟨i, lt_of_lt_of_le i.isLt hk⟩) *
        lift n (vanishingPoly ⟨i, lt_of_lt_of_le i.isLt hk⟩ (s ⟨i, lt_of_lt_of_le i.isLt hk⟩)) := by
  induction k with
  | zero => simp [idealSum]
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp [idealSum, ih, Fin.val_castSucc, Fin.val_last]

theorem grid {n : ℕ} (s : Fin n → List ℚ) (p : MPoly n) (hs : ∀ i, (s i).Nodup) :
    (∀ a : Fin n → ℚ, (∀ i, a i ∈ s i) → eval p a = 0) ↔ InGridIdeal s p := by
  classical
  simp only [← lift_eval]
  let g (i : Fin n) : P n := ∏ r ∈ (s i).toFinset, (MvPolynomial.X i - MvPolynomial.C r)
  have hsum (h : Fin n → MPoly n) :
      lift n (idealSum s h n (Nat.le_refl n)) = ∑ i, lift n (h i) * g i := by
    simpa only [lift_grid _ _ (hs _)] using lift_sum s h n (Nat.le_refl n)
  constructor
  · intro he
    have hf : ∃ h : Fin n → P n, lift n p = ∑ i, h i * g i := by
      by_cases hn : ∀ i, (s i).toFinset.Nonempty
      · obtain ⟨h, _, hh⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination
          (fun i => (s i).toFinset) hn (lift n p) (by simpa using he)
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype h (fun i (x : P n) => x • g i)
          (fun _ => zero_smul _ _)] at hh
        exact ⟨h, by simpa [g, smul_eq_mul] using hh⟩
      · push Not at hn
        obtain ⟨i, hi⟩ := hn
        refine ⟨fun j => if j = i then lift n p else 0, ?_⟩
        simp [apply_ite (fun x => x * _), g, hi]
    obtain ⟨h, hh⟩ := hf
    choose q hq using fun i => lift_onto n (h i)
    have heq : lift n p = lift n (idealSum s q n (Nat.le_refl n)) := by rw [hh, hsum]; simp [hq]
    refine ⟨q, fun d => ?_⟩
    simpa only [lift_coeff, Finsupp.coe_equivFunOnFinite_symm] using
      congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d)) heq
  · rintro ⟨h, hh⟩ a ha
    have he : lift n p = lift n (idealSum s h n (Nat.le_refl n)) :=
      MvPolynomial.ext _ _ fun d => by simpa only [lift_coeff] using hh d
    rw [he, hsum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    apply mul_eq_zero.mpr
    right
    change (MvPolynomial.eval a) (∏ r ∈ (s i).toFinset, (MvPolynomial.X i - MvPolynomial.C r)) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (List.mem_toFinset.mpr (ha i)) (by simp)

theorem exponent {n : ℕ} (d : Fin n →₀ ℕ) : d.degree = sumExp d := by
  rw [Finsupp.degree_eq_sum]
  induction n with
  | zero => simp [sumExp]
  | succ n ih =>
    rw [Fin.sum_univ_succ, sumExp]
    exact congrArg (d 0 + ·) (ih d.tail)

theorem degree_bound {n D : ℕ} (p : MPoly n) :
    HasTotalDeg D p ↔ (lift n p).totalDegree ≤ D := by
  constructor
  · intro h
    apply Finset.sup_le
    intro d hd
    change d.degree ≤ D
    by_contra! hd'
    exact (MvPolynomial.mem_support_iff.mp hd) (by rw [lift_coeff]; exact h d (by rwa [exponent] at hd'))
  · intro h d hd
    let ds := Finsupp.equivFunOnFinite.symm d
    simpa only [lift_coeff, ds, Finsupp.coe_equivFunOnFinite_symm] using
      (MvPolynomial.coeff_eq_zero_of_totalDegree_lt (f := lift n p) (d := ds)
        (show (lift n p).totalDegree < ds.degree from h.trans_lt (by rwa [exponent])))

theorem nonvanish {n : ℕ} (s : Fin n → List ℚ) (t : Fin n → ℕ) (p : MPoly n)
    (hs : ∀ i, (s i).Nodup) (ht : ∀ i, t i < (s i).length)
    (hp : HasTotalDeg (sumExp t) p) (hc : coeff p t ≠ 0) :
    ∃ a : Fin n → ℚ, (∀ i, a i ∈ s i) ∧ eval p a ≠ 0 := by
  classical
  let d := Finsupp.equivFunOnFinite.symm t
  have hd : MvPolynomial.coeff d (lift n p) ≠ 0 := by simpa only [lift_coeff, d, Finsupp.coe_equivFunOnFinite_symm] using hc
  have he : (lift n p).totalDegree = d.degree :=
    le_antisymm (by simpa only [exponent, d, Finsupp.coe_equivFunOnFinite_symm] using (degree_bound p).mp hp)
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd))
  simpa only [List.mem_toFinset, lift_eval] using
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero (lift n p) d hd he
      (fun i => (s i).toFinset) (fun i => by simpa [d, List.toFinset_card_of_nodup (hs i)] using ht i)

theorem graph_eval {n : ℕ} (G : FinGraph n) (a : Fin n → ℚ) :
    eval (graphPoly G) a ≠ 0 ↔ IsProperColoring G a := by
  rw [← lift_eval]
  obtain ⟨es⟩ := G
  induction es with
  | nil => simp [graphPoly, graphPolyList, IsProperColoring]
  | cons e es ih =>
    simpa [graphPoly, graphPolyList, IsProperColoring, subP, ← sub_eq_add_neg, sub_ne_zero] using
      (and_congr_right (fun _ : a e.1 ≠ a e.2 => ih))

theorem graph_degree {n : ℕ} (es : List (Fin n × Fin n)) :
    HasTotalDeg es.length (graphPolyList es) := by
  apply (degree_bound _).mpr
  induction es with
  | nil => simp [graphPolyList]
  | cons e es ih =>
    simp only [graphPolyList, lift_mul, subP, lift_add, lift_neg, lift_var, ← sub_eq_add_neg, List.length_cons]
    have h := MvPolynomial.totalDegree_sub (MvPolynomial.X e.1 : P n) (MvPolynomial.X e.2)
    simp only [MvPolynomial.totalDegree_X, max_self] at h
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

theorem color_grid {n : ℕ} (G : FinGraph n) (s : List ℚ) (hs : s.Nodup) :
    (¬∃ c : Fin n → ℚ, (∀ i, c i ∈ s) ∧ IsProperColoring G c) ↔
      InGridIdeal (fun _ => s) (graphPoly G) := by
  rw [← grid _ _ (fun _ => hs)]
  simp [← graph_eval, not_and]

theorem list_color {n : ℕ} (G : FinGraph n) (s : Fin n → List ℚ) (t : Fin n → ℕ)
    (hs : ∀ i, (s i).Nodup) (ht : ∀ i, t i < (s i).length)
    (hd : sumExp t = G.edges.length) (hc : coeff (graphPoly G) t ≠ 0) :
    ∃ c : Fin n → ℚ, (∀ i, c i ∈ s i) ∧ IsProperColoring G c := by
  simpa only [graph_eval] using nonvanish s t (graphPoly G) hs ht (hd ▸ graph_degree G.edges) hc

end OMA.P_mo_138346

open OMA.P_mo_138346

theorem OMA.solution : type_of% @OMA.S_mo_138346.main := by
  refine ⟨fun _ => grid, fun _ => nonvanish, fun _ G => ⟨graph_eval G, color_grid G, list_color G⟩, ?_⟩
  refine ⟨(color_grid _ _ (by decide)).mp ?_, (color_grid _ _ (by decide)).not.mp ?_, ?_⟩
  · rintro ⟨c, hc, hp⟩
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp [IsProperColoring, graphK3] at hp
    simp at h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  · push Not
    refine ⟨![0, 1, 2], ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · apply (graph_eval _ _).mp
      decide +kernel
  · intro s hs h0 h1 h2
    apply list_color graphK3 s ![2, 1, 0] hs
    · intro i
      fin_cases i <;> assumption
    · decide +kernel
    · decide +kernel
