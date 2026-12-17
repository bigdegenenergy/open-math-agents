import OMAStatements.S_mo_492716
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List

open OMA.S_mo_492716
open scoped BigOperators

namespace OMA.P_mo_492716

variable {F : Type} (K : CommField F)

def Carrier (_ : CommField F) : Type := F

noncomputable instance : Field (Carrier K) := by
  classical
  letI : Add (Carrier K) := ⟨K.add⟩
  letI : Mul (Carrier K) := ⟨K.mul⟩
  letI : Neg (Carrier K) := ⟨K.neg⟩
  letI : Zero (Carrier K) := ⟨K.zero⟩
  letI : One (Carrier K) := ⟨K.one⟩
  letI : Inv (Carrier K) := ⟨fun a => if a = 0 then 0 else K.inv a⟩
  refine Field.ofMinimalAxioms _ K.add_assoc K.zero_add (fun a => ?_)
    K.mul_assoc K.mul_comm K.one_mul (fun a ha => ?_) ?_ K.left_distrib
    ⟨0, 1, K.zero_ne_one⟩
  · exact (K.add_comm (K.neg a) a).trans (K.add_neg_cancel a)
  · change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    have ha' : (show F from a) ≠ K.zero := ha
    exact (congrArg (K.mul a) (if_neg ha')).trans (K.mul_inv_cancel a ha)
  · exact if_pos rfl

abbrev asCarrier (a : F) : Carrier K := a

variable {r d N : Nat}

abbrev asList (l : List F) : List (Carrier K) := l

theorem pow_eq (a : F) (n : Nat) : fpow K a n = asCarrier K a ^ n := by
  induction n with
  | zero => exact (pow_zero (asCarrier K a)).symm
  | succ n ih =>
    exact (congrArg (fun b => asCarrier K b * asCarrier K a) ih).trans (pow_succ _ n).symm

theorem sum_eq {n : Nat} (f : Fin n → F) : sumFin K f = ∑ i, asCarrier K (f i) := by
  induction n with
  | zero => simp [sumFin]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change asCarrier K (sumFin K (fun i => f i.castSucc)) + asCarrier K (f (Fin.last n)) = _
    rw [ih]

theorem prod_eq {n : Nat} (f : Fin n → F) : prodFin K f = ∏ i, asCarrier K (f i) := by
  induction n with
  | zero => simp [prodFin]; rfl
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change asCarrier K (prodFin K (fun i => f i.castSucc)) * asCarrier K (f (Fin.last n)) = _
    rw [ih]

theorem list_eq (l : List F) : sumList K l = (asList K l).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun b => asCarrier K a + asCarrier K b) ih

theorem degree_eq {n : Nat} (e : Fin n → Nat) : sumNat e = ∑ i, e i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Fin.sum_univ_castSucc, ih]

theorem monomial_scale (m : Monomial r d) (x : Fin (r + 1) → F)
    (a : F) : evalMonomial K m (fun i => K.mul a (x i)) =
      asCarrier K a ^ d * asCarrier K (evalMonomial K m x) := by
  have hd := (degree_eq m.exp).symm.trans m.deg_eq
  simp only [evalMonomial, prod_eq]
  simp only [pow_eq]
  change (∏ i, (asCarrier K a * asCarrier K (x i)) ^ m.exp i) =
    asCarrier K a ^ d * ∏ i, asCarrier K (x i) ^ m.exp i
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]

theorem eval_scale (f : HomogPoly F r d) (x : Fin (r + 1) → F)
    (a : F) : evalHomog K f (fun i => K.mul a (x i)) =
      asCarrier K a ^ d * asCarrier K (evalHomog K f x) := by
  unfold evalHomog
  simp only [list_eq, monomial_scale]
  change ((allMonomials r d).map (fun m => asCarrier K (f m) *
    (asCarrier K a ^ d * asCarrier K (evalMonomial K m x)))).sum =
    asCarrier K a ^ d *
      ((allMonomials r d).map (fun m => asCarrier K (f m) * asCarrier K (evalMonomial K m x))).sum
  simp only [mul_left_comm (asCarrier K (f _)) (asCarrier K a ^ d), List.sum_map_mul_left]

def evaluation (x : Fin (r + 1) → F) : LinearFunctional K r d where
  fn f := evalHomog K f x
  map_zero := by
    simp only [evalHomog, list_eq]
    change ((allMonomials r d).map (fun m => (0 : Carrier K) * asCarrier K (evalMonomial K m x)) |>.sum) = 0
    simp
  map_add := by
    intro f g
    simp only [evalHomog, list_eq]
    change ((allMonomials r d).map (fun m => (asCarrier K (f m) + asCarrier K (g m)) * asCarrier K (evalMonomial K m x))).sum =
      ((allMonomials r d).map (fun m => asCarrier K (f m) * asCarrier K (evalMonomial K m x))).sum +
      ((allMonomials r d).map (fun m => asCarrier K (g m) * asCarrier K (evalMonomial K m x))).sum
    simp only [add_mul, List.sum_map_add]
  map_smul := by
    intro a f
    simp only [evalHomog, list_eq]
    change ((allMonomials r d).map (fun m => (asCarrier K a * asCarrier K (f m)) * asCarrier K (evalMonomial K m x))).sum =
      asCarrier K a * ((allMonomials r d).map (fun m => asCarrier K (f m) * asCarrier K (evalMonomial K m x))).sum
    simp only [mul_assoc, List.sum_map_mul_left]

theorem pairing (φ : LinearFunctional K r d)
    (B : Fin N → HomogPoly F r d) (c : Fin N → F) :
    φ.fn (polyLinComb K B c) = sumFin K (fun i => K.mul (c i) (φ.fn (B i))) := by
  induction N with
  | zero => exact φ.map_zero
  | succ N ih =>
    change φ.fn (polyAdd K (polyLinComb K (fun i => B i.castSucc) (fun i => c i.castSucc))
      (polySmul K (c (Fin.last N)) (B (Fin.last N)))) = _
    rw [φ.map_add, φ.map_smul, ih]
    rfl

theorem injective_inclusion (W : GrassmannPoint K r d N) (a b : Fin N → Carrier K)
    (h : tautInclusion K W a = tautInclusion K W b) : a = b := by
  have hz : polyLinComb K W.basis (fun i => a i - b i) = polyZero K := by
    funext m
    have ha := sum_eq K (fun i => K.mul (a i) (W.basis i m))
    have hb := sum_eq K (fun i => K.mul (b i) (W.basis i m))
    have hm : (∑ i, a i * asCarrier K (W.basis i m)) = ∑ i, b i * asCarrier K (W.basis i m) :=
      ha.symm.trans ((congrFun h m).trans hb)
    have hzsum : (∑ i, (a i - b i) * asCarrier K (W.basis i m)) = 0 := by
      simpa only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hm
    exact (sum_eq K (fun i => K.mul (a i - b i) (W.basis i m))).trans hzsum
  funext i
  exact sub_eq_zero.mp (show a i - b i = 0 from W.indep _ hz i)

theorem basis_mem (W : GrassmannPoint K r d N) (p : Fin N) :
    InSpan K W.basis (W.basis p) := by
  refine ⟨fun i => if i = p then K.one else K.zero, ?_⟩
  funext m
  have hp : asCarrier K (W.basis p m) =
      ∑ i, (if i = p then (1 : Carrier K) else 0) * asCarrier K (W.basis i m) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hp.trans (sum_eq K (fun i => K.mul (if i = p then K.one else K.zero) (W.basis i m))).symm

theorem scaling (f : HomogPoly F r d) (x : Fin (r + 1) → F) (a : F) :
    evalHomog K f (fun i => K.mul a (x i)) =
      K.mul (fpow K a d) (evalHomog K f x) :=
  (eval_scale K f x a).trans (congrArg (fun b => K.mul b (evalHomog K f x)) (pow_eq K a d).symm)

theorem inv_ne (a : Carrier K) (ha : a ≠ 0) : asCarrier K (K.inv a) ≠ 0 := by
  intro h
  have he : a * asCarrier K (K.inv a) = 1 := K.mul_inv_cancel _ ha
  rw [h, mul_zero] at he
  exact zero_ne_one he

theorem scale_zero (f : HomogPoly F r d) (x : Fin (r + 1) → F)
    (a : Carrier K) (ha : a ≠ 0) :
    evalHomog K f (fun i => K.mul a (x i)) = K.zero ↔ evalHomog K f x = K.zero := by
  rw [scaling K f x a]
  change asCarrier K (fpow K a d) * asCarrier K (evalHomog K f x) = 0 ↔
    asCarrier K (evalHomog K f x) = 0
  have hp : asCarrier K (fpow K a d) ≠ 0 :=
    fun h => pow_ne_zero d ha ((pow_eq K a d).symm.trans h)
  exact mul_eq_zero.trans (or_iff_right hp)

theorem chart_zero (x : ProjPoint K r) (W : GrassmannPoint K r d N)
    (i : Fin (r + 1)) (hi : x.coords i ≠ K.zero) :
    InUniversalSubschemeOnChart K i x W ↔ InZeroLocus K W x := by
  have hc (c : Fin N → F) : starMap K i W x.coords c = K.zero ↔
      evalHomog K (polyLinComb K W.basis c) x.coords = K.zero :=
    scale_zero K _ x.coords _ (inv_ne K (x.coords i) hi)
  constructor
  · intro h f hf
    obtain ⟨c, rfl⟩ := hf
    exact (hc c).mp (h c)
  · intro h c
    exact (hc c).mpr (h _ ⟨c, rfl⟩)

theorem cocycle (f : HomogPoly F r d) (x : Fin (r + 1) → F)
    (i j : Fin (r + 1)) (hi : x i ≠ K.zero) (hj : x j ≠ K.zero) :
    dehomogEval K j f x = K.mul (fpow K (K.mul (x i) (K.inv (x j))) d)
      (dehomogEval K i f x) ∧ fpow K (K.mul (x i) (K.inv (x j))) d ≠ K.zero := by
  let a : Carrier K := x i
  let b : Carrier K := K.inv (x j)
  let c : Carrier K := K.inv (x i)
  have ei : a * c = 1 := K.mul_inv_cancel _ hi
  have hv (k : Fin (r + 1)) : (a * b) * (c * asCarrier K (x k)) = b * asCarrier K (x k) := by
    rw [← mul_assoc, mul_right_comm a b c, ei, one_mul]
  constructor
  · have he : (fun k => K.mul (K.mul (x i) (K.inv (x j))) (K.mul (K.inv (x i)) (x k))) =
        (fun k => K.mul (K.inv (x j)) (x k)) := funext hv
    have hs := scaling K f (fun k => K.mul (K.inv (x i)) (x k)) (K.mul (x i) (K.inv (x j)))
    rw [he] at hs
    exact hs
  · intro h
    exact pow_ne_zero d (mul_ne_zero (show a ≠ 0 from hi) (inv_ne K (x j) hj))
      ((pow_eq K (a * b) d).symm.trans h)

end OMA.P_mo_492716

open OMA.P_mo_492716

theorem OMA.solution : type_of% @OMA.S_mo_492716.main := by
  constructor
  · intro F K r d N
    refine ⟨?_, ?_, cocycle K, ?_, ?_⟩
    · intro f x a
      exact scaling K f x a
    · intro f x i _
      exact scaling K f x (K.inv (x i))
    · intro W
      exact ⟨injective_inclusion K W, fun φ c => pairing K φ W.basis c⟩
    · intro W i x c
      exact pairing K (evaluation K (fun j => K.mul (K.inv (x i)) (x j))) W.basis c
  · intro F K r d N
    refine ⟨?_, ?_, ?_⟩
    · intro x W i j hi hj
      exact (chart_zero K x W i hi).trans (chart_zero K x W j hj).symm
    · intro x y W₁ W₂ i j hp hs hi hj
      rw [chart_zero K x W₁ i hi, chart_zero K y W₂ j hj]
      obtain ⟨a, ha, hxy⟩ := hp
      have he : y.coords = fun k => K.mul a (x.coords k) := funext hxy
      have hz (f : HomogPoly F r d) : evalHomog K f y.coords = K.zero ↔
          evalHomog K f x.coords = K.zero := by
        rw [he]
        exact scale_zero K f x.coords a ha
      exact ⟨fun h f hf => (hz f).mpr (h f ((hs f).mpr hf)),
        fun h f hf => (hz f).mp (h f ((hs f).mp hf))⟩
    · intro x W i hi
      refine ⟨chart_zero K x W i hi, fun h p => h _ (basis_mem K W p), ?_⟩
      intro h f hf
      obtain ⟨c, rfl⟩ := hf
      change (evaluation K x.coords).fn (polyLinComb K W.basis c) = K.zero
      rw [pairing]
      have hs : (∑ p, asCarrier K (c p) * asCarrier K (evalHomog K (W.basis p) x.coords)) = 0 := by
        simp only [h, show asCarrier K K.zero = 0 from rfl, mul_zero, Finset.sum_const_zero]
      exact (sum_eq K (fun p => K.mul (c p) (evalHomog K (W.basis p) x.coords))).trans hs
