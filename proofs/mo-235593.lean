import OMAStatements.S_mo_235593
import Mathlib.Tactic

open OMA.S_mo_235593

namespace OMA.P_mo_235593

variable {K : Type} (F : KField K)

lemma add_zero (a : K) : F.add a F.zero = a := (F.add_comm _ _).trans (F.zero_add _)
lemma mul_one (a : K) : F.mul a F.one = a := (F.mul_comm _ _).trans (F.one_mul _)
lemma add_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have e := congrArg (F.add (F.neg a)) h
  change F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) at e
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg] at e
  simpa only [F.zero_add] using e

lemma mul_zero (a : K) : F.mul a F.zero = F.zero := by
  apply add_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero]

lemma zero_mul (a : K) : F.mul F.zero a = F.zero :=
  (F.mul_comm _ _).trans (mul_zero F _)

lemma mul_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have e := congrArg (F.mul (F.inv a)) h
  change F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) (F.mul a c) at e
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha] at e
  simpa only [F.one_mul] using e

lemma gl_ext {x y : GL2Elem F} (h : x.mat = y.mat) : x = y := by
  have dist (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  have left_comm (a b c : K) : F.add a (F.add b c) = F.add b (F.add a c) := by
    rw [← F.add_assoc, F.add_comm a b, F.add_assoc]
  have assoc (a b c : Mat2 K) :
      mat2Mul F (mat2Mul F a b) c = mat2Mul F a (mat2Mul F b c) := by
    simp only [mat2Mul, dist, F.left_distrib, F.mul_assoc, F.add_assoc, F.add_comm, left_comm]
  have hi : x.invMat = y.invMat := calc
    x.invMat = mat2Mul F x.invMat (mat2One F) := by
      cases x.invMat
      simp [mat2Mul, mat2One, mul_zero, zero_mul, mul_one, add_zero, F.zero_add]
    _ = mat2Mul F x.invMat (mat2Mul F y.mat y.invMat) := by rw [y.mul_inv_eq]
    _ = mat2Mul F (mat2One F) y.invMat := by rw [← assoc, ← h, x.inv_mul_eq]
    _ = y.invMat := by
      cases y.invMat
      simp [mat2Mul, mat2One, mul_zero, zero_mul, add_zero, F.zero_add, F.one_mul]
  cases x
  cases y
  cases h
  cases hi
  rfl

def diagonal (x y : (unitGrp F).Car) : GL2Elem F :=
  ⟨⟨x.1,F.zero,F.zero,y.1⟩, ⟨F.inv x.1,F.zero,F.zero,F.inv y.1⟩,
    by simp [mat2Mul, mat2One, F.mul_inv _ x.2, F.mul_inv _ y.2, mul_zero, zero_mul, add_zero, F.zero_add],
    by simp [mat2Mul, mat2One, F.mul_comm (F.inv x.1), F.mul_comm (F.inv y.1),
      F.mul_inv _ x.2, F.mul_inv _ y.2, mul_zero, zero_mul, add_zero, F.zero_add]⟩

def intoCent (p : (prodGrp (unitGrp F) (unitGrp F)).Car) :
    (centralizerGrp (diagIncl F)).Car := ⟨diagonal F p.1 p.2, fun z => by
  apply gl_ext F
  change mat2Mul F (diagonal F p.1 p.2).mat ⟨z.1,F.zero,F.zero,F.one⟩ =
    mat2Mul F ⟨z.1,F.zero,F.zero,F.one⟩ (diagonal F p.1 p.2).mat
  simp [diagonal, mat2Mul, mul_zero, zero_mul, mul_one, F.one_mul, add_zero, F.zero_add,
    F.mul_comm p.1.1 z.1]⟩

lemma cent_entries (u : (unitGrp F).Car) (hu : u.1 ≠ F.one)
    (x : (centralizerGrp (diagIncl F)).Car) :
    x.1.mat.b = F.zero ∧ x.1.mat.c = F.zero := by
  have h := congrArg (GL2Elem.mat (F := F)) (x.2 u)
  change mat2Mul F x.1.mat ⟨u.1,F.zero,F.zero,F.one⟩ =
    mat2Mul F ⟨u.1,F.zero,F.zero,F.one⟩ x.1.mat at h
  have b := congrArg Mat2.b h
  have c := congrArg Mat2.c h
  simp only [mat2Mul, mul_zero, zero_mul, mul_one, F.one_mul, add_zero, F.zero_add] at b c
  constructor
  · by_contra hb
    exact hu (mul_cancel F hb (by rw [mul_one, F.mul_comm x.1.mat.b, ← b]))
  · by_contra hc
    exact hu (mul_cancel F hc (by rw [mul_one, c]))

def outCent (u : (unitGrp F).Car) (hu : u.1 ≠ F.one)
    (x : (centralizerGrp (diagIncl F)).Car) : (prodGrp (unitGrp F) (unitGrp F)).Car := by
  have hb := (cent_entries F u hu x).1
  have hc := (cent_entries F u hu x).2
  have a := congrArg Mat2.a x.1.mul_inv_eq
  have d := congrArg Mat2.d x.1.mul_inv_eq
  simp only [mat2Mul, mat2One, hb, hc, zero_mul, F.zero_add, add_zero] at a d
  exact (⟨x.1.mat.a, fun h => F.zero_ne_one (by rwa [h, zero_mul] at a)⟩,
    ⟨x.1.mat.d, fun h => F.zero_ne_one (by rwa [h, zero_mul] at d)⟩)

lemma into_mul (p q : (prodGrp (unitGrp F) (unitGrp F)).Car) :
    intoCent F ((prodGrp (unitGrp F) (unitGrp F)).mul p q) =
      (centralizerGrp (diagIncl F)).mul (intoCent F p) (intoCent F q) := by
  apply Subtype.ext
  apply gl_ext F
  change (diagonal F ((unitGrp F).mul p.1 q.1) ((unitGrp F).mul p.2 q.2)).mat =
    mat2Mul F (diagonal F p.1 p.2).mat (diagonal F q.1 q.2).mat
  simp [diagonal, mat2Mul, mul_zero, zero_mul, add_zero, F.zero_add, unitGrp]

def diagIso (u : (unitGrp F).Car) (hu : u.1 ≠ F.one) :
    GrpIso (centralizerGrp (diagIncl F)) (prodGrp (unitGrp F) (unitGrp F)) := by
  have left (x : (centralizerGrp (diagIncl F)).Car) : intoCent F (outCent F u hu x) = x := by
    apply Subtype.ext
    apply gl_ext F
    obtain ⟨hb,hc⟩ := cent_entries F u hu x
    change Mat2.mk x.1.mat.a F.zero F.zero x.1.mat.d = x.1.mat
    calc
      _ = Mat2.mk x.1.mat.a x.1.mat.b x.1.mat.c x.1.mat.d :=
        congrArg₂ (fun b c => Mat2.mk x.1.mat.a b c x.1.mat.d) hb.symm hc.symm
      _ = x.1.mat := by cases x.1.mat; rfl
  have right (p : (prodGrp (unitGrp F) (unitGrp F)).Car) : outCent F u hu (intoCent F p) = p :=
    Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  refine ⟨⟨outCent F u hu, fun x y => ?_⟩, ⟨intoCent F, into_mul F⟩, left, right⟩
  apply_fun intoCent F
  · rw [left, into_mul, left, left]
  · intro p q hpq
    exact (right p).symm.trans ((congrArg (outCent F u hu) hpq).trans (right q))

def trivLift (x : (gl2Grp F).Car) : (centralizerGrp (trivIncl F)).Car :=
  ⟨x, fun _ => ((gl2Grp F).mul_one x).trans ((gl2Grp F).one_mul x).symm⟩

lemma triv_nonabelian (u : (unitGrp F).Car) (hu : u.1 ≠ F.one) :
    ¬ IsAbelian (centralizerGrp (trivIncl F)) := by
  intro hab
  let M : Mat2 K := ⟨F.zero,F.one,F.one,F.zero⟩
  have hm : mat2Mul F M M = mat2One F := by
    simp [M, mat2Mul, mat2One, mul_zero, zero_mul, mul_one, F.zero_add, add_zero]
  let s : GL2Elem F := ⟨M,M,hm,hm⟩
  have h := congrArg (fun x : (centralizerGrp (trivIncl F)).Car => x.1.mat.b)
    (hab (trivLift F ((diagIncl F).fn u)) (trivLift F s))
  change (mat2Mul F ⟨u.1,F.zero,F.zero,F.one⟩ M).b =
    (mat2Mul F M ⟨u.1,F.zero,F.zero,F.one⟩).b at h
  exact hu (by simpa [M, mat2Mul, mul_zero, zero_mul, mul_one, F.zero_add, add_zero] using h)

lemma sum_add (f g : Nat → Nat) (N : Nat) :
    sumPos (fun d => f d + g d) N = sumPos f N + sumPos g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumPos, ih]; omega

lemma odd_single (n d : Nat) (hd : d % 2 = 1) : thomSingleDim n d = 0 := by
  unfold thomSingleDim bs1CohDim
  split <;> simp_all only [ite_eq_right_iff, Nat.one_ne_zero, imp_false]
  omega

lemma even_single (n m : Nat) (hm : 1 ≤ m) :
    thomSingleDim n (2 * m) = if m ≤ n then 1 else 0 := by
  unfold thomSingleDim bs1CohDim
  have h : (1 ≤ 2 * m ∧ 2 * m ≤ 2 * n) ↔ m ≤ n := by omega
  have hp : (2 * n - 2 * m) % 2 = 0 := by omega
  simp only [h, hp, if_true]

lemma single_sum (n k : Nat) : sumPos (thomSingleDim n) (2 * k) = min n k := by
  induction k with
  | zero => simp [sumPos]
  | succ k ih =>
    have he : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [he, sumPos, sumPos, ih, odd_single _ _ (by omega),
      ← he, even_single _ _ (by omega)]
    by_cases h : k + 1 ≤ n
    · rw [if_pos h, Nat.min_eq_right (show k ≤ n by omega), Nat.min_eq_right h] <;> omega
    · rw [if_neg h, Nat.min_eq_left (show n ≤ k by omega),
        Nat.min_eq_left (show n ≤ k + 1 by omega)] <;> omega

lemma rank_sum (ns : List Nat) (k : Nat) (hk : maxList ns ≤ k) :
    sumPos (thomDim ns) (2 * k) = sumList ns := by
  induction ns with
  | nil =>
    simp only [sumList]
    generalize 2 * k = N
    clear hk
    induction N <;> simp_all [sumPos, thomDim]
  | cons n ns ih =>
    change sumPos (fun d => thomSingleDim n d + thomDim ns d) (2 * k) = n + sumList ns
    change max n (maxList ns) ≤ k at hk
    rw [sum_add, single_sum, Nat.min_eq_left (le_trans (le_max_left _ _) hk),
      ih (le_trans (le_max_right _ _) hk)]

end OMA.P_mo_235593

open OMA.P_mo_235593

theorem OMA.solution : type_of% @OMA.S_mo_235593.main := by
  refine ⟨?_, ⟨?_, ⟨⟨2, by decide⟩, by decide, by decide⟩⟩, ?_⟩
  · intro H G ρ
    refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => rfl, ?_, ?_⟩
    · intro X Y f g h
      exact Subtype.ext (congrArg (fun k : (mapGpd H G).Hom ρ ρ => k.1) h)
    · intro X Y k
      exact ⟨⟨k.1, fun h => (k.2 h).symm⟩, Subtype.ext rfl⟩
    · exact fun Y => ⟨PUnit.unit, Y.2⟩
    · exact ⟨⟨⟨fun c => ⟨c.1, fun h => (c.2 h).symm⟩, fun _ _ => rfl⟩,
        ⟨fun c => ⟨c.1, fun h => (c.2 h).symm⟩, fun _ _ => rfl⟩,
        fun _ => rfl, fun _ => rfl⟩⟩
    · intro φ ψ
      exact ⟨fun ⟨g⟩ => ⟨g.1, g.2⟩, fun ⟨g,h⟩ => ⟨⟨g,h⟩⟩⟩
  · intro K F h
    obtain ⟨a, ha, ha'⟩ := h
    let e := diagIso F ⟨a,ha⟩ ha'
    have ab : IsAbelian (centralizerGrp (diagIncl F)) := by
      intro x y
      rw [← e.left_inv x, ← e.left_inv y, ← e.invHom.map_mul, ← e.invHom.map_mul]
      exact congrArg e.invHom.fn (Prod.ext (Subtype.ext (F.mul_comm _ _))
        (Subtype.ext (F.mul_comm _ _)))
    have nonab := triv_nonabelian F ⟨a,ha⟩ ha'
    refine ⟨⟨e⟩, ab, ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩,
      ⟨trivLift F, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩, nonab, ?_⟩
    rintro ⟨i⟩
    apply nonab
    intro x y
    rw [← i.right_inv x, ← i.right_inv y, ← i.toHom.map_mul, ← i.toHom.map_mul,
      ab (i.invHom.fn x) (i.invHom.fn y)]
  · refine ⟨?_, ?_, fun ns => rank_sum ns _ le_rfl, ⟨rfl, rfl, rfl, rfl, ?_⟩⟩
    · intro ns d hd
      induction ns <;> simp_all [thomDim, odd_single]
    · intro ns m hm
      induction ns <;> simp_all [thomDim, countGe, even_single]
    · intro h
      have e : (1 : Nat) = 0 := congrFun h 4
      omega
