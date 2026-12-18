import OMAStatements.S_mo_85469
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_85469

namespace OMA.P_mo_85469

theorem dotAdd {d} (u w v : Fin d → Int) :
    dot (addVec u w) v = dot u v + dot w v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    have step := ih (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold addVec at step
    simp only [dot, addVec]
    rw [step]
    ring

theorem dotScale {d} (k : Int) (u v : Fin d → Int) :
    dot (smulVec k u) v = k * dot u v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    have step := ih (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold smulVec at step
    simp only [dot, smulVec]
    rw [step]
    ring

theorem dotNeg {d} (u v : Fin d → Int) : dot (negVec u) v = -dot u v := by
  have h : negVec u = smulVec (-1) u := by funext i; simp [negVec, smulVec]
  rw [h, dotScale, neg_one_mul]

theorem dotNegRight {d} (u v : Fin d → Int) : dot u (negVec v) = -dot u v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    have step := ih (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold negVec at step
    simp only [dot, negVec]
    rw [step]
    ring

theorem foldMax {α : Type} (f : α → Nat) (V : List α) (a : Nat) :
    V.foldl (fun n v => max n (f v)) a =
      max a (V.foldl (fun n v => max n (f v)) 0) := by
  induction V generalizing a with
  | nil => simp
  | cons v V ih => simp only [List.foldl_cons, zero_max]; rw [ih (max a _), ih (f v), max_assoc]

theorem normCons {d} (v : Fin d → Int) (V) (u : Fin d → Int) :
    thurstonNorm (v :: V) u = max (dot u v).natAbs (thurstonNorm V u) := by
  unfold thurstonNorm
  simp only [List.foldl_cons, zero_max]
  exact foldMax _ _ _

theorem normLe {d} (V) (u : Fin d → Int) (n : Nat) :
    thurstonNorm V u ≤ n ↔ ∀ v ∈ V, (dot u v).natAbs ≤ n := by
  induction V with
  | nil => simp [thurstonNorm]
  | cons v V ih => simp [normCons, max_le_iff, ih, List.forall_mem_cons]

theorem pointLe {d} (V) (u v : Fin d → Int) (hv : v ∈ V) :
    (dot u v).natAbs ≤ thurstonNorm V u := (normLe V u _).mp le_rfl v hv

theorem faceValue {d} (V) (v u : Fin d → Int)
    (symm : ∀ w ∈ V, negVec w ∈ V) (hv : v ∈ V) (hu : FaceCone V v u) :
    0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v := by
  have h := hu _ (symm v hv)
  rw [dotNegRight] at h
  have hn : 0 ≤ dot u v := by omega
  refine ⟨hn, ?_⟩
  have hb : thurstonNorm V u ≤ (dot u v).natAbs := by
    apply (normLe V u _).mpr
    intro w hw
    have hp := hu w hw
    have hm := hu _ (symm w hw)
    rw [dotNegRight] at hm
    exact_mod_cast (show ((dot u w).natAbs : Int) ≤ ((dot u v).natAbs : Int) by
      rw [Int.natCast_natAbs, Int.natAbs_of_nonneg hn]
      exact abs_le.mpr ⟨by omega, hp⟩)
  rw [le_antisymm hb (pointLe V u v hv), Int.natAbs_of_nonneg hn]

theorem dotTwo (u : Fin 2 → Int) (a b : Int) :
    dot u (vec2 a b) = u ⟨1, by decide⟩ * b + u ⟨0, by decide⟩ * a := by simp [dot, vec2]

theorem vecDiff {a b c e : Int} (h : a ≠ c ∨ b ≠ e) :
    vec2 a b ≠ vec2 c e := by
  intro he
  have h0 : a = c := congrFun he 0
  have h1 : b = e := congrFun he 1
  simp [h0, h1] at h

theorem absCastCases (x : Int) :
    (x.natAbs : Int) = x ∨ (x.natAbs : Int) = -x := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 x with h | h
  · exact Or.inl (abs_of_nonneg h)
  · exact Or.inr (abs_of_nonpos h)

end OMA.P_mo_85469

open OMA.P_mo_85469

theorem OMA.solution : type_of% @OMA.S_mo_85469.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g b; unfold chiMinus; omega
  · intro d V u w k
    refine ⟨?_, ?_, ?_⟩
    · induction V with
      | nil => rfl
      | cons v V ih => simp only [normCons, dotNeg, Int.natAbs_neg, ih]
    · induction V with
      | nil => simp [thurstonNorm]
      | cons v V ih => simp only [normCons, dotScale, Int.natAbs_mul, ih, mul_max]
    · apply (normLe V _ _).mpr
      intro v hv
      rw [dotAdd]
      exact (Int.natAbs_add_le _ _).trans
        (Nat.add_le_add (pointLe V u v hv) (pointLe V w v hv))
  · intro d V v symm hv
    refine ⟨fun u hu => faceValue V v u symm hv hu, ?_, ?_⟩
    · intro u w hu hw
      have hs : FaceCone V v (addVec u w) := by
        intro z hz
        simpa only [dotAdd] using add_le_add (hu z hz) (hw z hz)
      refine ⟨hs, ?_⟩
      have h := (faceValue V v _ symm hv hs).2
      rw [dotAdd, ← (faceValue V v u symm hv hu).2, ← (faceValue V v w symm hv hw).2] at h
      exact_mod_cast h
    · intro k u hk hu z hz
      simpa only [dotScale] using mul_le_mul_of_nonneg_left (hu z hz) hk
  · intro d V v u w hu
    refine ⟨thurstonNorm V w + (dot w v).natAbs + 1, ?_⟩
    intro m hm z hz hne
    have hd : 1 ≤ dot u v - dot u z := by have := hu z hz hne; omega
    have hp := mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ m by omega)
    have hb := pointLe V w z hz
    have h1 : dot w z ≤ ((dot w z).natAbs : Int) := Int.le_natAbs
    have h2 : -dot w v ≤ ((-dot w v).natAbs : Int) := Int.le_natAbs
    rw [Int.natAbs_neg] at h2
    simp only [dotAdd, dotScale]
    rw [mul_one, mul_sub] at hp
    omega
  · intro u
    refine ⟨?_, ?_⟩
    · simp only [whiteheadVerts, normCons, dotTwo, mul_one, mul_neg_one]
      simp only [thurstonNorm, List.foldl_nil, max_zero]
      let a := u ⟨0, by decide⟩
      let b := u ⟨1, by decide⟩
      change max (b + a).natAbs (max (-b + a).natAbs (max (b + -a).natAbs (-b + -a).natAbs)) =
        a.natAbs + b.natAbs
      rw [show b + -a = -(-b + a) by ring, show -b + -a = -(b + a) by ring]
      simp only [Int.natAbs_neg, max_left_comm, max_self]
      rcases absCastCases a with ha | ha <;> rcases absCastCases b with hb | hb <;>
        rcases absCastCases (b + a) with hc | hc <;>
        rcases absCastCases (-b + a) with he | he <;> omega
    · constructor
      · intro h
        have h1 := h (vec2 (-1) 1) (by simp [whiteheadVerts]) (vecDiff (Or.inl (by decide)))
        have h2 := h (vec2 1 (-1)) (by simp [whiteheadVerts]) (vecDiff (Or.inr (by decide)))
        simp only [dotTwo, mul_one, mul_neg_one] at h1 h2
        exact ⟨by omega, by omega⟩
      · rintro ⟨h0, h1⟩ z hz hne
        simp only [whiteheadVerts, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        all_goals simp only [dotTwo, mul_one, mul_neg_one]; omega
