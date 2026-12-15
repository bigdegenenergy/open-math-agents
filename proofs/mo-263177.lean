import OMAStatements.S_mo_263177
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_263177

namespace OMA.P_mo_263177

variable {R : CommRingObj} {L M N : ModObj R}

lemma cancelSelf (x : M.carrier) (h : x = M.add x x) : x = M.zero := by
  have h' := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h'
  exact h'.symm

lemma homZero (f : ModHom M N) : f.toFun M.zero = N.zero :=
  cancelSelf _ (by conv_lhs => rw [← M.zero_add M.zero, f.map_add])

lemma injOfKernel (f : ModHom M N)
    (h : ∀ x, f.toFun x = N.zero → x = M.zero) : IsInj f := by
  intro x y he
  have hz : M.add (M.neg y) x = M.zero := h _ (by
    rw [f.map_add, he, ← f.map_add, M.add_left_neg, homZero])
  have hy := congrArg (M.add y) hz
  have hn : M.add y (M.neg y) = M.zero := (M.add_comm ..).trans (M.add_left_neg y)
  rw [← M.add_assoc, hn, M.zero_add, M.add_comm y M.zero, M.zero_add] at hy
  exact hy

lemma kernelOfInj (f : ModHom M N) (h : IsInj f) {x : M.carrier}
    (hx : f.toFun x = N.zero) : x = M.zero :=
  h _ _ (hx.trans (homZero f).symm)

lemma compZero (F : OrbitFiltration R) (i q) (x : (F.H_rel i q).carrier) :
    (abDiff F (i + 1) (q + 1)).toFun ((abDiff F i q).toFun x) =
      (F.H_rel (i + 2) (q + 2)).zero := by
  simp only [abDiff, (F.exact_rel (i + 1) (q + 1)).1, homZero]

lemma exactFirst (F : OrbitFiltration R) (q) (h : IsInj (F.γ 1 (q + 1))) :
    IsExact (F.γ 0 q) (abDiff F 0 q) := by
  constructor
  · intro x
    simp only [abDiff, (F.exact_rel 0 q).1, homZero]
  · intro y hy
    exact (F.exact_rel 0 q).2 y (kernelOfInj _ h hy)

lemma exactNext (F : OrbitFiltration R) (i q) (h : IsInj (F.γ (i + 2) (q + 2)))
    (hp : IsInj (F.γ i (q + 1))) :
    IsExact (abDiff F i q) (abDiff F (i + 1) (q + 1)) := by
  refine ⟨compZero F i q, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := (F.exact_rel (i + 1) (q + 1)).2 y (kernelOfInj _ h hy)
  obtain ⟨z, hz⟩ := (F.exact_conn i q).2 x (kernelOfInj _ hp ((F.exact_pair i (q + 1)).1 x))
  exact ⟨z, by simp only [abDiff, hz, hx]⟩

lemma nextInj (F : OrbitFiltration R) (i q) (h : IsInj (F.γ i (q + 1)))
    (he : ∀ y, (abDiff F i q).toFun y = (F.H_rel (i + 1) (q + 1)).zero →
      (F.δ i q).toFun y = (F.H_pair (i + 1) (q + 1)).zero) :
    IsInj (F.γ (i + 1) (q + 1)) := by
  apply injOfKernel
  intro x hx
  obtain ⟨y, rfl⟩ := (F.exact_conn i q).2 x
    (kernelOfInj _ h ((F.exact_pair i (q + 1)).1 x))
  exact he y hx

abbrev ints : CommRingObj :=
  ⟨ℤ, 0, 1, (· + ·), (- ·), (· * ·), add_assoc, add_comm, zero_add,
    neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add⟩

abbrev cyclic (n : Nat) : ModObj ints where
  carrier := ZMod n
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul r x := (r : ZMod n) * x
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  one_smul x := by change (↑(1 : ℤ) : ZMod n) * x = x; simp
  mul_smul r s x := by change (↑(r * s) : ZMod n) * x = _; rw [Int.cast_mul, mul_assoc]
  smul_add _ _ _ := mul_add ..
  add_smul r s x := by change (↑(r + s) : ZMod n) * x = _; rw [Int.cast_add, add_mul]

def doubleFirst : ModHom (freeMod4 ints) (freeMod4 ints) where
  toFun x := (2 * x.1, x.2)
  map_add x y := by simp [freeMod4, ints, mul_add]
  map_smul r x := by simp [freeMod4, ints, mul_left_comm]

def edge : ModHom (freeMod4 ints) (cyclic 4) where
  toFun x := (↑(2 * x.1) : ZMod 4)
  map_add x y := by change (↑(2 * (x.1 + y.1)) : ZMod 4) = _; simp [cyclic, mul_add]
  map_smul r x := by
    change (↑(2 * (r * x.1)) : ZMod 4) = (r : ZMod 4) * ↑(2 * x.1)
    rw [mul_left_comm, Int.cast_mul]

def modTwo := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)

def face : ModHom (cyclic 4) (cyclic 2) :=
  ⟨modTwo, modTwo.map_add, fun r x => by
    change modTwo ((r : ZMod 4) * x) = (r : ZMod 2) * modTwo x
    rw [map_mul, map_intCast]⟩

lemma edgeExact : IsExact doubleFirst edge := by
  constructor
  · intro x
    change (↑(2 * (2 * x.1)) : ZMod 4) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨x.1, by omega⟩
  · intro y hy
    change (↑(2 * y.1) : ZMod 4) = 0 at hy
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨(z, y.2), ?_⟩
    change (2 * z, y.2) = y
    exact Prod.ext (by change 2 * z = y.1; omega) rfl

lemma faceExact : IsExact edge face := by
  constructor
  · intro x
    change modTwo (↑(2 * x.1) : ZMod 4) = 0
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨x.1, rfl⟩
  · intro y hy
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (n := 4) y
    change modTwo (a : ZMod 4) = 0 at hy
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
    obtain ⟨b, hb⟩ := hy
    exact ⟨(b, 0, 0, 0), by change (↑(2 * b) : ZMod 4) = ↑a; rw [hb]; rfl⟩

lemma intFreeRegular (y : (freeMod4 ints).carrier)
    (h : (freeMod4 ints).smul (2 : ℤ) y = (freeMod4 ints).zero) :
    y = (freeMod4 ints).zero := by
  change ℤ × ℤ × ℤ × ℤ at y
  obtain ⟨a,b,c,d⟩ := y
  change (2*a, 2*b, 2*c, 2*d) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) at h
  change (a,b,c,d) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ))
  simp only [Prod.mk.injEq] at h ⊢
  omega

end OMA.P_mo_263177

open OMA.P_mo_263177

theorem OMA.solution : type_of% @OMA.S_mo_263177.main := by
  have equivExact (R : CommRingObj) (F : OrbitFiltration R) (k : Nat) :
      ((∀ j q, j ≤ k + 1 → IsInj (F.γ j (q + j))) ↔
        (∀ q, IsInj (F.γ 0 q) ∧ IsExact (F.γ 0 q) (abDiff F 0 q) ∧
          (∀ i, i < k → IsExact (abDiff F i (q + i)) (abDiff F (i + 1) (q + i + 1))))) := by
    constructor
    · intro h q
      refine ⟨h 0 q (by omega), exactFirst F q (h 1 q (by omega)), ?_⟩
      intro i hi
      apply exactNext
      · exact h (i + 2) q (by omega)
      · rw [Nat.add_right_comm q i 1]
        exact h i (q + 1) (by omega)
    · intro h j
      induction j with
      | zero => exact fun q _ => (h q).1
      | succ j ih =>
        intro q hj
        apply nextInj F j (q + j)
        · rw [Nat.add_right_comm q j 1]
          exact ih (q + 1) (by omega)
        · intro y hy
          cases j with
          | zero =>
            obtain ⟨x, rfl⟩ := (h q).2.1.2 y hy
            exact (F.exact_rel 0 q).1 x
          | succ i =>
            obtain ⟨x, rfl⟩ := (h q).2.2 i (by omega) |>.2 y hy
            exact (F.exact_rel (i + 1) (q + i + 1)).1 _
  refine ⟨?_, equivExact, ?_⟩
  · intro R C F
    refine ⟨fun k M h S hS => h S (C.mono k S hS), compZero F, ?_, ?_, ?_⟩
    · intro i q h h' S hS
      constructor
      · intro x hx
        obtain ⟨z, rfl⟩ := (F.exact_pair i q).2 x hx
        obtain ⟨s, hs, hz⟩ := h S hS z
        exact ⟨s, hs, by rw [← (F.β i q).map_smul, hz, homZero]⟩
      · intro y
        obtain ⟨s, hs, hz⟩ := h' S hS ((F.δ i q).toFun y)
        exact ⟨s, hs, (F.exact_rel i q).2 _ (( (F.δ i q).map_smul s y).trans hz)⟩
    · intro i q h S hS y hy
      obtain ⟨z, hz⟩ := (F.exact_pair (i + 1) (q + 1)).2 _ hy
      obtain ⟨s, hs, hz'⟩ := h S hS z
      refine ⟨s, hs, (F.exact_rel i q).2 _ ?_⟩
      rw [(F.δ i q).map_smul, ← hz, ← (F.β (i + 1) (q + 1)).map_smul, hz', homZero]
    · intro k h h'
      apply (equivExact R F k).1
      intro j q hj
      apply injOfKernel
      intro x hx
      obtain ⟨z, rfl⟩ := (F.exact_pair j (q + j)).2 x hx
      exact h' j q hj _ _ (h j q hj) z
  · intro K
    let I : ModHom (freeMod4 ints) (freeMod4 ints) := ⟨id, by intros; rfl, by intros; rfl⟩
    refine ⟨ints, (2 : ℤ), (2 : ℤ), freeMod4 ints, freeMod4 ints, cyclic 4, cyclic 2, I, I,
      doubleFirst, edge, face, fun _ => rfl, fun _ => rfl, ?_, edgeExact, faceExact,
      ZMod.castHom_surjective (show 2 ∣ 4 by decide), intFreeRegular, intFreeRegular, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      change ℤ × ℤ × ℤ × ℤ at x y
      change (2 * x.1, x.2) = (2 * y.1, y.2) at h
      have hh := congrArg Prod.fst h
      change 2 * x.1 = 2 * y.1 at hh
      have ht := congrArg Prod.snd h
      exact Prod.ext (by omega) ht
    · intro y
      change (4 : ZMod 4) * y = 0
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
    · exact ⟨(1 : ZMod 4), by decide +kernel⟩
    · exact ⟨(1 : ZMod 4), by decide +kernel⟩
    · exact ⟨(1 : ZMod 2), by decide +kernel⟩
    · intro y
      change (2 : ZMod 2) * y = 0
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro y
      change (2 : ZMod 2) * y = 0
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
