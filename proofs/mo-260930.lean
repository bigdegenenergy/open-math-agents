import OMAStatements.S_mo_260930
import Mathlib.Data.Int.Cast.Lemmas

open OMA.S_mo_260930

namespace OMA.P_mo_260930

theorem integral_of_one {C R : Type} [AddCommGroup C] [Ring R]
    (U : UniversalCycleSystem C R) (h : HasMultipleUniversalZeroCycle U 1) :
    HasIntegralUniversalZeroCycle U := by
  obtain ⟨_, z, hz⟩ := h
  exact ⟨z, by simpa only [IsUniversalZeroCycle, Nat.cast_one] using hz⟩

theorem realizes_gcd {C R : Type} [AddCommGroup C] [Ring R]
    (U : UniversalCycleSystem C R) (m n : ℕ) (x y : C)
    (hx : U.albaneseAction x = (m : R)) (hy : U.albaneseAction y = (n : R)) :
    ∃ z : C, U.albaneseAction z = (m.gcd n : R) := by
  refine ⟨Nat.gcdA m n • x + Nat.gcdB m n • y, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hx, hy, zsmul_eq_mul', zsmul_eq_mul']
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    (congrArg (fun k : ℤ => (k : R)) (Nat.gcd_eq_gcd_ab m n)).symm

theorem realizes_list_gcd {C R : Type} [AddCommGroup C] [Ring R]
    (U : UniversalCycleSystem C R) (ns : List ℕ)
    (h : ∀ n ∈ ns, HasMultipleUniversalZeroCycle U n) :
    ∃ z : C, U.albaneseAction z = (listGcd ns : R) := by
  induction ns with
  | nil =>
    exact ⟨0, by simp [listGcd]⟩
  | cons n ns ih =>
    obtain ⟨_, x, hx⟩ := h n (List.mem_cons_self)
    obtain ⟨y, hy⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact realizes_gcd U n (listGcd ns) x y hx hy

theorem divisibility {C R : Type} [AddCommGroup C] [Ring R]
    (U : UniversalCycleSystem C R) (deg : R →+ ℤ) (hdeg : deg 1 = 1)
    (d : ℕ) (hd : 1 < d) (h : ∀ z : C, (d : ℤ) ∣ deg (U.albaneseAction z)) :
    ¬ HasIntegralUniversalZeroCycle U ∧
      (∀ N : ℕ, HasMultipleUniversalZeroCycle U N → d ∣ N) := by
  constructor
  · rintro ⟨z, hz⟩
    change U.albaneseAction z = 1 at hz
    have hzDvd := h z
    rw [hz, hdeg] at hzDvd
    have hdOne : d ∣ 1 := Int.natCast_dvd_natCast.mp hzDvd
    exact (Nat.ne_of_gt hd) (Nat.dvd_one.mp hdOne)
  · rintro n ⟨_, z, hz⟩
    have hzDvd := h z
    rw [hz, map_natCast' deg hdeg] at hzDvd
    exact Int.natCast_dvd_natCast.mp hzDvd

def coprimeSystem : UniversalCycleSystem (ℤ × ℤ) ℤ where
  albaneseAction :=
    { toFun := fun p => 2 * p.1 + 3 * p.2
      map_zero' := by decide
      map_add' := by
        intro p q
        change 2 * (p.1 + q.1) + 3 * (p.2 + q.2) =
          (2 * p.1 + 3 * p.2) + (2 * q.1 + 3 * q.2)
        simp only [mul_add]
        ac_rfl }
  nonTrivial := by decide

def evenSystem : UniversalCycleSystem ℤ ℤ where
  albaneseAction :=
    { toFun := fun z => 2 * z
      map_zero' := by decide
      map_add' := fun x y => mul_add 2 x y }
  nonTrivial := by decide

end OMA.P_mo_260930

open OMA.P_mo_260930

theorem OMA.solution : type_of% @OMA.S_mo_260930.main := by
  refine ⟨?_, ?_, ?_, (fun _ _ _ _ => divisibility), ?_⟩
  · rintro C S J A _ _ _ _ P ⟨z, hz⟩
    change P.uC.albaneseAction z = 1 at hz
    have heq := P.compat z
    rw [hz, P.endMap_one] at heq
    have hm : HasMultipleUniversalZeroCycle P.uS P.indexN :=
      ⟨P.indexN_pos, P.pullPush z, heq⟩
    exact ⟨hm, fun h => integral_of_one P.uS (h ▸ hm)⟩
  · intro C R _ _ U
    constructor
    · rintro m n ⟨hm, x, hx⟩ ⟨_, y, hy⟩
      have hg : HasMultipleUniversalZeroCycle U (m.gcd n) :=
        ⟨Nat.gcd_pos_of_pos_left n hm, realizes_gcd U m n x y hx hy⟩
      exact ⟨hg, fun h => integral_of_one U (h.gcd_eq_one ▸ hg)⟩
    · intro ns h hg
      obtain ⟨z, hz⟩ := realizes_list_gcd U ns h
      exact ⟨z, by simpa only [IsUniversalZeroCycle, hg, Nat.cast_one] using hz⟩
  · intro C D R S _ _ _ _ U V f φ h
    constructor
    · rintro ⟨z, hz⟩
      change U.albaneseAction z = 1 at hz
      exact ⟨f z, by rw [IsUniversalZeroCycle, h, hz, map_one]⟩
    · rintro n ⟨hn, z, hz⟩
      exact ⟨hn, f z, by rw [h, hz, map_natCast]⟩
  · constructor
    · exact ⟨coprimeSystem, ⟨by decide, (1, 0), by decide⟩,
        ⟨by decide, (0, 1), by decide⟩, ⟨(-1, 1), by unfold IsUniversalZeroCycle; decide⟩⟩
    · exact ⟨evenSystem, ⟨by decide, 1, by decide⟩,
        divisibility evenSystem (AddMonoidHom.id ℤ) rfl 2 (by decide)
          (fun z => ⟨z, rfl⟩)⟩
