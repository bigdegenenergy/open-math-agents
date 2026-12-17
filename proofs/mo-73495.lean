import OMAStatements.S_mo_73495
import Mathlib

open OMA.S_mo_73495

namespace OMA.P_mo_73495

theorem dirEquiv_of_eqvGen {P : DirPoset} (D : DirSys P) {p q : Σ i, D.G i}
    (h : Relation.EqvGen (DirEquiv D) p q) : DirEquiv D p q := by
  induction h with
  | rel x y h => exact h
  | refl x => exact ⟨x.1, P.le_refl _, P.le_refl _, rfl⟩
  | symm x y _ ih =>
    obtain ⟨k, h1, h2, e⟩ := ih
    exact ⟨k, h2, h1, e.symm⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨k1, a1, b1, e1⟩ := ih1
    obtain ⟨k2, a2, b2, e2⟩ := ih2
    obtain ⟨k, c1, c2⟩ := P.directed k1 k2
    refine ⟨k, P.le_trans a1 c1, P.le_trans b2 c2, ?_⟩
    rw [← D.map_trans a1 c1, ← D.map_trans b2 c2, e1, ← e2, D.map_trans, D.map_trans]

theorem quot_eq_iff {P : DirPoset} (D : DirSys P) (p q : Σ i, D.G i) :
    (Quot.mk (DirEquiv D) p = Quot.mk (DirEquiv D) q) ↔ DirEquiv D p q :=
  ⟨fun h => dirEquiv_of_eqvGen D (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem dmap_zero {P : DirPoset} (D : DirSys P) {i j : P.I} (h : P.le i j) :
    D.map h (letI := D.inst i; (0 : D.G i)) = (letI := D.inst j; (0 : D.G j)) :=
  D.map_zero h

theorem colim_exact {P : DirPoset} {D1 D2 D3 : DirSys P}
    (f : DirSysHom D1 D2) (g : DirSysHom D2 D3)
    (hex : ∀ k, ∀ y : D2.G k,
      g.hom k y = (letI := D3.inst k; (0 : D3.G k)) ↔ ∃ x, f.hom k x = y) :
    IsDirColimExactAt f g := by
  intro y
  induction y using Quot.ind with
  | mk p =>
  obtain ⟨i, y⟩ := p
  show Quot.mk (DirEquiv D3) ⟨i, g.hom i y⟩
      = Quot.mk (DirEquiv D3) ⟨P.base, (letI := D3.inst P.base; (0 : D3.G P.base))⟩ ↔ _
  rw [quot_eq_iff]
  constructor
  · rintro ⟨k, h1, h2, e⟩
    have e' : g.hom k (D2.map h1 y) = (letI := D3.inst k; (0 : D3.G k)) := by
      rw [← g.comm h1 y]
      exact e.trans (dmap_zero D3 h2)
    obtain ⟨x, hx⟩ := (hex k _).1 e'
    refine ⟨Quot.mk _ ⟨k, x⟩, ?_⟩
    show Quot.mk (DirEquiv D2) ⟨k, f.hom k x⟩ = Quot.mk (DirEquiv D2) ⟨i, y⟩
    rw [quot_eq_iff]
    refine ⟨k, P.le_refl k, h1, ?_⟩
    show D2.map (P.le_refl k) (f.hom k x) = D2.map h1 y
    rw [D2.map_refl, hx]
  · rintro ⟨x, hx⟩
    induction x using Quot.ind with
    | mk q =>
    obtain ⟨j, x⟩ := q
    have hx' : Quot.mk (DirEquiv D2) ⟨j, f.hom j x⟩ = Quot.mk (DirEquiv D2) ⟨i, y⟩ := hx
    rw [quot_eq_iff] at hx'
    obtain ⟨k, h1, h2, e⟩ := hx'
    have e2 : D2.map h2 y = f.hom k (D1.map h1 x) := by
      rw [← e]; exact f.comm h1 x
    have gz : g.hom k (D2.map h2 y) = (letI := D3.inst k; (0 : D3.G k)) :=
      (hex k _).2 ⟨_, e2.symm⟩
    obtain ⟨m, hm1, hm2⟩ := P.directed k P.base
    refine ⟨m, P.le_trans h2 hm1, hm2, ?_⟩
    show D3.map (P.le_trans h2 hm1) (g.hom i y) = D3.map hm2 _
    rw [dmap_zero D3 hm2, ← D3.map_trans h2 hm1, g.comm h2 y, gz]
    exact dmap_zero D3 hm1

def g4 : Nat → Nat
  | 0 => 0
  | n + 1 => g4 n + 4 ^ n

theorem g4_spec (n : Nat) : 3 * g4 n + 1 = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [g4, pow_succ]; omega

theorem twoPowInt_eq (n : Nat) : twoPowInt n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [twoPowInt, ih, pow_succ]; ring

theorem modTwoPow_cast (n : Nat) (b : Int) :
    ((modTwoPow n b).val : Int) = b % (2 ^ n : Int) := by
  have hpos : (0 : Int) < (2 ^ n : Int) := by positivity
  have h0 : 0 ≤ b % (2 ^ n : Int) := Int.emod_nonneg b (ne_of_gt hpos)
  show (((b % ((2 ^ n : Nat) : Int)).toNat : Nat) : Int) = _
  push_cast
  exact Int.toNat_of_nonneg h0

end OMA.P_mo_73495

open OMA.P_mo_73495

theorem OMA.solution : type_of% @OMA.S_mo_73495.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A0 B0 C0 A1 B1 C1 A2 _ _ _ _ _ _ _ i0 p0 d0 i1 p1 d1 β βinv h1 h2 h3 e1 e2 e3 e4 e5
    refine ⟨?_, e1, e2, e3, e4, ?_⟩
    · intro y
      have := h3 (βinv.toFun y)
      rw [h1] at this
      rw [this]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        show β.toFun (d1.toFun x) = y
        rw [hx, h1]
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hx' : β.toFun (d1.toFun x) = y := hx
        rw [← hx', h2]
    · intro y
      rw [← e5 y]
      show β.toFun (d1.toFun y) = 0 ↔ d1.toFun y = 0
      constructor
      · intro h
        have := congrArg βinv.toFun h
        rw [h2, βinv.map_zero] at this
        exact this
      · intro h
        rw [h, β.map_zero]
  · intro P A0 B0 C0 A1 B1 C1 i0 p0 d0 i1 p1 d1 h
    exact ⟨colim_exact d1 i0 (fun k => (h k).1), colim_exact i0 p0 (fun k => (h k).2.1),
      colim_exact p0 d0 (fun k => (h k).2.2.1), colim_exact d0 i1 (fun k => (h k).2.2.2.1),
      colim_exact i1 p1 (fun k => (h k).2.2.2.2.1), colim_exact p1 d1 (fun k => (h k).2.2.2.2.2)⟩
  · intro A B C f g hinj hex
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      funext n
      exact hinj n _ _ (congrArg (fun z => z.1 n) hxy)
    · intro y
      constructor
      · intro hy
        have hz : ∀ n, ∃ x, f.hom n x = y.1 n := fun n =>
          (hex n (y.1 n)).1 (congrArg (fun z => z.1 n) hy)
        choose x hx using hz
        refine ⟨⟨x, fun n => ?_⟩, ?_⟩
        · apply hinj n
          rw [← f.comm n, hx, hx, y.2 n]
        · apply Subtype.ext
          funext n
          exact hx n
      · rintro ⟨x, rfl⟩
        apply Subtype.ext
        funext n
        exact (hex n _).2 ⟨_, rfl⟩
    · intro gs ts z
      have step : ∀ n (y : B.G n), g.hom n y = z.1 n →
          ∃ y' : B.G (n + 1), g.hom (n + 1) y' = z.1 (n + 1) ∧ B.t n y' = y := by
        intro n y hy
        letI := A.inst n
        letI := B.inst n
        letI := C.inst n
        letI := A.inst (n + 1)
        letI := B.inst (n + 1)
        letI := C.inst (n + 1)
        obtain ⟨y', hy'⟩ := gs (n + 1) (z.1 (n + 1))
        have hgt : g.hom n (B.t n y') = z.1 n := by
          rw [← g.comm n, hy', z.2 n]
        have hd : g.hom n (y - B.t n y') = 0 := by
          have := g.hom_add n (y - B.t n y') (B.t n y')
          simp only [sub_add_cancel] at this
          rw [hy, hgt] at this
          exact add_right_cancel (this.symm.trans (zero_add _).symm)
        obtain ⟨a, ha⟩ := (hex n _).1 hd
        obtain ⟨a', ha'⟩ := ts n a
        refine ⟨y' + f.hom (n + 1) a', ?_, ?_⟩
        · have h0 : g.hom (n + 1) (f.hom (n + 1) a') = 0 := (hex (n + 1) _).2 ⟨a', rfl⟩
          have := g.hom_add (n + 1) y' (f.hom (n + 1) a')
          simp only at this
          rw [this, h0, hy', add_zero]
        · have := B.t_add n y' (f.hom (n + 1) a')
          simp only at this
          rw [this, f.comm n, ha', ha]
          abel
      choose st hst1 hst2 using step
      obtain ⟨y0, hy0⟩ := gs 0 (z.1 0)
      let s : ∀ n, {y : B.G n // g.hom n y = z.1 n} := fun n =>
        @Nat.rec (fun n => {y : B.G n // g.hom n y = z.1 n}) ⟨y0, hy0⟩
          (fun n p => ⟨st n p.1 p.2, hst1 n p.1 p.2⟩) n
      refine ⟨⟨fun n => (s n).1, fun n => ?_⟩, ?_⟩
      · exact hst2 n (s n).1 (s n).2
      · apply Subtype.ext
        funext n
        exact (s n).2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n a1 a2 h
      rw [twoPowInt_eq] at h
      exact Int.eq_of_mul_eq_mul_left (pow_ne_zero n (by norm_num)) h
    · intro n b
      rw [twoPowInt_eq]
      have hc := modTwoPow_cast n b
      constructor
      · intro h
        rw [h] at hc
        have : (2 ^ n : Int) ∣ b := Int.dvd_of_emod_eq_zero (by simpa using hc.symm)
        obtain ⟨a, ha⟩ := this
        exact ⟨a, ha.symm⟩
      · rintro ⟨a, rfl⟩
        rw [Int.mul_emod_right] at hc
        exact_mod_cast hc
    · intro n c
      refine ⟨(c.val : Int), Fin.ext ?_⟩
      have hc := modTwoPow_cast n (c.val : Int)
      have hlt : (c.val : Int) < 2 ^ n := by exact_mod_cast c.isLt
      rw [Int.emod_eq_of_lt (by positivity) hlt] at hc
      exact_mod_cast hc
    · intro n a
      rw [twoPowInt_eq, twoPowInt_eq, pow_succ]; ring
    · intro n b
      apply Fin.ext
      have h1 := modTwoPow_cast (n + 1) b
      have h2 := modTwoPow_cast n b
      show (modTwoPow (n + 1) b).val % 2 ^ n = (modTwoPow n b).val
      have : (((modTwoPow (n + 1) b).val % 2 ^ n : Nat) : Int) = ((modTwoPow n b).val : Int) := by
        push_cast
        rw [h1, h2, Int.emod_emod_of_dvd]
        exact pow_dvd_pow 2 (Nat.le_succ n)
      exact_mod_cast this
    · refine ⟨fun n => ⟨g4 n % 2 ^ n, Nat.mod_lt _ (by positivity)⟩, ?_, ?_⟩
      · intro n
        apply Fin.ext
        show g4 (n + 1) % 2 ^ (n + 1) % 2 ^ n = g4 n % 2 ^ n
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ n))]
        show (g4 n + 4 ^ n) % 2 ^ n = g4 n % 2 ^ n
        have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        rw [this, Nat.add_mul_mod_self_left]
      · rintro ⟨b, hb⟩
        have key : ∀ n, (2 ^ n : Int) ∣ 3 * b + 1 := by
          intro n
          have h := congrArg (fun c : Fin (2 ^ n) => (c.val : Int)) (hb n)
          simp only at h
          rw [modTwoPow_cast] at h
          push_cast at h
          -- h : b % 2^n = (g4 n : Int) % 2^n
          have hs : ((3 * g4 n + 1 : Nat) : Int) = (2 ^ n : Int) * 2 ^ n := by
            rw [g4_spec]; push_cast; rw [← mul_pow]; norm_num
          push_cast at hs
          have hm : (2 ^ n : Int) ∣ b - (g4 n : Int) := Int.ModEq.dvd h.symm
          have : 3 * b + 1 = 3 * (b - (g4 n : Int)) + 2 ^ n * 2 ^ n := by
            rw [← hs]; ring
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_right hm 3) (dvd_mul_right _ _)
        have hk := key (3 * b + 1).natAbs
        have h0 : 3 * b + 1 = 0 := by
          apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hk
          rw [Int.natAbs_pow]
          exact Nat.lt_two_pow_self
        omega
