import OMAStatements.S_mo_165521

open OMA.S_mo_165521

namespace OMA.P_mo_165521

theorem trivial_middle {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (h : Exact f g) (ha : IsTrivial A) (hc : IsTrivial C) : IsTrivial B := by
  intro b
  obtain ⟨a, rfl⟩ := (h b).mp (hc (g.toFun b))
  rw [ha a, f.map_zero]

theorem sum_vanishes (S : UnboundedProjectiveComplementSystem) (q0 q : Nat)
    (h : LineBundleVanishingFrom S q0) (hq : q0 ≤ q) (ls : List S.LineX) :
    IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (ls.map S.ofLineX)))) := by
  induction ls with
  | nil =>
    change IsTrivial (S.H q (S.res S.zeroX))
    rw [S.res_zero]
    exact S.H_zero q
  | cons l ls ih =>
    change IsTrivial (S.H q (S.res (S.oplusX (S.ofLineX l)
      (directSum S.zeroX S.oplusX (ls.map S.ofLineX)))))
    rw [S.res_oplus]
    obtain ⟨i, p, δ, hex, _⟩ := S.les (S.biproduct_exactU _ _)
    exact trivial_middle (hex q) (h q hq l) ih

theorem shift (S : UnboundedProjectiveComplementSystem) (q0 q : Nat)
    (h : LineBundleVanishingFrom S q0) (hq : q0 ≤ q) (F : S.ShU) :
    ∃ (K : S.ShU) (φ : AbHom (S.H q F) (S.H (q + 1) K)), IsIso φ := by
  obtain ⟨F', rfl⟩ := S.extend F
  obtain ⟨ls, K, hs⟩ := S.serre_gen F'
  obtain ⟨i, p, δ, _, hp, hd⟩ := S.les (S.res_exact _ _ _ hs)
  refine ⟨S.res K, δ q, ?_, ?_⟩
  · intro x y hxy
    let A := S.H q (S.res F')
    have hz : (δ q).toFun (A.add x (A.neg y)) = (S.H (q + 1) (S.res K)).zero := by
      rw [(δ q).map_add, hxy, ← (δ q).map_add, A.add_neg_cancel, (δ q).map_zero]
    obtain ⟨a, ha⟩ := (hp q _).mp hz
    rw [sum_vanishes S q0 q h hq ls a, (p q).map_zero] at ha
    calc
      x = A.add (A.add x (A.neg y)) y := by
        rw [A.add_assoc, A.add_comm (A.neg y) y, A.add_neg_cancel, A.add_zero]
      _ = y := by rw [← ha, A.zero_add]
  · intro y
    exact (hd q y).mp (sum_vanishes S q0 (q + 1) h
      (Nat.le_trans hq (Nat.le_succ q)) ls ((i (q + 1)).toFun y))

def zeroHom (A B : AbGroup) : AbHom A B :=
  ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add B.zero).symm⟩

def idHom (A : AbGroup) : AbHom A A :=
  ⟨id, rfl, fun _ _ => rfl⟩

theorem exact_zero_id (A B : AbGroup) : Exact (zeroHom A B) (idHom B) := by
  intro b
  change b = B.zero ↔ ∃ a : A.carrier, B.zero = b
  exact ⟨fun h => ⟨A.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem exact_id_zero (A B : AbGroup) : Exact (idHom A) (zeroHom A B) := by
  intro a
  exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

theorem exact_zero_zero (A B C : AbGroup) (hb : IsTrivial B) :
    Exact (zeroHom A B) (zeroHom B C) := by
  intro b
  exact ⟨fun _ => ⟨A.zero, (hb b).symm⟩, fun _ => rfl⟩

def bitGroup : AbGroup where
  carrier := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_neg_cancel := by intro a; cases a <;> rfl

def trivialGroup : AbGroup :=
  ⟨Unit, (), fun _ _ => (), fun _ => (), by intros; rfl,
    by intro a; cases a; rfl, by intro a; cases a; rfl, by intros; rfl, by intros; rfl⟩

def bitH : Bool → AbGroup
  | false => trivialGroup
  | true => bitGroup

theorem bitH_zero : IsTrivial (bitH false) := by
  intro x
  cases x
  rfl

theorem bit_les {k e f : Bool} (h : e = Bool.xor k f) :
    ∃ (i : Nat → AbHom (bitH k) (bitH e)) (p : Nat → AbHom (bitH e) (bitH f))
      (δ : Nat → AbHom (bitH f) (bitH k)),
      (∀ q : Nat, Exact (i q) (p q)) ∧ (∀ q : Nat, Exact (p q) (δ q)) ∧
        (∀ q : Nat, Exact (δ q) (i (q + 1))) := by
  subst e
  cases k <;> cases f
  · exact ⟨fun _ => idHom _, fun _ => zeroHom _ _, fun _ => zeroHom _ _,
      fun _ => exact_id_zero _ _, fun _ => exact_zero_zero _ _ _ bitH_zero,
      fun _ => exact_zero_id _ _⟩
  · exact ⟨fun _ => zeroHom _ _, fun _ => idHom _, fun _ => zeroHom _ _,
      fun _ => exact_zero_id _ _, fun _ => exact_id_zero _ _,
      fun _ => exact_zero_zero _ _ _ bitH_zero⟩
  · exact ⟨fun _ => idHom _, fun _ => zeroHom _ _, fun _ => zeroHom _ _,
      fun _ => exact_id_zero _ _, fun _ => exact_zero_zero _ _ _ bitH_zero,
      fun _ => exact_zero_id _ _⟩
  · exact ⟨fun _ => zeroHom _ _, fun _ => zeroHom _ _, fun _ => idHom _,
      fun _ => exact_zero_zero _ _ _ bitH_zero, fun _ => exact_zero_id _ _,
      fun _ => exact_id_zero _ _⟩

def bitSystem : UnboundedProjectiveComplementSystem where
  ShX := Bool
  ShU := Bool
  LineX := Unit
  ofLineX := fun _ => false
  zeroX := false
  oplusX := Bool.xor
  ShortExactX := fun k e f => e = Bool.xor k f
  zeroU := false
  oplusU := Bool.xor
  ShortExactU := fun k e f => e = Bool.xor k f
  res := id
  res_zero := rfl
  res_oplus := fun _ _ => rfl
  res_exact := fun _ _ _ h => h
  extend := fun f => ⟨f, rfl⟩
  serre_gen := by
    intro f
    cases f
    · exact ⟨[], false, rfl⟩
    · exact ⟨[], true, rfl⟩
  biproduct_exactU := fun _ _ => rfl
  H := fun _ => bitH
  H_zero := fun _ => bitH_zero
  les := bit_les

end OMA.P_mo_165521

open OMA.P_mo_165521

theorem OMA.solution : type_of% @OMA.S_mo_165521.main := by
  refine ⟨?_, fun S h q hq F => shift S 1 q h hq F, ?_⟩
  · intro S hdim q0 h
    obtain ⟨d, hd⟩ := hdim
    have step (n q : Nat) (hq : q0 ≤ q) (hb : d < q + n) (F : S.ShU) :
        IsTrivial (S.H q F) := by
      induction n generalizing q F with
      | zero => exact hd q (by simpa using hb) F
      | succ n ih =>
        obtain ⟨K, φ, hφ, _⟩ := shift S q0 q h hq F
        have hz := ih (q + 1) (Nat.le_trans hq (Nat.le_succ q)) (by omega) K
        intro x
        apply hφ
        rw [φ.map_zero]
        exact hz (φ.toFun x)
    exact fun q hq F => step (d + 1) q hq (by omega) F
  · refine ⟨bitSystem, fun _ _ _ => bitH_zero, true, ?_⟩
    intro q hq h
    have hn : (true : Bool) = false := h true
    cases hn
