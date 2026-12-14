import OMAStatements.S_mo_483928
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_483928

namespace OMA.P_mo_483928

lemma homZero {M N : AbGroup} (f : AbHom M N) : f.toFun M.zero = N.zero := by
  have h : f.toFun M.zero = N.add (f.toFun M.zero) (f.toFun M.zero) := by
    simpa only [M.zero_add] using f.map_add M.zero M.zero
  calc
    f.toFun M.zero = N.add N.zero (f.toFun M.zero) := (N.zero_add _).symm
    _ = N.add (N.neg (f.toFun M.zero)) (N.add (f.toFun M.zero) (f.toFun M.zero)) := by
      rw [← N.add_assoc, N.add_left_neg]
    _ = N.zero := by rw [← h, N.add_left_neg]

lemma pinchIntZero (k : Nat) : InducedHomologyZero pinchIntMap k := by
  intro z hz
  refine ⟨(s2IntChain.obj (k + 2)).zero, ?_⟩
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change Int at z
      change z + z = (0 : Int) at hz
      change (0 : Int) = z
      omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => rfl

lemma modCycle (x : Fin 2) : IsCycle rp2Mod2Chain 1 x := by
  have h : ∀ x : Fin 2, (x.val + x.val) % 2 = 0 := by decide
  apply Fin.ext
  exact h x

lemma modNotBoundary :
    ¬ IsBoundary s2Mod2Chain 1 ((pinchMod2Map.f 2).toFun ⟨1, by decide⟩) := by
  rintro ⟨w, hw⟩
  have he : (0 : Nat) = 1 := congrArg Fin.val hw
  exact Nat.zero_ne_one he

lemma iterMem (A : FilteredAbGroup) (F : AbHom A.grp A.grp)
    (h : LowersFiltration A A F) (n p : Nat) (x : A.grp.Carrier)
    (hx : A.mem (p + n) x) : A.mem p (iterEndo F n x) := by
  induction n generalizing p with
  | zero => exact hx
  | succ n ih =>
    apply h p
    apply ih (p + 1)
    rwa [show p + 1 + n = p + (n + 1) by omega]

def groupFour : AbGroup := zmodAbGroup 4 (by decide)

def memFour : Nat → Fin 4 → Prop
  | 0, x => x.val = 0
  | 1, x => x.val % 2 = 0
  | _ + 2, _ => True

def filterFour : FilteredAbGroup where
  grp := groupFour
  level := 2
  mem := memFour
  mem_bottom x hx := Fin.ext hx
  mem_top _ := True.intro

def doubleFour : AbHom groupFour groupFour where
  toFun x := groupFour.add x x
  map_add := by
    have h : ∀ a b : Fin 4,
        (((a.val + b.val) % 4) + ((a.val + b.val) % 4)) % 4 =
        (((a.val + a.val) % 4) + ((b.val + b.val) % 4)) % 4 := by decide
    intro a b
    exact Fin.ext (h a b)

lemma lowersFour : LowersFiltration filterFour filterFour doubleFour := by
  intro p
  cases p with
  | zero =>
    change ∀ x : Fin 4, x.val % 2 = 0 → (x.val + x.val) % 4 = 0
    decide
  | succ p =>
    cases p with
    | zero =>
      change ∀ x : Fin 4, True → ((x.val + x.val) % 4) % 2 = 0
      decide
    | succ p => exact fun _ _ => True.intro

end OMA.P_mo_483928

open OMA.P_mo_483928

theorem OMA.solution : type_of% @OMA.S_mo_483928.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D φ k
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact C.d_comp_d k w
    · intro z hz
      change (C.d k).toFun z = (C.obj k).zero at hz
      change (D.d k).toFun ((φ.f (k + 1)).toFun z) = (D.obj k).zero
      rw [φ.comm, hz, homZero]
    · rintro _ ⟨w, rfl⟩
      exact ⟨(φ.f (k + 2)).toFun w, φ.comm (k + 1) w⟩
  · rintro C D φ k hf h z ⟨m, hm, hz⟩
    have hb := h z (hf m hm _ hz)
    refine ⟨1, Nat.le_refl _, ?_⟩
    simpa only [nsmul, (D.obj (k + 1)).zero_add] using hb
  · refine ⟨pinchIntZero, ?_, ⟨modCycle _, modNotBoundary⟩, ?_⟩
    · intro h
      exact modNotBoundary (h ⟨1, by decide⟩ (modCycle _))
    · intro y
      exact ⟨y, modCycle y, rfl, fun _ h => h⟩
  · refine ⟨?_, ⟨filterFour, doubleFour, rfl, lowersFour, ?_⟩⟩
    · intro A F h x
      exact A.mem_bottom _ (iterMem A F h A.level 0 x (by simpa using A.mem_top x))
    · refine ⟨⟨1, by decide⟩, ?_⟩
      intro h
      have he : (2 : Nat) = 0 := congrArg Fin.val h
      exact Nat.noConfusion he
