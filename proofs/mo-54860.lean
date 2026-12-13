import OMAStatements.S_mo_54860

open OMA.S_mo_54860

namespace OMA.P_mo_54860

variable {Γ : TropicalCurve} {G : Type} {grp : GroupOps G} (a : CurveAction Γ grp)

theorem criterion : QuotientHasNoFiniteLeaves a ↔
    (∀ g h h', Γ.opp h = some h' → a.actH g h ≠ h') ∧
    (∀ u, HasTwoStabilizerOrbits a u) := by
  constructor
  · rintro ⟨hn, hv⟩
    refine ⟨hn, fun u => ?_⟩
    obtain ⟨h, j, ⟨g, hg⟩, ⟨k, hk⟩, hj⟩ := hv u
    refine ⟨a.actH g h, a.actH k j, (a.act_anchor g h).symm.trans hg,
      (a.act_anchor k j).symm.trans hk, fun l _ hl => hj ⟨grp.mul (grp.inv k) (grp.mul l g), ?_⟩⟩
    rw [a.actH_mul, a.actH_mul, hl, ← a.actH_mul, grp.inv_mul, a.actH_one]
  · rintro ⟨hn, hv⟩
    refine ⟨hn, fun u => ?_⟩
    obtain ⟨h, j, hh, hj, hd⟩ := hv u
    refine ⟨h, j, ⟨grp.e, (a.actV_one _).trans hh⟩,
      ⟨grp.e, (a.actV_one _).trans hj⟩, ?_⟩
    rintro ⟨g, hg⟩
    apply hd g _ hg
    simpa only [hh, hg, hj] using a.act_anchor g h

theorem freeQuotient (hf : ∀ g u, a.actV g u = u → g = grp.e)
    (hn : ∀ g h h', Γ.opp h = some h' → a.actH g h ≠ h') :
    QuotientHasNoFiniteLeaves a := by
  refine (criterion a).2 ⟨hn, fun u => ?_⟩
  obtain ⟨h, j, hh, hj, hd⟩ := Γ.hno_leaves u
  refine ⟨h, j, hh, hj, fun g hg => ?_⟩
  rw [hf g u hg, a.actH_one]
  exact hd

theorem oddNoInversion (ho : ∀ g : G, ∃ m : Nat, grp.pow g (2 * m + 1) = grp.e) :
    ∀ g h j, Γ.opp h = some j → a.actH g h ≠ j := by
  intro g h j hj hg
  have hback : a.actH g j = h := by
    have he := a.act_opp g h j hj
    rw [hg, Γ.hopp_symm h j hj] at he
    exact (Option.some.inj he).symm
  have halt (m : Nat) : a.actH (grp.pow g (2 * m + 1)) h = j := by
    induction m with
    | zero => rw [GroupOps.pow, GroupOps.pow, grp.one_mul, hg]
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        GroupOps.pow, a.actH_mul, hg, GroupOps.pow, a.actH_mul, hback, ih]
  obtain ⟨m, hm⟩ := ho g
  exact Γ.hopp_ne h j hj ((a.actH_one h).symm.trans (hm ▸ halt m))

theorem liftPath {u v : Fin Γ.numV} (p : PathIn Γ u v) : QuotientPath a u v := by
  induction p with
  | refl u => exact .orbit ⟨grp.e, a.actV_one u⟩
  | step hadj _ ih =>
    exact .step ⟨_, _, ⟨grp.e, a.actV_one _⟩, ⟨grp.e, a.actV_one _⟩, hadj⟩ ih

def cycleAnchor (h : Fin 8) : Fin 4 := ⟨h.val / 2, by omega⟩

def cycleOpp (h : Fin 8) : Option (Fin 8) :=
  some (if h.val % 2 = 0 then h + 3 else h - 3)

abbrev cycle : TropicalCurve where
  numV := 4
  numH := 8
  anchor := cycleAnchor
  weight := fun _ => 1
  opp := cycleOpp
  hweight_pos := by decide
  hopp_symm := by decide
  hopp_ne := by decide
  hopp_weight := by decide
  hno_leaves := by decide

abbrev star : TropicalCurve where
  numV := 1
  numH := 4
  anchor := fun _ => 0
  weight := fun _ => 1
  opp := fun _ => none
  hweight_pos := by decide
  hopp_symm := by decide
  hopp_ne := by decide
  hopp_weight := by decide
  hno_leaves := by decide

def involution (v : Fin Γ.numV → Fin Γ.numV) (h : Fin Γ.numH → Fin Γ.numH)
    (hv : ∀ u, v (v u) = u) (hh : ∀ j, h (h j) = j)
    (ha : ∀ j, v (Γ.anchor j) = Γ.anchor (h j))
    (hw : ∀ j, Γ.weight (h j) = Γ.weight j)
    (ho : ∀ j k, Γ.opp j = some k → Γ.opp (h j) = some (h k)) :
    CurveAction Γ z2Group where
  actV := fun g u => if g then v u else u
  actH := fun g j => if g then h j else j
  actV_one := fun _ => rfl
  actV_mul := by intro g k u; cases g <;> cases k <;> first | rfl | exact (hv u).symm
  actH_one := fun _ => rfl
  actH_mul := by intro g k j; cases g <;> cases k <;> first | rfl | exact (hh j).symm
  act_anchor := by intro g j; cases g; exact rfl; exact ha j
  act_weight := by intro g j; cases g; exact rfl; exact hw j
  act_opp := by intro g j k hj; cases g; exact hj; exact ho j k hj

def rotation : CurveAction cycle z2Group :=
  involution (· + 2) (· + 4) (by decide) (by decide) (by decide) (by decide) (by decide)

def legSwap : CurveAction star z2Group :=
  involution id (fun h => if h.val % 2 = 0 then h + 1 else h - 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def reflectionV : CurveAction cycle z2Group :=
  involution (0 - ·) (1 - ·)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def reflectionE : CurveAction cycle z2Group :=
  involution (1 - ·) (3 - ·) (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.P_mo_54860

open OMA.P_mo_54860

theorem OMA.solution : type_of% @OMA.S_mo_54860.main := by
  refine ⟨fun _ _ _ a => criterion a, fun _ _ _ a => freeQuotient a,
    fun _ _ _ a ho => ⟨oddNoInversion a ho, fun hf => freeQuotient a hf (oddNoInversion a ho)⟩,
    fun _ _ _ a hc u v => liftPath a (hc u v), ?_, ?_, ?_, ?_⟩
  · exact ⟨cycle, rotation, rfl, by decide +kernel, freeQuotient rotation (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨star, legSwap, rfl, by decide +kernel, ?_⟩
    simp only [QuotientHasNoFiniteLeaves, sameVOrbit, sameHOrbit]
    decide +kernel
  · refine ⟨cycle, reflectionV, rfl, by decide +kernel, fun h => ?_⟩
    have hn : ¬ HasTwoStabilizerOrbits reflectionV (0 : Fin 4) := by
      unfold HasTwoStabilizerOrbits
      decide +kernel
    exact hn ((criterion reflectionV).1 h |>.2 (0 : Fin 4))
  · exact ⟨cycle, reflectionE, rfl, by decide +kernel, fun h => h.1 true (0 : Fin 8) (3 : Fin 8) rfl rfl⟩
