import OMAStatements.S_mo_422304

open OMA.S_mo_422304

namespace OMA.P_mo_422304

theorem split (G : Grp) (e : Nat) (M : GModule G)
    (hexp : ∀ g : G.carrier, grpPow G g e = G.one)
    (hact : ∀ (g : G.carrier) (m : M.A.carrier), M.act g m = m)
    (hfree : ∀ m : M.A.carrier, abNsmul M.A e m = M.A.zero → m = M.A.zero) :
    H1Trivial M := by
  intro c
  have h := c.cocycle_law G.one G.one
  rw [G.one_mul, M.act_one] at h
  have hzero := congrArg (M.A.add (M.A.neg (c.toFun G.one))) h
  rw [← M.A.add_assoc, M.A.neg_add_cancel, M.A.zero_add] at hzero
  refine ⟨M.A.zero, fun g => ?_⟩
  rw [M.act_zero, M.A.zero_add]
  have hz := M.A.neg_add_cancel M.A.zero
  rw [M.A.add_zero] at hz
  rw [hz]
  apply hfree
  have hp (n : Nat) : c.toFun (grpPow G g n) = abNsmul M.A n (c.toFun g) := by
    induction n with
    | zero => exact hzero.symm
    | succ n ih =>
      rw [grpPow, c.cocycle_law, hact, ih, abNsmul]
  rw [← hp, hexp, ← hzero]

theorem shapiro (H G : Grp) (ι : GrpHom H G) (M : GModule H)
    (ht : H1Trivial M) : H1Trivial (coindModule ι M) := by
  intro c
  let b : G.carrier → M.A.carrier := fun x => (c.toFun x).val G.one
  have law (x y : G.carrier) :
      b (G.mul x y) = M.A.add (b x) ((c.toFun y).val x) := by
    have h := congrArg (fun f : (coindModule ι M).A.carrier => f.val G.one)
      (c.cocycle_law x y)
    change b (G.mul x y) = M.A.add (b x) ((c.toFun y).val (G.mul G.one x)) at h
    rwa [G.one_mul] at h
  let r : Cocycle1 M :=
    ⟨fun h => b (ι.toFun h), fun h k => by
      change b (ι.toFun (H.mul h k)) = M.A.add (b (ι.toFun h)) (M.act h (b (ι.toFun k)))
      rw [ι.map_mul, law]
      have hh := (c.toFun (ι.toFun k)).property h G.one
      rw [G.mul_one] at hh
      rw [hh]⟩
  obtain ⟨m, hm⟩ := ht r
  have hm' (h : H.carrier) : b (ι.toFun h) = M.A.add (M.act h m) (M.A.neg m) := hm h
  let f : (coindModule ι M).A.carrier := ⟨fun x => M.A.add (b x) m, fun h x => by
    change M.A.add (b (G.mul (ι.toFun h) x)) m = M.act h (M.A.add (b x) m)
    have hh := (c.toFun x).property h G.one
    rw [G.mul_one] at hh
    change (c.toFun x).val (ι.toFun h) = M.act h (b x) at hh
    rw [law, hh, hm', M.act_add]
    rw [M.A.add_assoc (M.A.add (M.act h m) (M.A.neg m)),
      M.A.add_comm (M.act h (b x)) m, M.A.add_assoc (M.act h m),
      ← M.A.add_assoc (M.A.neg m) m, M.A.neg_add_cancel, M.A.zero_add,
      M.A.add_comm (M.act h m)]⟩
  refine ⟨f, fun g => Subtype.ext (funext fun x => ?_)⟩
  change (c.toFun g).val x = M.A.add (M.A.add (b (G.mul x g)) m) (M.A.neg (M.A.add (b x) m))
  let u := M.A.add (b x) m
  let v := (c.toFun g).val x
  rw [law]
  change v = M.A.add (M.A.add (M.A.add (b x) v) m) (M.A.neg u)
  rw [M.A.add_comm (b x) v, M.A.add_assoc v]
  change v = M.A.add (M.A.add v u) (M.A.neg u)
  rw [M.A.add_assoc, M.A.add_comm u, M.A.neg_add_cancel, M.A.add_zero]

theorem product (G : Grp) (M N : GModule G) (hM : H1Trivial M) (hN : H1Trivial N) :
    H1Trivial (prodModule M N) := by
  intro c
  let cM : Cocycle1 M := ⟨fun g => (c.toFun g).1, fun g h => congrArg Prod.fst (c.cocycle_law g h)⟩
  let cN : Cocycle1 N := ⟨fun g => (c.toFun g).2, fun g h => congrArg Prod.snd (c.cocycle_law g h)⟩
  obtain ⟨m, hm⟩ := hM cM
  obtain ⟨n, hn⟩ := hN cN
  exact ⟨(m, n), fun g => Prod.ext (hm g) (hn g)⟩

def d (x : Bool × Bool) : Int := if x.2 = false then 1 else 0

def cV4 : Cocycle1 augLatticeV4 where
  toFun g := ⟨fun x => d (v4Grp.mul g x) - d x, by
    rcases g with ⟨a, b⟩
    cases a <;> cases b <;> rfl⟩
  cocycle_law := by
    rintro ⟨a, b⟩ ⟨e, f⟩
    apply Subtype.ext
    funext x
    rcases x with ⟨i, j⟩
    cases a <;> cases b <;> cases e <;> cases f <;> cases i <;> cases j <;> rfl

def q (s x : Bool × Bool) : Int :=
  if s = (false, false) then d x else if x = (false, false) ∨ x = s then 1 else 0

theorem localV4 : IsLocallyTrivialOnCyclic cV4 := by
  rintro ⟨a, b⟩
  refine ⟨⟨fun x => d x - q (a, b) x, ?_⟩, ?_⟩
  · cases a <;> cases b <;> rfl
  · rintro g (rfl | rfl) <;> apply Subtype.ext <;> funext x <;>
      rcases x with ⟨i, j⟩ <;> cases a <;> cases b <;> cases i <;> cases j <;> rfl

theorem globalV4 : ¬ IsCoboundary1 augLatticeV4 cV4 := by
  rintro ⟨m, hm⟩
  have ev (g : v4Grp.carrier) :=
    congrArg (fun f : augLatticeV4.A.carrier => f.val (false, false)) (hm g)
  have h10 := ev (true, false)
  have h01 := ev (false, true)
  have h11 := ev (true, true)
  change (0 : Int) = m.val (true, false) + -m.val (false, false) at h10
  change (-1 : Int) = m.val (false, true) + -m.val (false, false) at h01
  change (-1 : Int) = m.val (true, true) + -m.val (false, false) at h11
  have hsum := m.property
  unfold v4Sum at hsum
  omega

end OMA.P_mo_422304

open OMA.P_mo_422304

theorem OMA.solution : type_of% @OMA.S_mo_422304.main := by
  exact ⟨fun G e M _ => split G e M, shapiro, product, ⟨cV4, globalV4, localV4⟩⟩
