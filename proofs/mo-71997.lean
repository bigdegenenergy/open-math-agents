import OMAStatements.S_mo_71997

open OMA.S_mo_71997

namespace OMA.P_mo_71997

/-! ## Section 1: Basic Ring, Module, Homomorphism, and Isomorphism Helpers -/

lemma ring_add_zero (R : CommRingData) (a : R.C) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma ring_neg_add (R : CommRingData) (a : R.C) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

lemma ring_add_cancel_left (R : CommRingData) {a b c : R.C}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, ring_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

lemma ring_mul_zero (R : CommRingData) (a : R.C) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  exact ring_add_cancel_left R h

lemma ring_zero_mul (R : CommRingData) (a : R.C) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

lemma ring_mul_one (R : CommRingData) (a : R.C) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma ring_right_distrib (R : CommRingData) (a b c : R.C) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

lemma mod_add_zero {R : CommRingData} (M : ModData R) (x : M.C) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma mod_neg_add {R : CommRingData} (M : ModData R) (x : M.C) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

lemma mod_add_cancel_left {R : CommRingData} (M : ModData R) {x y z : M.C}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, mod_neg_add, M.zero_add, M.zero_add] at h1
  exact h1

lemma mod_add_cancel_right {R : CommRingData} (M : ModData R) {x y z : M.C}
    (h : M.add x z = M.add y z) : x = y := by
  have h1 := congrArg (fun w => M.add w (M.neg z)) h
  rw [M.add_assoc, M.add_assoc, M.add_neg, mod_add_zero, mod_add_zero] at h1
  exact h1

lemma mod_sub_eq_zero {R : CommRingData} (M : ModData R) {x y : M.C}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  apply mod_add_cancel_right M (z := M.neg y)
  rw [h, M.add_neg]

lemma mod_zero_smul {R : CommRingData} (M : ModData R) (x : M.C) : M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, mod_add_zero]
  exact mod_add_cancel_left M h

lemma mod_smul_zero {R : CommRingData} (M : ModData R) (r : R.C) : M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, mod_add_zero]
  exact mod_add_cancel_left M h

lemma mod_neg_smul {R : CommRingData} (M : ModData R) (r : R.C) (x : M.C) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply mod_add_cancel_left M (x := M.smul r x)
  rw [← M.add_smul, R.add_neg, mod_zero_smul, M.add_neg]

lemma mod_smul_neg {R : CommRingData} (M : ModData R) (r : R.C) (x : M.C) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_add_cancel_left M (x := M.smul r x)
  rw [← M.smul_add, M.add_neg, mod_smul_zero, M.add_neg]

lemma mod_neg_add_distrib {R : CommRingData} (M : ModData R) (x y : M.C) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_add_cancel_left M (x := M.add x y)
  rw [M.add_neg, M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x),
    M.add_assoc (M.neg x), M.add_neg, mod_add_zero, M.add_neg]

lemma mod_neg_neg {R : CommRingData} (M : ModData R) (x : M.C) : M.neg (M.neg x) = x := by
  apply mod_add_cancel_left M (x := M.neg x)
  rw [M.add_neg, mod_neg_add]

lemma hom_map_zero {R : CommRingData} {M N : ModData R} (f : ModHom R M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero]
  exact mod_add_cancel_left N h

lemma hom_map_neg {R : CommRingData} {M N : ModData R} (f : ModHom R M N) (x : M.C) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_add_cancel_left N (x := f.toFun x)
  rw [← f.map_add, M.add_neg, hom_map_zero, N.add_neg]

def homId {R : CommRingData} (M : ModData R) : ModHom R M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def homComp {R : CommRingData} {M N P : ModData R}
    (g : ModHom R N P) (f : ModHom R M N) : ModHom R M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

def isoRefl {R : CommRingData} (M : ModData R) : ModIso R M M where
  toHom := homId M
  invHom := homId M
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def isoSymm {R : CommRingData} {M N : ModData R} (e : ModIso R M N) : ModIso R N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def isoTrans {R : CommRingData} {M N P : ModData R}
    (e1 : ModIso R M N) (e2 : ModIso R N P) : ModIso R M P where
  toHom := homComp e2.toHom e1.toHom
  invHom := homComp e1.invHom e2.invHom
  left_inv := fun x => by simp only [homComp]; rw [e2.left_inv, e1.left_inv]
  right_inv := fun z => by simp only [homComp]; rw [e1.right_inv, e2.right_inv]

lemma isoOfBijectiveHom {R : CommRingData} {M N : ModData R}
    (f : ModHom R M N) (hinj : IsInj f) (hsurj : IsSurj f) : Nonempty (ModIso R M N) := by
  let gFun : N.C → M.C := fun y => Classical.choose (hsurj y)
  have hgSpec : ∀ y, f.toFun (gFun y) = y := fun y => Classical.choose_spec (hsurj y)
  let g : ModHom R N M := {
    toFun := gFun
    map_add := fun y1 y2 => by
      apply hinj
      rw [f.map_add, hgSpec, hgSpec, hgSpec]
    map_smul := fun r y => by
      apply hinj
      rw [f.map_smul, hgSpec, hgSpec]
  }
  exact ⟨{
    toHom := f
    invHom := g
    left_inv := fun x => hinj _ _ (hgSpec (f.toFun x))
    right_inv := hgSpec
  }⟩

def isoDirectSumCongr {R : CommRingData} {A A' B B' : ModData R}
    (eA : ModIso R A A') (eB : ModIso R B B') :
    ModIso R (DirectSumMod A B) (DirectSumMod A' B') where
  toHom := {
    toFun := fun p => (eA.toHom.toFun p.1, eB.toHom.toFun p.2)
    map_add := fun p q => Prod.ext (eA.toHom.map_add p.1 q.1) (eB.toHom.map_add p.2 q.2)
    map_smul := fun r p => Prod.ext (eA.toHom.map_smul r p.1) (eB.toHom.map_smul r p.2)
  }
  invHom := {
    toFun := fun p => (eA.invHom.toFun p.1, eB.invHom.toFun p.2)
    map_add := fun p q => Prod.ext (eA.invHom.map_add p.1 q.1) (eB.invHom.map_add p.2 q.2)
    map_smul := fun r p => Prod.ext (eA.invHom.map_smul r p.1) (eB.invHom.map_smul r p.2)
  }
  left_inv := fun p => Prod.ext (eA.left_inv p.1) (eB.left_inv p.2)
  right_inv := fun p => Prod.ext (eA.right_inv p.1) (eB.right_inv p.2)

def isoDirectSumAssoc {R : CommRingData} (A B C : ModData R) :
    ModIso R (DirectSumMod (DirectSumMod A B) C) (DirectSumMod A (DirectSumMod B C)) where
  toHom := {
    toFun := fun p => (p.1.1, (p.1.2, p.2))
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    toFun := fun p => ((p.1, p.2.1), p.2.2)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def isoDirectSumComm {R : CommRingData} (A B : ModData R) :
    ModIso R (DirectSumMod A B) (DirectSumMod B A) where
  toHom := {
    toFun := fun p => (p.2, p.1)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    toFun := fun p => (p.2, p.1)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma isProj_of_iso {R : CommRingData} {P Q : ModData R}
    (hP : IsProj R P) (e : ModIso R P Q) : IsProj R Q := by
  intro M N p f hp
  rcases hP M N p (homComp f e.toHom) hp with ⟨g, hg⟩
  refine ⟨homComp g e.invHom, fun y => ?_⟩
  change p.toFun (g.toFun (e.invHom.toFun y)) = f.toFun y
  rw [hg (e.invHom.toFun y)]
  exact congrArg f.toFun (e.right_inv y)

lemma isProj_directSum {R : CommRingData} {P Q : ModData R}
    (hP : IsProj R P) (hQ : IsProj R Q) : IsProj R (DirectSumMod P Q) := by
  intro M N p f hp
  let inL : ModHom R P (DirectSumMod P Q) := {
    toFun := fun x => (x, Q.zero)
    map_add := fun x1 x2 => Prod.ext rfl (Q.zero_add Q.zero).symm
    map_smul := fun r x => Prod.ext rfl (mod_smul_zero Q r).symm
  }
  let inR : ModHom R Q (DirectSumMod P Q) := {
    toFun := fun y => (P.zero, y)
    map_add := fun y1 y2 => Prod.ext (P.zero_add P.zero).symm rfl
    map_smul := fun r y => Prod.ext (mod_smul_zero P r).symm rfl
  }
  rcases hP M N p (homComp f inL) hp with ⟨gL, hgL⟩
  rcases hQ M N p (homComp f inR) hp with ⟨gR, hgR⟩
  refine ⟨{
    toFun := fun z => M.add (gL.toFun z.1) (gR.toFun z.2)
    map_add := fun z1 z2 => by
      change M.add (gL.toFun (P.add z1.1 z2.1)) (gR.toFun (Q.add z1.2 z2.2)) =
        M.add (M.add (gL.toFun z1.1) (gR.toFun z1.2)) (M.add (gL.toFun z2.1) (gR.toFun z2.2))
      rw [gL.map_add, gR.map_add]
      rw [M.add_assoc, ← M.add_assoc (gL.toFun z2.1), M.add_comm (gL.toFun z2.1) (gR.toFun z1.2),
        M.add_assoc (gR.toFun z1.2), ← M.add_assoc (gL.toFun z1.1)]
    map_smul := fun r z => by
      change M.add (gL.toFun (P.smul r z.1)) (gR.toFun (Q.smul r z.2)) =
        M.smul r (M.add (gL.toFun z.1) (gR.toFun z.2))
      rw [gL.map_smul, gR.map_smul, M.smul_add]
  }, fun z => ?_⟩
  rw [p.map_add, hgL z.1, hgR z.2]
  let z' : P.C × Q.C := z
  let pL : (DirectSumMod P Q).C := (z'.1, Q.zero)
  let pR : (DirectSumMod P Q).C := (P.zero, z'.2)
  have hadd := f.map_add pL pR
  have hsum : (DirectSumMod P Q).add pL pR = z :=
    Prod.ext (mod_add_zero P z'.1) (Q.zero_add z'.2)
  rw [hsum] at hadd
  exact hadd.symm

lemma isProj_summand_left {R : CommRingData} {P Q : ModData R}
    (hPQ : IsProj R (DirectSumMod P Q)) : IsProj R P := by
  intro M N p f hp
  let projL : ModHom R (DirectSumMod P Q) P := {
    toFun := fun z => z.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  rcases hPQ M N p (homComp f projL) hp with ⟨g', hg'⟩
  refine ⟨{
    toFun := fun x => g'.toFun (x, Q.zero)
    map_add := fun x1 x2 => by
      have h := g'.map_add (x1, Q.zero) (x2, Q.zero)
      have hz : Q.add Q.zero Q.zero = Q.zero := Q.zero_add Q.zero
      change g'.toFun (P.add x1 x2, Q.zero) = M.add (g'.toFun (x1, Q.zero)) (g'.toFun (x2, Q.zero))
      rw [← h]
      congr 1
      exact Prod.ext rfl hz.symm
    map_smul := fun r x => by
      have h := g'.map_smul r (x, Q.zero)
      have hz : Q.smul r Q.zero = Q.zero := mod_smul_zero Q r
      change g'.toFun (P.smul r x, Q.zero) = M.smul r (g'.toFun (x, Q.zero))
      rw [← h]
      congr 1
      exact Prod.ext rfl hz.symm
  }, fun x => ?_⟩
  exact hg' (x, Q.zero)

lemma isProj_free_zero (R : CommRingData) : IsProj R (FreeMod R 0) := by
  intro M N p f _
  refine ⟨{
    toFun := fun _ => M.zero
    map_add := fun _ _ => (M.zero_add M.zero).symm
    map_smul := fun r _ => (mod_smul_zero M r).symm
  }, fun u => ?_⟩
  have hu : u = (FreeMod R 0).zero := funext (fun i => Fin.elim0 i)
  rw [hu, hom_map_zero, hom_map_zero]

lemma isProj_free_one (R : CommRingData) : IsProj R (FreeMod R 1) := by
  intro M N p f hp
  let e0 : (FreeMod R 1).C := fun _ => R.one
  let m : M.C := Classical.choose (hp (f.toFun e0))
  have hm : p.toFun m = f.toFun e0 := Classical.choose_spec (hp (f.toFun e0))
  refine ⟨{
    toFun := fun u => M.smul (u ⟨0, Nat.zero_lt_one⟩) m
    map_add := fun u v => M.add_smul (u ⟨0, Nat.zero_lt_one⟩) (v ⟨0, Nat.zero_lt_one⟩) m
    map_smul := fun r u => M.mul_smul r (u ⟨0, Nat.zero_lt_one⟩) m
  }, fun u => ?_⟩
  rw [p.map_smul, hm, ← f.map_smul]
  congr 1
  funext i
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
  subst hi
  exact ring_mul_one R (u ⟨0, Nat.zero_lt_one⟩)

def freeModSuccIso (R : CommRingData) (k : Nat) :
    ModIso R (DirectSumMod (FreeMod R k) (FreeMod R 1)) (FreeMod R (k + 1)) where
  toHom := {
    toFun := fun p i =>
      if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨0, Nat.zero_lt_one⟩
    map_add := fun p q => funext (fun i => by
      by_cases h : i.val < k <;> simp [h, FreeMod, DirectSumMod])
    map_smul := fun r p => funext (fun i => by
      by_cases h : i.val < k <;> simp [h, FreeMod, DirectSumMod])
  }
  invHom := {
    toFun := fun u => (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, fun _ => u ⟨k, Nat.lt_succ_self k⟩)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun p => Prod.ext
    (funext (fun i => by simp [i.isLt]))
    (funext (fun j => by
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hj
      simp))
  right_inv := fun u => funext (fun i => by
    by_cases h : i.val < k
    · simp [h]
    · have hi : i.val = k := by have := i.isLt; omega
      have hik : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i := Fin.ext hi.symm
      simp [h, hik])

lemma isProj_free (R : CommRingData) (k : Nat) : IsProj R (FreeMod R k) := by
  induction k with
  | zero => exact isProj_free_zero R
  | succ k ih =>
    exact isProj_of_iso (isProj_directSum ih (isProj_free_one R)) (freeModSuccIso R k)

/-! ## Section 2: Schanuel's Lemma and Syzygy Dimension Shifting -/

def PullbackMod {R : CommRingData} {M P P' K K' : ModData R}
    (ses : SES R K P M) (ses' : SES R K' P' M) : ModData R where
  C := { xy : P.C × P'.C // ses.p.toFun xy.1 = ses'.p.toFun xy.2 }
  zero := ⟨(P.zero, P'.zero), by rw [hom_map_zero, hom_map_zero]⟩
  add := fun a b => ⟨(P.add a.1.1 b.1.1, P'.add a.1.2 b.1.2), by
    rw [ses.p.map_add, ses'.p.map_add, a.2, b.2]⟩
  neg := fun a => ⟨(P.neg a.1.1, P'.neg a.1.2), by
    rw [hom_map_neg, hom_map_neg, a.2]⟩
  smul := fun r a => ⟨(P.smul r a.1.1, P'.smul r a.1.2), by
    rw [ses.p.map_smul, ses'.p.map_smul, a.2]⟩
  add_assoc := fun a b c => Subtype.ext (Prod.ext (P.add_assoc a.1.1 b.1.1 c.1.1) (P'.add_assoc a.1.2 b.1.2 c.1.2))
  add_comm := fun a b => Subtype.ext (Prod.ext (P.add_comm a.1.1 b.1.1) (P'.add_comm a.1.2 b.1.2))
  zero_add := fun a => Subtype.ext (Prod.ext (P.zero_add a.1.1) (P'.zero_add a.1.2))
  add_neg := fun a => Subtype.ext (Prod.ext (P.add_neg a.1.1) (P'.add_neg a.1.2))
  smul_add := fun r a b => Subtype.ext (Prod.ext (P.smul_add r a.1.1 b.1.1) (P'.smul_add r a.1.2 b.1.2))
  add_smul := fun r s a => Subtype.ext (Prod.ext (P.add_smul r s a.1.1) (P'.add_smul r s a.1.2))
  mul_smul := fun r s a => Subtype.ext (Prod.ext (P.mul_smul r s a.1.1) (P'.mul_smul r s a.1.2))
  one_smul := fun a => Subtype.ext (Prod.ext (P.one_smul a.1.1) (P'.one_smul a.1.2))

def pullbackSymm {R : CommRingData} {M P P' K K' : ModData R}
    (ses : SES R K P M) (ses' : SES R K' P' M) :
    ModIso R (PullbackMod ses ses') (PullbackMod ses' ses) where
  toHom := {
    toFun := fun a => ⟨(a.1.2, a.1.1), a.2.symm⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    toFun := fun a => ⟨(a.1.2, a.1.1), a.2.symm⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma pullbackIsoLeft {R : CommRingData} {M P P' K K' : ModData R}
    (hP : IsProj R P) (ses : SES R K P M) (ses' : SES R K' P' M) :
    Nonempty (ModIso R (DirectSumMod K' P) (PullbackMod ses ses')) := by
  let pi1 : ModHom R (PullbackMod ses ses') P := {
    toFun := fun a => a.1.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  have hpi1Surj : IsSurj pi1 := by
    intro x
    rcases ses'.surj (ses.p.toFun x) with ⟨y, hy⟩
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  rcases hP (PullbackMod ses ses') P pi1 (homId P) hpi1Surj with ⟨s, hs⟩
  have hs' : ∀ x : P.C, (s.toFun x).1.1 = x := hs
  let j' : ModHom R K' (PullbackMod ses ses') := {
    toFun := fun k' => ⟨(P.zero, ses'.i.toFun k'), by
      rw [hom_map_zero, (ses'.exact.1 k')]⟩
    map_add := fun a b => Subtype.ext (Prod.ext (P.zero_add P.zero).symm (ses'.i.map_add a b))
    map_smul := fun r a => Subtype.ext (Prod.ext (mod_smul_zero P r).symm (ses'.i.map_smul r a))
  }
  let toH : ModHom R (DirectSumMod K' P) (PullbackMod ses ses') := {
    toFun := fun kp => (PullbackMod ses ses').add (j'.toFun kp.1) (s.toFun kp.2)
    map_add := fun a b => by
      change (PullbackMod ses ses').add (j'.toFun (K'.add a.1 b.1)) (s.toFun (P.add a.2 b.2)) =
        (PullbackMod ses ses').add
          ((PullbackMod ses ses').add (j'.toFun a.1) (s.toFun a.2))
          ((PullbackMod ses ses').add (j'.toFun b.1) (s.toFun b.2))
      rw [j'.map_add, s.map_add]
      let Q := PullbackMod ses ses'
      rw [Q.add_assoc, ← Q.add_assoc (j'.toFun b.1), Q.add_comm (j'.toFun b.1) (s.toFun a.2),
        Q.add_assoc (s.toFun a.2), ← Q.add_assoc (j'.toFun a.1)]
    map_smul := fun r a => by
      change (PullbackMod ses ses').add (j'.toFun (K'.smul r a.1)) (s.toFun (P.smul r a.2)) =
        (PullbackMod ses ses').smul r ((PullbackMod ses ses').add (j'.toFun a.1) (s.toFun a.2))
      rw [j'.map_smul, s.map_smul, (PullbackMod ses ses').smul_add]
  }
  have hinj : IsInj toH := by
    intro a b hab
    have hdiff : toH.toFun (K'.add a.1 (K'.neg b.1), P.add a.2 (P.neg b.2)) =
        (PullbackMod ses ses').zero := by
      let b' : K'.C × P.C := b
      have hneg : toH.toFun (K'.neg b'.1, P.neg b'.2) = (PullbackMod ses ses').neg (toH.toFun b) :=
        hom_map_neg toH b
      have hadd := toH.map_add a (K'.neg b'.1, P.neg b'.2)
      change toH.toFun (K'.add a.1 (K'.neg b'.1), P.add a.2 (P.neg b'.2)) = _ at hadd
      rw [hadd, hab, hneg, (PullbackMod ses ses').add_neg]
    have hx : P.add (P.zero) (P.add a.2 (P.neg b.2)) = P.zero := by
      have h1 := congrArg (fun q => q.1.1) hdiff
      change P.add P.zero (s.toFun (P.add a.2 (P.neg b.2))).1.1 = P.zero at h1
      rw [hs'] at h1
      exact h1
    rw [P.zero_add] at hx
    have h2eq := mod_sub_eq_zero P hx
    have hdiff0 : toH.toFun (K'.add a.1 (K'.neg b.1), P.zero) = (PullbackMod ses ses').zero := by
      have hp0 : P.add a.2 (P.neg b.2) = P.zero := by rw [h2eq, P.add_neg]
      rw [← hp0]; exact hdiff
    have hy : P'.add (ses'.i.toFun (K'.add a.1 (K'.neg b.1))) (s.toFun P.zero).1.2 = P'.zero := by
      have h1 := congrArg (fun q => q.1.2) hdiff0
      exact h1
    have hs0 : (s.toFun P.zero).1.2 = P'.zero := by
      have h := hom_map_zero s
      exact congrArg (fun q => q.1.2) h
    rw [hs0, mod_add_zero] at hy
    have hk0 : K'.add a.1 (K'.neg b.1) = K'.zero := by
      apply ses'.inj
      rw [hy, hom_map_zero]
    have h1eq := mod_sub_eq_zero K' hk0
    exact Prod.ext h1eq h2eq
  have hsurj : IsSurj toH := by
    intro q0
    let q : { xy : P.C × P'.C // ses.p.toFun xy.1 = ses'.p.toFun xy.2 } := q0
    let sq : { xy : P.C × P'.C // ses.p.toFun xy.1 = ses'.p.toFun xy.2 } := s.toFun q.1.1
    let ydiff := P'.add q.1.2 (P'.neg sq.1.2)
    have hydiff : ses'.p.toFun ydiff = M.zero := by
      rw [ses'.p.map_add, hom_map_neg, ← q.2, ← sq.2, hs' q.1.1, M.add_neg]
    rcases ses'.exact.2 ydiff hydiff with ⟨k', hk'⟩
    refine ⟨(k', q.1.1), Subtype.ext (Prod.ext ?_ ?_)⟩
    · change P.add P.zero sq.1.1 = q.1.1
      rw [P.zero_add, hs']
    · change P'.add (ses'.i.toFun k') sq.1.2 = q.1.2
      rw [hk', P'.add_assoc, mod_neg_add, mod_add_zero]
  exact isoOfBijectiveHom toH hinj hsurj

lemma schanuel_lemma {R : CommRingData} {M P P' K K' : ModData R}
    (hP : IsProj R P) (hP' : IsProj R P') (ses : SES R K P M) (ses' : SES R K' P' M) :
    Nonempty (ModIso R (DirectSumMod K P') (DirectSumMod K' P)) := by
  rcases pullbackIsoLeft hP' ses' ses with ⟨e1⟩
  rcases pullbackIsoLeft hP ses ses' with ⟨e3⟩
  exact ⟨isoTrans (isoTrans e1 (pullbackSymm ses' ses)) (isoSymm e3)⟩

def sesPadRight {R : CommRingData} {K P M : ModData R}
    (ses : SES R K P M) (Q : ModData R) :
    SES R K (DirectSumMod P Q) (DirectSumMod M Q) where
  i := {
    toFun := fun k => (ses.i.toFun k, Q.zero)
    map_add := fun a b => Prod.ext (ses.i.map_add a b) (Q.zero_add Q.zero).symm
    map_smul := fun r a => Prod.ext (ses.i.map_smul r a) (mod_smul_zero Q r).symm
  }
  p := {
    toFun := fun pq => (ses.p.toFun pq.1, pq.2)
    map_add := fun a b => Prod.ext (ses.p.map_add a.1 b.1) rfl
    map_smul := fun r a => Prod.ext (ses.p.map_smul r a.1) rfl
  }
  inj := fun a b hab => ses.inj a b (congrArg Prod.fst hab)
  surj := fun mq => by
    rcases ses.surj mq.1 with ⟨x, hx⟩
    exact ⟨(x, mq.2), Prod.ext hx rfl⟩
  exact := by
    constructor
    · intro k
      exact Prod.ext (ses.exact.1 k) rfl
    · intro pq hpq
      have hp1 : ses.p.toFun pq.1 = M.zero := congrArg Prod.fst hpq
      have hq2 : pq.2 = Q.zero := congrArg Prod.snd hpq
      rcases ses.exact.2 pq.1 hp1 with ⟨k, hk⟩
      exact ⟨k, Prod.ext hk hq2.symm⟩

def sesTransportTarget {R : CommRingData} {K P M N : ModData R}
    (ses : SES R K P M) (e : ModIso R M N) : SES R K P N where
  i := ses.i
  p := homComp e.toHom ses.p
  inj := ses.inj
  surj := fun y => by
    rcases ses.surj (e.invHom.toFun y) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simp only [homComp]
    rw [hx, e.right_inv]
  exact := by
    constructor
    · intro k
      simp only [homComp]
      rw [ses.exact.1 k, hom_map_zero]
    · intro x hx
      apply ses.exact.2
      have h := congrArg e.invHom.toFun hx
      simp only [homComp] at h
      rw [e.left_inv, hom_map_zero] at h
      exact h

lemma projRes_partialProjRes_aux {R : CommRingData} (n : Nat) :
    ∀ {M1 M2 K P Q : ModData R},
      ProjRes R M1 n → PartialProjRes R M2 K n →
      IsProj R P → IsProj R Q →
      Nonempty (ModIso R (DirectSumMod M1 P) (DirectSumMod M2 Q)) →
      IsProj R K := by
  induction n with
  | zero =>
    intro M1 M2 K P Q pr ppr hP hQ ⟨iso⟩
    cases pr with
    | @base _ P1 hP1 iso1 =>
      cases ppr with
      | base iso2 =>
        have e1 : ModIso R (DirectSumMod K Q) (DirectSumMod M2 Q) :=
          isoDirectSumCongr iso2 (isoRefl Q)
        have e2 : ModIso R (DirectSumMod M2 Q) (DirectSumMod M1 P) := isoSymm iso
        have e3 : ModIso R (DirectSumMod M1 P) (DirectSumMod P1 P) :=
          isoDirectSumCongr (isoSymm iso1) (isoRefl P)
        have eAll : ModIso R (DirectSumMod P1 P) (DirectSumMod K Q) :=
          isoSymm (isoTrans (isoTrans e1 e2) e3)
        have hKQ : IsProj R (DirectSumMod K Q) :=
          isProj_of_iso (isProj_directSum hP1 hP) eAll
        exact isProj_summand_left hKQ
  | succ m ih =>
    intro M1 M2 K P Q pr ppr hP hQ ⟨iso⟩
    cases pr with
    | step hP1 ses1 tail1 =>
      cases ppr with
      | step hP2 ses2 tail2 =>
        let ses1' := sesPadRight ses1 P
        let ses2' := sesTransportTarget (sesPadRight ses2 Q) (isoSymm iso)
        have hSch := schanuel_lemma (isProj_directSum hP1 hP) (isProj_directSum hP2 hQ) ses1' ses2'
        exact ih tail1 tail2 (isProj_directSum hP2 hQ) (isProj_directSum hP1 hP) hSch

theorem projRes_partialProjRes (R : CommRingData) (M K : ModData R) (n : Nat)
    (pr : ProjRes R M n) (ppr : PartialProjRes R M K n) : IsProj R K :=
  projRes_partialProjRes_aux n pr ppr (isProj_free R 0) (isProj_free R 0) ⟨isoRefl _⟩

theorem globalDim_partialProjRes (R : CommRingData) (n : Nat) (M K : ModData R)
    (hgldim : HasGlobalDimLe R n) (ppr : PartialProjRes R M K n) : IsProj R K := by
  rcases hgldim M with ⟨pr⟩
  exact projRes_partialProjRes R M K n pr ppr

/-! ## Section 3: Locally Free Resolutions of Coherent Sheaves -/

def cohIsoRefl {n : Nat} (X : CohSheafData n) (F : X.Obj) :
    CohIso X.Hom X.idHom X.comp F F where
  toHom := X.idHom F
  invHom := X.idHom F
  left_inv := X.id_comp (X.idHom F)
  right_inv := X.id_comp (X.idHom F)

def AllSyzygiesProj {n : Nat} (X : CohSheafData n) (m : Nat) (F : X.Obj) : Prop :=
  ∀ (x : X.Pt) (K' : ModData (X.localRing x)),
    PartialProjRes (X.localRing x) (X.stalk x F) K' m → IsProj (X.localRing x) K'

lemma locFreeRes_of_allSyzygiesProj {n : Nat} (X : CohSheafData n) (m : Nat) :
    ∀ F : X.Obj, AllSyzygiesProj X m F → Nonempty (LocFreeRes X F m) := by
  induction m with
  | zero =>
    intro F hF
    have hFree : ∀ x : X.Pt, ∃ k : Nat,
        Nonempty (ModIso (X.localRing x) (X.stalk x F) (FreeMod (X.localRing x) k)) := by
      intro x
      apply X.local_proj_free x F
      exact hF x (X.stalk x F) (PartialProjRes.base (isoRefl _))
    exact ⟨LocFreeRes.base (X.stalk_free_locFree hFree) (cohIsoRefl X F)⟩
  | succ k ih =>
    intro F hF
    rcases X.serre_surj F with ⟨E, hE, p, hp⟩
    rcases X.coh_kernel p hp with ⟨K, i, hi⟩
    let cses : CohSES X K E F := {
      i := i
      p := p
      stalk_ses := fun x => {
        i := X.stalkMap x i
        p := X.stalkMap x p
        inj := (hi x).1
        surj := hp x
        exact := (hi x).2
      }
      stalk_i_eq := fun _ => rfl
      stalk_p_eq := fun _ => rfl
    }
    have hK : AllSyzygiesProj X k K := by
      intro x K' tail
      rcases X.locFree_stalk_free hE x with ⟨d, ⟨eEx⟩⟩
      have hExProj : IsProj (X.localRing x) (X.stalk x E) :=
        isProj_of_iso (isProj_free (X.localRing x) d) (isoSymm eEx)
      exact hF x K' (PartialProjRes.step hExProj (cses.stalk_ses x) tail)
    rcases ih K hK with ⟨tailRes⟩
    exact ⟨LocFreeRes.step hE cses tailRes⟩

theorem coh_locFreeRes (n : Nat) (X : CohSheafData n) (F : X.Obj) :
    Nonempty (LocFreeRes X F n) := by
  apply locFreeRes_of_allSyzygiesProj X n F
  intro x K' ppr
  exact globalDim_partialProjRes (X.localRing x) n (X.stalk x F) K' (X.smooth_gldim x) ppr

/-! ## Section 4: Concrete Witnesses in Dimensions 0, 1, and 2 -/

def emptyCohSheafData0 : CohSheafData 0 where
  Obj := Unit
  Hom := fun _ _ => Unit
  idHom := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  IsLocFree := fun _ => True
  Pt := Empty
  localRing := fun x => Empty.elim x
  stalk := fun x => Empty.elim x
  stalkMap := fun x => Empty.elim x
  stalk_id := fun x => Empty.elim x
  stalk_comp := fun x => Empty.elim x
  locFree_stalk_free := fun _ x => Empty.elim x
  stalk_free_locFree := fun _ => trivial
  serre_surj := fun _ => ⟨(), trivial, (), fun x => Empty.elim x⟩
  coh_kernel := fun _ _ => ⟨(), (), fun x => Empty.elim x⟩
  smooth_gldim := fun x => Empty.elim x
  local_proj_free := fun x => Empty.elim x

def IntMod : ModData IntRing where
  C := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

def intModFree1Iso : ModIso IntRing IntMod (FreeMod IntRing 1) where
  toHom := {
    toFun := fun n _ => n
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    toFun := fun u => u ⟨0, Nat.zero_lt_one⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun _ => rfl
  right_inv := fun u => funext (fun i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; rfl)

lemma isProj_intMod : IsProj IntRing IntMod :=
  isProj_of_iso (isProj_free IntRing 1) (isoSymm intModFree1Iso)

lemma int_mod2_add (a b : Int) :
    (if (a + b) % 2 == 0 then false else true) =
    xor (if a % 2 == 0 then false else true) (if b % 2 == 0 then false else true) := by
  have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have ha1 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
  have hb1 : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hs : (a + b) % 2 = 0 := by rw [hmod, ha, hb]; rfl
    simp [ha, hb, hs]
  · have hs : (a + b) % 2 = 1 := by rw [hmod, ha, hb]; rfl
    simp [ha, hb, hs]
  · have hs : (a + b) % 2 = 1 := by rw [hmod, ha, hb]; rfl
    simp [ha, hb, hs]
  · have hs : (a + b) % 2 = 0 := by rw [hmod, ha, hb]; rfl
    simp [ha, hb, hs]

lemma int_mod2_mul (r a : Int) :
    (if (r * a) % 2 == 0 then false else true) =
    (if r % 2 == 0 then false else if a % 2 == 0 then false else true) := by
  have hmod : (r * a) % 2 = ((r % 2) * (a % 2)) % 2 := Int.mul_emod r a 2
  have hr0 : 0 ≤ r % 2 := Int.emod_nonneg r (by decide)
  have hr1 : r % 2 < 2 := Int.emod_lt_of_pos r (by decide)
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have ha1 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases ha with ha | ha
  · have hm : (r * a) % 2 = 0 := by rw [hmod, hr, ha]; rfl
    simp [hr, hm]
  · have hm : (r * a) % 2 = 0 := by rw [hmod, hr, ha]; rfl
    simp [hr, hm]
  · have hm : (r * a) % 2 = 0 := by rw [hmod, hr, ha]; rfl
    simp [hr, ha, hm]
  · have hm : (r * a) % 2 = 1 := by rw [hmod, hr, ha]; rfl
    simp [hr, ha, hm]

def intZMod2SES : SES IntRing IntMod IntMod ZMod2Mod where
  i := {
    toFun := fun (n : Int) => (2 * n : Int)
    map_add := fun (a b : Int) => Int.mul_add 2 a b
    map_smul := fun (r a : Int) => by
      change 2 * (r * a) = r * (2 * a)
      rw [← Int.mul_assoc, Int.mul_comm 2 r, Int.mul_assoc]
  }
  p := {
    toFun := fun (n : Int) => if n % 2 == 0 then false else true
    map_add := int_mod2_add
    map_smul := int_mod2_mul
  }
  inj := fun a b hab => by
    let a' : Int := a
    let b' : Int := b
    change 2 * a' = 2 * b' at hab
    change a' = b'
    omega
  surj := fun b => by
    cases b
    · exact ⟨(0 : Int), rfl⟩
    · exact ⟨(1 : Int), rfl⟩
  exact := by
    constructor
    · intro (x : Int)
      have h : (2 * x) % 2 = 0 := Int.mul_emod_right 2 x
      change (if (2 * x) % 2 == 0 then false else true) = false
      simp [h]
    · intro (y : Int) hy
      change (if y % 2 == 0 then false else true) = false at hy
      have hy0 : y % 2 = 0 := by
        by_cases h : y % 2 = 0
        · exact h
        · have hne : (y % 2 == 0) = false := beq_false_of_ne h
          simp [hne] at hy
      refine ⟨(y / 2 : Int), ?_⟩
      change 2 * (y / 2) = y
      omega

lemma zmod2_projRes1 : Nonempty (ProjRes IntRing ZMod2Mod 1) :=
  ⟨ProjRes.step isProj_intMod intZMod2SES (ProjRes.base isProj_intMod (isoRefl IntMod))⟩

lemma zmod2_not_proj : ¬ IsProj IntRing ZMod2Mod := by
  intro hProj
  rcases hProj IntMod ZMod2Mod intZMod2SES.p (homId ZMod2Mod) intZMod2SES.surj with ⟨g, hg⟩
  let two : IntRing.C := (2 : Int)
  have h2 : ZMod2Mod.smul two true = ZMod2Mod.zero := rfl
  have hg2 : g.toFun (ZMod2Mod.smul two true) = IntMod.zero := by
    rw [h2, hom_map_zero]
  have hm := g.map_smul two true
  have hg2' := hm.symm.trans hg2
  let gtrue : Int := g.toFun true
  change 2 * gtrue = 0 at hg2'
  have hg0 : gtrue = 0 := by omega
  have hp := hg true
  change intZMod2SES.p.toFun gtrue = true at hp
  rw [hg0] at hp
  change (if (0 : Int) % 2 == 0 then false else true) = true at hp
  exact Bool.noConfusion hp

/-! ## Section 5: Koszul Resolution over `F_2[x, y]` -/

lemma poly2_ext {p q : Poly2} (h : ∀ i j, p.coeff i j = q.coeff i j) : p = q := by
  cases p; cases q
  have hc : _ = _ := funext (fun i => funext (fun j => h i j))
  subst hc; rfl

def Poly2Mod : ModData Poly2Ring where
  C := Poly2
  zero := Poly2Ring.zero
  add := Poly2Ring.add
  neg := Poly2Ring.neg
  smul := Poly2Ring.mul
  add_assoc := Poly2Ring.add_assoc
  add_comm := Poly2Ring.add_comm
  zero_add := Poly2Ring.zero_add
  add_neg := Poly2Ring.add_neg
  smul_add := Poly2Ring.left_distrib
  add_smul := fun r s a => by
    rw [Poly2Ring.mul_comm (Poly2Ring.add r s) a, Poly2Ring.left_distrib a r s,
      Poly2Ring.mul_comm a r, Poly2Ring.mul_comm a s]
  mul_smul := Poly2Ring.mul_assoc
  one_smul := Poly2Ring.one_mul

def poly2ModFree1Iso : ModIso Poly2Ring Poly2Mod (FreeMod Poly2Ring 1) where
  toHom := {
    toFun := fun p _ => p
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    toFun := fun u => u ⟨0, Nat.zero_lt_one⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun _ => rfl
  right_inv := fun u => funext (fun i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; rfl)

lemma isProj_poly2Mod : IsProj Poly2Ring Poly2Mod :=
  isProj_of_iso (isProj_free Poly2Ring 1) (isoSymm poly2ModFree1Iso)

def Poly2.x : Poly2 where
  coeff := fun i j => (i == 1) && (j == 0)
  finSupp := ⟨2, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 1) = false := beq_false_of_ne (by omega)
      simp [this]
    · have : (j == 0) = false := beq_false_of_ne (by omega)
      simp [this]⟩

def Poly2.y : Poly2 where
  coeff := fun i j => (i == 0) && (j == 1)
  finSupp := ⟨2, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 0) = false := beq_false_of_ne (by omega)
      simp [this]
    · have : (j == 1) = false := beq_false_of_ne (by omega)
      simp [this]⟩

lemma foldXor_false (m : Nat) (f : Nat → Bool) (hf : ∀ k, k < m → f k = false) :
    foldXor m f = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
    rfl

lemma foldXor_handL (b : Bool) (m : Nat) (f : Nat → Bool) :
    foldXor m (fun k => b && f k) = (b && foldXor m f) := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [foldXor, ih]
    cases b <;> cases foldXor m f <;> cases f m <;> rfl

lemma foldXor_delta0 (n : Nat) (f : Nat → Bool) :
    foldXor (n + 1) (fun k => (k == 0) && f k) = f 0 := by
  induction n with
  | zero => simp only [foldXor]; cases f 0 <;> rfl
  | succ n ih =>
    change xor (foldXor (n + 1) (fun k => (k == 0) && f k)) (((n + 1) == 0) && f (n + 1)) = f 0
    rw [ih]
    have hne : ((n + 1) == 0) = false := beq_false_of_ne (by omega)
    rw [hne]; cases f 0 <;> rfl

lemma foldXor_delta1 (n : Nat) (f : Nat → Bool) :
    foldXor (n + 2) (fun k => (k == 1) && f k) = f 1 := by
  induction n with
  | zero =>
    simp only [foldXor]
    cases f 1 <;> rfl
  | succ n ih =>
    change xor (foldXor (n + 2) (fun k => (k == 1) && f k)) (((n + 2) == 1) && f (n + 2)) = f 1
    rw [ih]
    have hne : ((n + 2) == 1) = false := beq_false_of_ne (by omega)
    rw [hne]; cases f 1 <;> rfl

lemma poly2_mul_x_zero (p : Poly2) (j : Nat) : (Poly2.mul Poly2.x p).coeff 0 j = false := by
  change xor false (foldXor (j + 1) (fun b => (((0 == 1) && (b == 0)) && p.coeff (0 - 0) (j - b)))) = false
  rw [foldXor_false (j + 1) _ (fun b _ => by simp)]
  rfl

lemma poly2_mul_x_succ (p : Poly2) (i j : Nat) :
    (Poly2.mul Poly2.x p).coeff (i + 1) j = p.coeff i j := by
  simp only [Poly2.mul, Poly2.x]
  have h1 : (fun a => foldXor (j + 1) (fun b => ((a == 1) && (b == 0)) && p.coeff (i + 1 - a) (j - b))) =
      (fun a => (a == 1) && foldXor (j + 1) (fun b => (b == 0) && p.coeff (i + 1 - a) (j - b))) := by
    funext a; rw [← foldXor_handL]; congr 1; funext b; exact Bool.and_assoc _ _ _
  rw [h1, foldXor_delta1, foldXor_delta0]
  simp

lemma poly2_mul_y_zero (p : Poly2) (i : Nat) : (Poly2.mul Poly2.y p).coeff i 0 = false := by
  simp only [Poly2.mul, Poly2.y]
  apply foldXor_false
  intro a _
  simp only [foldXor]
  have h0 : (0 == 1) = false := rfl
  simp [h0]

lemma poly2_mul_y_succ (p : Poly2) (i j : Nat) :
    (Poly2.mul Poly2.y p).coeff i (j + 1) = p.coeff i j := by
  simp only [Poly2.mul, Poly2.y]
  have h1 : (fun a => foldXor (j + 2) (fun b => ((a == 0) && (b == 1)) && p.coeff (i - a) (j + 1 - b))) =
      (fun a => (a == 0) && foldXor (j + 2) (fun b => (b == 1) && p.coeff (i - a) (j + 1 - b))) := by
    funext a; rw [← foldXor_handL]; congr 1; funext b; exact Bool.and_assoc _ _ _
  rw [h1, foldXor_delta0, foldXor_delta1]
  simp

def poly2ShiftX (p : Poly2) : Poly2 where
  coeff := fun i j => p.coeff (i + 1) j
  finSupp := p.finSupp.elim (fun N hN =>
    ⟨N, fun i j hij => hN (i + 1) j (by omega)⟩)

def poly2ShiftY (p : Poly2) : Poly2 where
  coeff := fun i j => p.coeff i (j + 1)
  finSupp := p.finSupp.elim (fun N hN =>
    ⟨N, fun i j hij => hN i (j + 1) (by omega)⟩)

def poly2SliceY (p : Poly2) : Poly2 where
  coeff := fun i j => if i == 0 then p.coeff 0 (j + 1) else false
  finSupp := p.finSupp.elim (fun N hN =>
    ⟨N + 1, fun i j hij => by
      by_cases hi : i = 0
      · subst hi
        have hj : N ≤ j + 1 := by omega
        simp [hN 0 (j + 1) (Or.inr hj)]
      · have hne : (i == 0) = false := beq_false_of_ne hi
        simp [hne]⟩)

def skyscraperSES : SES Poly2Ring MaxIdeal2Mod Poly2Mod Skyscraper2Mod where
  i := {
    toFun := fun p => p.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  p := {
    toFun := fun q => q.coeff 0 0
    map_add := fun a b => rfl
    map_smul := fun r a => by
      change (Poly2.mul r a).coeff 0 0 = (r.coeff 0 0 && a.coeff 0 0)
      simp only [Poly2.mul, foldXor]
      cases r.coeff 0 0 <;> cases a.coeff 0 0 <;> rfl
  }
  inj := fun a b hab => Subtype.ext hab
  surj := fun b => by
    cases b
    · exact ⟨Poly2.zero, rfl⟩
    · exact ⟨Poly2.one, rfl⟩
  exact := by
    constructor
    · intro p
      exact p.2
    · intro q hq
      exact ⟨⟨q, hq⟩, rfl⟩

def koszulSES : SES Poly2Ring Poly2Mod (FreeMod Poly2Ring 2) MaxIdeal2Mod where
  i := {
    toFun := fun w k =>
      if k.val == 0 then Poly2.mul Poly2.y w else Poly2.mul Poly2.x w
    map_add := fun w1 w2 => funext (fun k => by
      let p1 : Poly2Ring.C := w1
      let p2 : Poly2Ring.C := w2
      let xR : Poly2Ring.C := Poly2.x
      let yR : Poly2Ring.C := Poly2.y
      change (if k.val == 0 then Poly2Ring.mul yR (Poly2Ring.add p1 p2)
          else Poly2Ring.mul xR (Poly2Ring.add p1 p2)) =
        Poly2Ring.add (if k.val == 0 then Poly2Ring.mul yR p1 else Poly2Ring.mul xR p1)
          (if k.val == 0 then Poly2Ring.mul yR p2 else Poly2Ring.mul xR p2)
      by_cases hk : k.val = 0
      · have hbeq : (k.val == 0) = true := by simp [hk]
        rw [if_pos hbeq, if_pos hbeq, if_pos hbeq]
        exact Poly2Ring.left_distrib yR p1 p2
      · have hne : ¬((k.val == 0) = true) := by simp [hk]
        rw [if_neg hne, if_neg hne, if_neg hne]
        exact Poly2Ring.left_distrib xR p1 p2)
    map_smul := fun r w => funext (fun k => by
      let p : Poly2Ring.C := w
      let xR : Poly2Ring.C := Poly2.x
      let yR : Poly2Ring.C := Poly2.y
      change (if k.val == 0 then Poly2Ring.mul yR (Poly2Ring.mul r p)
          else Poly2Ring.mul xR (Poly2Ring.mul r p)) =
        Poly2Ring.mul r (if k.val == 0 then Poly2Ring.mul yR p else Poly2Ring.mul xR p)
      by_cases hk : k.val = 0
      · have hbeq : (k.val == 0) = true := by simp [hk]
        rw [if_pos hbeq, if_pos hbeq]
        exact (Poly2Ring.mul_assoc yR r p).symm.trans
          ((congrArg (fun z => Poly2Ring.mul z p) (Poly2Ring.mul_comm yR r)).trans
            (Poly2Ring.mul_assoc r yR p))
      · have hne : ¬((k.val == 0) = true) := by simp [hk]
        rw [if_neg hne, if_neg hne]
        exact (Poly2Ring.mul_assoc xR r p).symm.trans
          ((congrArg (fun z => Poly2Ring.mul z p) (Poly2Ring.mul_comm xR r)).trans
            (Poly2Ring.mul_assoc r xR p)))
  }
  p := {
    toFun := fun u => ⟨Poly2.add (Poly2.mul Poly2.x (u ⟨0, by omega⟩))
        (Poly2.mul Poly2.y (u ⟨1, by omega⟩)), by
      simp only [Poly2.add, poly2_mul_x_zero, poly2_mul_y_zero]; rfl⟩
    map_add := fun u v => Subtype.ext (by
      let xR : Poly2Ring.C := Poly2.x
      let yR : Poly2Ring.C := Poly2.y
      let u0 : Poly2Ring.C := u ⟨0, by omega⟩
      let u1 : Poly2Ring.C := u ⟨1, by omega⟩
      let v0 : Poly2Ring.C := v ⟨0, by omega⟩
      let v1 : Poly2Ring.C := v ⟨1, by omega⟩
      change Poly2Ring.add (Poly2Ring.mul xR (Poly2Ring.add u0 v0))
          (Poly2Ring.mul yR (Poly2Ring.add u1 v1)) =
        Poly2Ring.add (Poly2Ring.add (Poly2Ring.mul xR u0) (Poly2Ring.mul yR u1))
          (Poly2Ring.add (Poly2Ring.mul xR v0) (Poly2Ring.mul yR v1))
      rw [Poly2Ring.left_distrib, Poly2Ring.left_distrib]
      rw [Poly2Ring.add_assoc, ← Poly2Ring.add_assoc (Poly2Ring.mul xR v0),
        Poly2Ring.add_comm (Poly2Ring.mul xR v0) (Poly2Ring.mul yR u1),
        Poly2Ring.add_assoc (Poly2Ring.mul yR u1), ← Poly2Ring.add_assoc (Poly2Ring.mul xR u0)])
    map_smul := fun r u => Subtype.ext (by
      let xR : Poly2Ring.C := Poly2.x
      let yR : Poly2Ring.C := Poly2.y
      let u0 : Poly2Ring.C := u ⟨0, by omega⟩
      let u1 : Poly2Ring.C := u ⟨1, by omega⟩
      change Poly2Ring.add (Poly2Ring.mul xR (Poly2Ring.mul r u0))
          (Poly2Ring.mul yR (Poly2Ring.mul r u1)) =
        Poly2Ring.mul r (Poly2Ring.add (Poly2Ring.mul xR u0) (Poly2Ring.mul yR u1))
      rw [Poly2Ring.left_distrib]
      rw [← Poly2Ring.mul_assoc xR r, Poly2Ring.mul_comm xR r, Poly2Ring.mul_assoc r xR,
        ← Poly2Ring.mul_assoc yR r, Poly2Ring.mul_comm yR r, Poly2Ring.mul_assoc r yR])
  }
  inj := fun w1 w2 hw => by
    let p1 : Poly2 := w1
    let p2 : Poly2 := w2
    apply poly2_ext
    intro i j
    have h1 := congrArg (fun u => (u ⟨1, by omega⟩).coeff (i + 1) j) hw
    change (Poly2.mul Poly2.x p1).coeff (i + 1) j = (Poly2.mul Poly2.x p2).coeff (i + 1) j at h1
    rw [poly2_mul_x_succ, poly2_mul_x_succ] at h1
    exact h1
  surj := fun q => by
    let u : (FreeMod Poly2Ring 2).C := fun k =>
      if k.val == 0 then poly2ShiftX q.1 else poly2SliceY q.1
    refine ⟨u, Subtype.ext (poly2_ext (fun i j => ?_))⟩
    have hu0 : u ⟨0, by omega⟩ = poly2ShiftX q.1 := rfl
    have hu1 : u ⟨1, by omega⟩ = poly2SliceY q.1 := rfl
    change xor ((Poly2.mul Poly2.x (u ⟨0, by omega⟩)).coeff i j)
      ((Poly2.mul Poly2.y (u ⟨1, by omega⟩)).coeff i j) = q.1.coeff i j
    rw [hu0, hu1]
    cases i with
    | zero =>
      rw [poly2_mul_x_zero]
      cases j with
      | zero =>
        rw [poly2_mul_y_zero, q.2]; rfl
      | succ j =>
        rw [poly2_mul_y_succ]
        change xor false (q.1.coeff 0 (j + 1)) = q.1.coeff 0 (j + 1)
        cases q.1.coeff 0 (j + 1) <;> rfl
    | succ i =>
      rw [poly2_mul_x_succ]
      change xor (q.1.coeff (i + 1) j) ((Poly2.mul Poly2.y (poly2SliceY q.1)).coeff (i + 1) j) =
        q.1.coeff (i + 1) j
      have hy0 : (Poly2.mul Poly2.y (poly2SliceY q.1)).coeff (i + 1) j = false := by
        cases j with
        | zero => exact poly2_mul_y_zero _ _
        | succ j =>
          rw [poly2_mul_y_succ]
          rfl
      rw [hy0]
      cases q.1.coeff (i + 1) j <;> rfl
  exact := by
    constructor
    · intro w
      apply Subtype.ext
      apply poly2_ext
      intro i j
      change xor ((Poly2.mul Poly2.x (Poly2.mul Poly2.y w)).coeff i j)
        ((Poly2.mul Poly2.y (Poly2.mul Poly2.x w)).coeff i j) = false
      have hcomm : Poly2.mul Poly2.x (Poly2.mul Poly2.y w) =
          Poly2.mul Poly2.y (Poly2.mul Poly2.x w) := by
        let xR : Poly2Ring.C := Poly2.x
        let yR : Poly2Ring.C := Poly2.y
        let wR : Poly2Ring.C := w
        exact (Poly2Ring.mul_assoc xR yR wR).symm.trans
          ((congrArg (fun z => Poly2Ring.mul z wR) (Poly2Ring.mul_comm xR yR)).trans
            (Poly2Ring.mul_assoc yR xR wR))
      rw [hcomm]
      cases (Poly2.mul Poly2.y (Poly2.mul Poly2.x w)).coeff i j <;> rfl
    · intro u0 hu
      let u : Fin 2 → Poly2 := u0
      have hu01 : ∀ i j, (Poly2.mul Poly2.x (u ⟨0, by omega⟩)).coeff i j =
          (Poly2.mul Poly2.y (u ⟨1, by omega⟩)).coeff i j := by
        intro i j
        have hij := congrArg (fun q => q.1.coeff i j) hu
        have hij' : xor ((Poly2.mul Poly2.x (u ⟨0, by omega⟩)).coeff i j)
            ((Poly2.mul Poly2.y (u ⟨1, by omega⟩)).coeff i j) = false := hij
        cases hx : (Poly2.mul Poly2.x (u ⟨0, by omega⟩)).coeff i j <;>
          cases hy : (Poly2.mul Poly2.y (u ⟨1, by omega⟩)).coeff i j <;>
          first | rfl | (rw [hx, hy] at hij'; exact Bool.noConfusion hij')
      let w : Poly2 := poly2ShiftY (u ⟨0, by omega⟩)
      refine ⟨w, funext (fun k => ?_)⟩
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with hk | hk
      · have huk : u0 k = u ⟨0, by omega⟩ := congrArg u (Fin.ext hk)
        have hif : (if k.val == 0 then Poly2.mul Poly2.y w else Poly2.mul Poly2.x w) =
            Poly2.mul Poly2.y w := by simp [hk]
        change (if k.val == 0 then Poly2.mul Poly2.y w else Poly2.mul Poly2.x w) = u0 k
        rw [hif, huk]
        apply poly2_ext
        intro i j
        cases j with
        | zero =>
          rw [poly2_mul_y_zero]
          have h := hu01 (i + 1) 0
          rw [poly2_mul_x_succ, poly2_mul_y_zero] at h
          exact h.symm
        | succ j =>
          rw [poly2_mul_y_succ]
          rfl
      · have huk : u0 k = u ⟨1, by omega⟩ := congrArg u (Fin.ext hk)
        have hif : (if k.val == 0 then Poly2.mul Poly2.y w else Poly2.mul Poly2.x w) =
            Poly2.mul Poly2.x w := by simp [hk]
        change (if k.val == 0 then Poly2.mul Poly2.y w else Poly2.mul Poly2.x w) = u0 k
        rw [hif, huk]
        apply poly2_ext
        intro i j
        cases i with
        | zero =>
          rw [poly2_mul_x_zero]
          have h := hu01 0 (j + 1)
          rw [poly2_mul_x_zero, poly2_mul_y_succ] at h
          exact h
        | succ i =>
          rw [poly2_mul_x_succ]
          have h := hu01 (i + 1) (j + 1)
          rw [poly2_mul_x_succ, poly2_mul_y_succ] at h
          exact h

lemma skyscraper_projRes2 : Nonempty (ProjRes Poly2Ring Skyscraper2Mod 2) :=
  ⟨ProjRes.step isProj_poly2Mod skyscraperSES
    (ProjRes.step (isProj_free Poly2Ring 2) koszulSES
      (ProjRes.base isProj_poly2Mod (isoRefl Poly2Mod)))⟩

lemma poly2_mul_10_of_c00_false (p q : Poly2) (hq : q.coeff 0 0 = false) :
    (Poly2.mul p q).coeff 1 0 = (p.coeff 0 0 && q.coeff 1 0) := by
  simp only [Poly2.mul, foldXor, hq]
  cases p.coeff 0 0 <;> cases q.coeff 1 0 <;> cases p.coeff 1 0 <;> rfl

lemma poly2_mul_01_of_c00_false (p q : Poly2) (hq : q.coeff 0 0 = false) :
    (Poly2.mul p q).coeff 0 1 = (p.coeff 0 0 && q.coeff 0 1) := by
  simp only [Poly2.mul, foldXor, hq]
  cases p.coeff 0 0 <;> cases q.coeff 0 1 <;> cases p.coeff 0 1 <;> rfl

lemma maxIdeal_not_free (k : Nat) :
    ¬ Nonempty (ModIso Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring k)) := by
  intro ⟨e⟩
  match k with
  | 0 =>
    let xElem : MaxIdeal2Mod.C := ⟨Poly2.x, rfl⟩
    have h0 : e.toHom.toFun xElem = e.toHom.toFun MaxIdeal2Mod.zero :=
      funext (fun i => Fin.elim0 i)
    have h1 := congrArg e.invHom.toFun h0
    rw [e.left_inv, e.left_inv] at h1
    have hc := congrArg (fun p => p.1.coeff 1 0) h1
    exact Bool.noConfusion hc
  | 1 =>
    let oneF : (FreeMod Poly2Ring 1).C := fun _ => Poly2.one
    let g : MaxIdeal2Mod.C := e.invHom.toFun oneF
    let xElem : MaxIdeal2Mod.C := ⟨Poly2.x, rfl⟩
    let yElem : MaxIdeal2Mod.C := ⟨Poly2.y, rfl⟩
    let a : (FreeMod Poly2Ring 1).C := e.toHom.toFun xElem
    let b : (FreeMod Poly2Ring 1).C := e.toHom.toFun yElem
    let a0 : Poly2 := a ⟨0, Nat.zero_lt_one⟩
    let b0 : Poly2 := b ⟨0, Nat.zero_lt_one⟩
    have ha_smul : a = (FreeMod Poly2Ring 1).smul a0 oneF := by
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi
      exact (ring_mul_one Poly2Ring a0).symm
    have hb_smul : b = (FreeMod Poly2Ring 1).smul b0 oneF := by
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi
      exact (ring_mul_one Poly2Ring b0).symm
    have hx : Poly2.x = Poly2.mul a0 g.1 := by
      have h1 := (e.left_inv xElem).symm.trans (congrArg e.invHom.toFun ha_smul)
      have h2 := h1.trans (e.invHom.map_smul a0 oneF)
      exact congrArg Subtype.val h2
    have hy : Poly2.y = Poly2.mul b0 g.1 := by
      have h1 := (e.left_inv yElem).symm.trans (congrArg e.invHom.toFun hb_smul)
      have h2 := h1.trans (e.invHom.map_smul b0 oneF)
      exact congrArg Subtype.val h2
    have hx10 : Poly2.x.coeff 1 0 = (a0.coeff 0 0 && g.1.coeff 1 0) :=
      (congrArg (fun p => p.coeff 1 0) hx).trans (poly2_mul_10_of_c00_false a0 g.1 g.2)
    have hy01 : Poly2.y.coeff 0 1 = (b0.coeff 0 0 && g.1.coeff 0 1) :=
      (congrArg (fun p => p.coeff 0 1) hy).trans (poly2_mul_01_of_c00_false b0 g.1 g.2)
    have hx01 : Poly2.x.coeff 0 1 = (a0.coeff 0 0 && g.1.coeff 0 1) :=
      (congrArg (fun p => p.coeff 0 1) hx).trans (poly2_mul_01_of_c00_false a0 g.1 g.2)
    have ha0 : a0.coeff 0 0 = true := by
      change true = (a0.coeff 0 0 && g.1.coeff 1 0) at hx10
      cases h : a0.coeff 0 0 <;> simp [h] at hx10
      rfl
    have hg01 : g.1.coeff 0 1 = true := by
      change true = (b0.coeff 0 0 && g.1.coeff 0 1) at hy01
      cases h : g.1.coeff 0 1 <;> simp [h] at hy01
      rfl
    change false = (a0.coeff 0 0 && g.1.coeff 0 1) at hx01
    rw [ha0, hg01] at hx01
    exact Bool.noConfusion hx01
  | k + 2 =>
    let e0 : (FreeMod Poly2Ring (k + 2)).C := fun i => if i.val == 0 then Poly2.one else Poly2.zero
    let e1 : (FreeMod Poly2Ring (k + 2)).C := fun i => if i.val == 1 then Poly2.one else Poly2.zero
    let u : { p : Poly2 // p.coeff 0 0 = false } := e.invHom.toFun e0
    let v : { p : Poly2 // p.coeff 0 0 = false } := e.invHom.toFun e1
    have huv : MaxIdeal2Mod.smul u.1 v = MaxIdeal2Mod.smul v.1 u :=
      Subtype.ext (Poly2Ring.mul_comm u.1 v.1)
    have hL : e.toHom.toFun (MaxIdeal2Mod.smul u.1 v) = (FreeMod Poly2Ring (k + 2)).smul u.1 e1 := by
      rw [e.toHom.map_smul u.1 v, e.right_inv]
    have hR : e.toHom.toFun (MaxIdeal2Mod.smul v.1 u) = (FreeMod Poly2Ring (k + 2)).smul v.1 e0 := by
      rw [e.toHom.map_smul v.1 u, e.right_inv]
    have hto : (FreeMod Poly2Ring (k + 2)).smul u.1 e1 = (FreeMod Poly2Ring (k + 2)).smul v.1 e0 :=
      hL.symm.trans ((congrArg e.toHom.toFun huv).trans hR)
    have h0 := congrArg (fun f => f ⟨0, by omega⟩) hto
    have he10 : e1 ⟨0, by omega⟩ = Poly2.zero := rfl
    have he00 : e0 ⟨0, by omega⟩ = Poly2.one := rfl
    change Poly2Ring.mul u.1 (e1 ⟨0, by omega⟩) = Poly2Ring.mul v.1 (e0 ⟨0, by omega⟩) at h0
    rw [he10, he00] at h0
    change Poly2Ring.mul u.1 Poly2Ring.zero = Poly2Ring.mul v.1 Poly2Ring.one at h0
    rw [ring_mul_zero Poly2Ring u.1, ring_mul_one Poly2Ring v.1] at h0
    have hv0 : v = MaxIdeal2Mod.zero := Subtype.ext h0.symm
    have he1z : e1 = (FreeMod Poly2Ring (k + 2)).zero :=
      (e.right_inv e1).symm.trans ((congrArg e.toHom.toFun hv0).trans (hom_map_zero e.toHom))
    have h1 := congrArg (fun f => (f ⟨1, by omega⟩).coeff 0 0) he1z
    exact Bool.noConfusion h1

end OMA.P_mo_71997

theorem OMA.solution : type_of% @OMA.S_mo_71997.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R M P P' K K'
    exact OMA.P_mo_71997.schanuel_lemma
  · exact OMA.P_mo_71997.projRes_partialProjRes
  · exact OMA.P_mo_71997.globalDim_partialProjRes
  · exact OMA.P_mo_71997.coh_locFreeRes
  · exact ⟨⟨OMA.P_mo_71997.emptyCohSheafData0⟩,
      OMA.P_mo_71997.zmod2_projRes1,
      OMA.P_mo_71997.zmod2_not_proj⟩
  · exact ⟨OMA.P_mo_71997.skyscraper_projRes2, OMA.P_mo_71997.maxIdeal_not_free⟩
