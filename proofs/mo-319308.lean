import OMAStatements.S_mo_319308
import Mathlib

open OMA.S_mo_319308

namespace OMA.P_mo_319308

lemma cancel' {G : Type} [AddGroup G] (m : G) (h : m = m + m) : m = 0 := by
  have := congrArg (fun t => -m + t) h
  simp only [neg_add_cancel, neg_add_cancel_left] at this
  exact this.symm

instance instZS (S : CDGA) : Zero S.carrier := ⟨S.zero⟩
instance instAS (S : CDGA) : Add S.carrier := ⟨S.add⟩
instance instNS (S : CDGA) : Neg S.carrier := ⟨S.neg⟩
instance instZM (S : CDGA) (M : DGModule S) : Zero M.carrier := ⟨M.zero⟩
instance instAM (S : CDGA) (M : DGModule S) : Add M.carrier := ⟨M.add⟩
instance instNM (S : CDGA) (M : DGModule S) : Neg M.carrier := ⟨M.neg⟩

instance instACG (S : CDGA) : AddCommGroup S.carrier where
  add_assoc := S.add_assoc
  zero_add := S.zero_add
  add_zero := S.add_zero
  add_comm := S.add_comm
  neg_add_cancel := S.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRingS (S : CDGA) : Ring S.carrier :=
  { instACG S with
    mul := S.mul
    one := S.one
    mul_assoc := S.mul_assoc
    one_mul := S.one_mul
    mul_one := S.mul_one
    left_distrib := S.left_distrib
    right_distrib := S.right_distrib
    zero_mul := fun a => cancel' (S.mul S.zero a) (by
      have h := S.right_distrib S.zero S.zero a
      rw [S.zero_add] at h
      exact h)
    mul_zero := fun a => cancel' (S.mul a S.zero) (by
      have h := S.left_distrib a S.zero S.zero
      rw [S.zero_add] at h
      exact h) }

instance instACGM (S : CDGA) (M : DGModule S) : AddCommGroup M.carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel := M.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModM (S : CDGA) (M : DGModule S) : Module S.carrier M.carrier where
  smul := M.smul
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_zero := fun r => cancel' (M.smul r M.zero) (by
      have h := M.smul_add r M.zero M.zero
      rw [M.zero_add] at h
      exact h)
  smul_add := M.smul_add
  add_smul := M.add_smul
  zero_smul := fun x => cancel' (M.smul S.zero x) (by
      have h := M.add_smul S.zero S.zero x
      rw [S.zero_add] at h
      exact h)

@[simp] lemma b_add (S : CDGA) (a b : S.carrier) : S.add a b = a + b := rfl
@[simp] lemma b_zero (S : CDGA) : S.zero = 0 := rfl
@[simp] lemma b_neg (S : CDGA) (a : S.carrier) : S.neg a = -a := rfl
@[simp] lemma b_mul (S : CDGA) (a b : S.carrier) : S.mul a b = a * b := rfl
@[simp] lemma b_one (S : CDGA) : S.one = 1 := rfl
@[simp] lemma m_add (S : CDGA) (M : DGModule S) (a b : M.carrier) : M.add a b = a + b := rfl
@[simp] lemma m_zero (S : CDGA) (M : DGModule S) : M.zero = 0 := rfl
@[simp] lemma m_neg (S : CDGA) (M : DGModule S) (a : M.carrier) : M.neg a = -a := rfl
@[simp] lemma m_smul (S : CDGA) (M : DGModule S) (r : S.carrier) (a : M.carrier) :
    M.smul r a = r • a := rfl

lemma d0 (S : CDGA) : S.d 0 = 0 := cancel' _ (by
  have h := S.d_add S.zero S.zero
  rw [S.zero_add] at h
  exact h)
lemma dadd (S : CDGA) (a b : S.carrier) : S.d (a + b) = S.d a + S.d b := S.d_add a b
lemma eps0 (S : CDGA) : S.eps 0 = 0 := S.eps_zero
lemma epsadd (S : CDGA) (a b : S.carrier) : S.eps (a + b) = S.eps a + S.eps b := S.eps_add a b
lemma epsmul (S : CDGA) (a b : S.carrier) : S.eps (a * b) = S.eps a * S.eps b := S.eps_mul a b
lemma eps1 (S : CDGA) : S.eps 1 = 1 := S.eps_one
lemma epsinv (S : CDGA) (a : S.carrier) : S.eps (S.eps a) = a := S.eps_invol a
lemma dsq (S : CDGA) (a : S.carrier) : S.d (S.d a) = 0 := S.d_sq a
lemma deps (S : CDGA) (a : S.carrier) : S.d (S.eps a) = -S.eps (S.d a) := S.d_eps a
lemma leib (S : CDGA) (a b : S.carrier) : S.d (a * b) = S.d a * b + S.eps a * S.d b :=
  S.leibniz a b
lemma d1 (S : CDGA) : S.d 1 = 0 := by
  have h := leib S 1 1
  simp only [mul_one, one_mul, eps1] at h
  exact cancel' _ h
lemma mdadd (S : CDGA) (M : DGModule S) (a b : M.carrier) : M.d (a + b) = M.d a + M.d b :=
  M.d_add a b
lemma mleib (S : CDGA) (M : DGModule S) (r : S.carrier) (x : M.carrier) :
    M.d (r • x) = S.d r • x + S.eps r • M.d x := M.leibniz r x

lemma epsH (S : CDGA) (n : Nat) (a : S.carrier) (h : S.IsHomog n a) :
    S.IsHomog n (S.eps a) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [S.eps_homog_even n a hn h]; exact h
  · rw [S.eps_homog_odd n a hn h]; exact S.neg_homog n a h

lemma part1 (S : CDGA) (M N : DGModule S) (f : DGModHom M N) (n : Nat) :
    (∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x)) ∧
    (∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x)) ∧
    (∀ x y, ModCohomologous M n x y → ModCohomologous N n (f.toFun x) (f.toFun y)) := by
  have f0 : f.toFun M.zero = N.zero := cancel' (f.toFun M.zero) (by
    have h := f.map_add M.zero M.zero
    rw [M.zero_add] at h
    exact h)
  have fneg : ∀ x, f.toFun (M.neg x) = N.neg (f.toFun x) := fun x => by
    have h := f.map_add (M.neg x) x
    rw [M.neg_add_cancel, f0] at h
    exact eq_neg_of_add_eq_zero_left (a := f.toFun (M.neg x)) (b := f.toFun x) h.symm
  have hcoc : ∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x) := by
    rintro x ⟨hx, hd⟩
    refine ⟨f.map_homog n x hx, ?_⟩
    rw [← f.map_d, hd, f0]
  have hcob : ∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x) := by
    rintro x ⟨hx, ⟨hn, rfl⟩ | ⟨k, hk, y, hy, rfl⟩⟩
    · exact ⟨f.map_homog n _ hx, Or.inl ⟨hn, f0⟩⟩
    · exact ⟨f.map_homog n _ hx, Or.inr ⟨k, hk, f.toFun y, f.map_homog k y hy, (f.map_d y).symm⟩⟩
  refine ⟨hcoc, hcob, ?_⟩
  rintro x y ⟨hx, hy, hc⟩
  refine ⟨hcoc x hx, hcoc y hy, ?_⟩
  have := hcob _ hc
  rwa [f.map_add, fneg] at this

lemma part2 (S : CDGA) (M : DGModule S) (p q : Nat) (a a' : S.carrier) (x x' : M.carrier)
    (ha : CDGACohomologous S p a a') (hx : ModCohomologous M q x x') :
    ModCohomologous M (p + q) (M.smul a x) (M.smul a' x') := by
  obtain ⟨⟨ha1, ha2⟩, ⟨ha'1, ha'2⟩, -, hc⟩ := ha
  obtain ⟨⟨hx1, hx2⟩, ⟨hx'1, hx'2⟩, -, hcx⟩ := hx
  simp only [b_add, b_zero, b_neg, m_add, m_zero, m_neg, m_smul] at *
  have hcoc : ∀ (r : S.carrier) (z : M.carrier), S.IsHomog p r → S.d r = 0 → M.IsHomog q z →
      M.d z = 0 → IsModCocycle M (p + q) (M.smul r z) := fun r z h1 h2 h3 h4 =>
    ⟨M.smul_homog p q r z h1 h3, by
      simp only [m_smul, m_zero]
      rw [mleib, h2, h4, zero_smul, smul_zero, add_zero]⟩
  refine ⟨hcoc a x ha1 ha2 hx1 hx2, hcoc a' x' ha'1 ha'2 hx'1 hx'2,
    M.add_homog _ _ _ (M.smul_homog _ _ _ _ ha1 hx1)
      (M.neg_homog _ _ (M.smul_homog _ _ _ _ ha'1 hx'1)), ?_⟩
  simp only [m_add, m_zero, m_neg, m_smul]
  rcases hc with ⟨hp, hz⟩ | ⟨k, hk, b, hb, hdb⟩ <;>
    rcases hcx with ⟨hq, hzx⟩ | ⟨l, hl, y, hy, hdy⟩
  · left
    refine ⟨by omega, ?_⟩
    rw [add_neg_eq_zero.mp hz, add_neg_eq_zero.mp hzx, add_neg_cancel]
  · right
    refine ⟨p + l, by omega, S.eps a' • y, M.smul_homog p l _ y (epsH S p a' ha'1) hy, ?_⟩
    rw [mleib, deps, ha'2, epsinv, hdy, eps0, add_neg_eq_zero.mp hz]
    simp only [neg_zero, zero_smul, zero_add, smul_add, smul_neg]
  · right
    refine ⟨k + q, by omega, b • x, M.smul_homog k q b x hb hx1, ?_⟩
    rw [mleib, hdb, hx2, smul_zero, add_zero, add_neg_eq_zero.mp hzx, add_smul, neg_smul]
  · right
    have h2 := M.smul_homog p l _ y (epsH S p a' ha'1) hy
    rw [show p + l = k + q by omega] at h2
    refine ⟨k + q, by omega, b • x + S.eps a' • y,
      M.add_homog _ _ _ (M.smul_homog k q b x hb hx1) h2, ?_⟩
    rw [mdadd, mleib, mleib, hdb, hx2, deps, ha'2, epsinv, hdy, eps0]
    simp only [smul_zero, add_zero, neg_zero, zero_smul, zero_add, add_smul, smul_add,
      neg_smul, smul_neg]
    abel

lemma DD (S : CDGA) (e : S.carrier) (x : S.carrier × S.carrier) :
    twistedS1Diff S e (twistedS1Diff S e x) = (x.2 * S.d e, 0) := by
  refine Prod.ext ?_ ?_
  · simp only [twistedS1Diff, b_add, b_mul]
    rw [dadd, dsq, leib, deps, epsinv, neg_mul]
    abel
  · simp only [twistedS1Diff]
    exact dsq S _

lemma th0 {S : CDGA} {x : S.carrier × S.carrier} (h : twistedS1Homog S 0 x) :
    S.IsHomog 0 x.1 ∧ x.2 = S.zero := by
  rcases h with ⟨h1, ⟨_, h2⟩ | ⟨k, hk, _⟩⟩
  · exact ⟨h1, h2⟩
  · omega

lemma thS {S : CDGA} {k : Nat} {x : S.carrier × S.carrier} (h : twistedS1Homog S (k + 1) x) :
    S.IsHomog (k + 1) x.1 ∧ S.IsHomog k x.2 := by
  rcases h with ⟨h1, ⟨hk, _⟩ | ⟨j, hj, h2⟩⟩
  · omega
  · obtain rfl : k = j := by omega
    exact ⟨h1, h2⟩

lemma th0' {S : CDGA} {x : S.carrier × S.carrier} (h1 : S.IsHomog 0 x.1) (h2 : x.2 = S.zero) :
    twistedS1Homog S 0 x := ⟨h1, Or.inl ⟨rfl, h2⟩⟩

lemma thS' {S : CDGA} {k : Nat} {x : S.carrier × S.carrier} (h1 : S.IsHomog (k + 1) x.1)
    (h2 : S.IsHomog k x.2) : twistedS1Homog S (k + 1) x := ⟨h1, Or.inr ⟨k, rfl, h2⟩⟩

def bundle (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e) (hd : S.d e = S.zero) :
    DGModule S where
  carrier := S.carrier × S.carrier
  zero := (S.zero, S.zero)
  add := fun x y => (S.add x.1 y.1, S.add x.2 y.2)
  neg := fun x => (S.neg x.1, S.neg x.2)
  smul := fun r x => (S.mul r x.1, S.mul r x.2)
  d := twistedS1Diff S e
  IsHomog := twistedS1Homog S
  add_assoc := fun x y z => Prod.ext (S.add_assoc _ _ _) (S.add_assoc _ _ _)
  zero_add := fun x => Prod.ext (S.zero_add _) (S.zero_add _)
  add_zero := fun x => Prod.ext (S.add_zero _) (S.add_zero _)
  add_comm := fun x y => Prod.ext (S.add_comm _ _) (S.add_comm _ _)
  neg_add_cancel := fun x => Prod.ext (S.neg_add_cancel _) (S.neg_add_cancel _)
  smul_add := fun r x y => Prod.ext (S.left_distrib _ _ _) (S.left_distrib _ _ _)
  add_smul := fun r s x => Prod.ext (S.right_distrib _ _ _) (S.right_distrib _ _ _)
  mul_smul := fun r s x => Prod.ext (S.mul_assoc _ _ _) (S.mul_assoc _ _ _)
  one_smul := fun x => Prod.ext (S.one_mul _) (S.one_mul _)
  d_add := fun x y => by
    refine Prod.ext ?_ ?_
    · simp only [twistedS1Diff, b_add, b_mul]
      rw [dadd, epsadd, add_mul]
      abel
    · simp only [twistedS1Diff, b_add]
      exact dadd S _ _
  d_sq := fun x => by
    rw [DD, hd]
    simp
  leibniz := fun r x => by
    refine Prod.ext ?_ ?_
    · simp only [twistedS1Diff, b_add, b_mul]
      rw [leib, epsmul]
      noncomm_ring
    · simp only [twistedS1Diff, b_add, b_mul]
      exact leib S _ _
  zero_homog := fun n => by
    cases n with
    | zero => exact th0' (S.zero_homog 0) rfl
    | succ k => exact thS' (S.zero_homog _) (S.zero_homog k)
  add_homog := fun n x y hx hy => by
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := th0 hx
      obtain ⟨h3, h4⟩ := th0 hy
      exact th0' (S.add_homog 0 _ _ h1 h3)
        (by show S.add x.2 y.2 = S.zero; rw [h2, h4, S.zero_add])
    | succ k =>
      obtain ⟨h1, h2⟩ := thS hx
      obtain ⟨h3, h4⟩ := thS hy
      exact thS' (S.add_homog _ _ _ h1 h3) (S.add_homog k _ _ h2 h4)
  neg_homog := fun n x hx => by
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := th0 hx
      exact th0' (S.neg_homog 0 _ h1) (by show S.neg x.2 = S.zero; rw [h2]; simp)
    | succ k =>
      obtain ⟨h1, h2⟩ := thS hx
      exact thS' (S.neg_homog _ _ h1) (S.neg_homog k _ h2)
  smul_homog := fun p q r x hr hx => by
    cases q with
    | zero =>
      obtain ⟨h1, h2⟩ := th0 hx
      have hz : S.mul r x.2 = S.zero := by rw [h2]; simp
      cases p with
      | zero => exact th0' (S.mul_homog 0 0 _ _ hr h1) hz
      | succ k =>
        exact thS' (S.mul_homog (k + 1) 0 _ _ hr h1)
          (by show S.IsHomog k (S.mul r x.2); rw [hz]; exact S.zero_homog k)
    | succ l =>
      obtain ⟨h1, h2⟩ := thS hx
      exact thS' (k := p + l) (S.mul_homog p (l + 1) _ _ hr h1) (S.mul_homog p l _ _ hr h2)
  d_homog := fun n x hx => by
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := th0 hx
      refine thS' (k := 0) ?_ ?_
      · show S.IsHomog 1 (S.add (S.d x.1) (S.mul (S.eps x.2) e))
        rw [h2, S.eps_zero]
        have : S.mul S.zero e = S.zero := by simp
        rw [this, S.add_zero]
        exact S.d_homog 0 _ h1
      · show S.IsHomog 0 (S.d x.2)
        rw [h2]
        have : S.d S.zero = S.zero := d0 S
        rw [this]
        exact S.zero_homog 0
    | succ k =>
      obtain ⟨h1, h2⟩ := thS hx
      refine thS' (k := k + 1) ?_ ?_
      · show S.IsHomog (k + 1 + 1) (S.add (S.d x.1) (S.mul (S.eps x.2) e))
        exact S.add_homog _ _ _ (S.d_homog _ _ h1) (S.mul_homog k 2 _ _ (epsH S k _ h2) he)
      · exact S.d_homog k _ h2

lemma bundle_is (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e) (hd : S.d e = S.zero) :
    IsTwistedS1Bundle S e (bundle S e he hd) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

lemma part3 (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e) :
    ((∀ x, twistedS1Diff S e (twistedS1Diff S e x) = (S.zero, S.zero)) ↔ S.d e = S.zero) ∧
      (S.d e = S.zero → ∃ M : DGModule S, IsTwistedS1Bundle S e M) := by
  refine ⟨⟨fun h => ?_, fun h x => ?_⟩, fun hd => ⟨bundle S e he hd, bundle_is S e he hd⟩⟩
  · have := congrArg Prod.fst (h (S.zero, S.one))
    rw [DD] at this
    simpa using this
  · rw [DD, h]
    simp

lemma gauge (S : CDGA) (e1 e2 : S.carrier) (h1 : IsCDGACocycle S 2 e1)
    (h2 : IsCDGACocycle S 2 e2) :
    (∃ c, S.IsHomog 1 c ∧
        ∀ x, twistedS1Diff S e2 (gaugeMap S c x) = gaugeMap S c (twistedS1Diff S e1 x)) ↔
      CDGACohomologous S 2 e1 e2 := by
  constructor
  · rintro ⟨c, hc, h⟩
    have := congrArg Prod.fst (h (S.zero, S.one))
    simp only [twistedS1Diff, gaugeMap, b_add, b_mul, b_zero, b_one] at this
    simp only [zero_add, one_mul, eps1, d0, d1, zero_mul, add_zero] at this
    refine ⟨h1, h2, S.add_homog 2 _ _ h1.1 (S.neg_homog 2 _ h2.1), Or.inr ⟨1, rfl, c, hc, ?_⟩⟩
    simp only [b_add, b_neg]
    rw [← this]
    abel
  · rintro ⟨-, -, -, ⟨h, -⟩ | ⟨k, hk, b, hb, hdb⟩⟩
    · exact absurd h (by decide)
    · obtain rfl : k = 1 := by omega
      refine ⟨b, hb, fun x => Prod.ext ?_ ?_⟩
      · simp only [twistedS1Diff, gaugeMap, b_add, b_mul, b_neg] at hdb ⊢
        rw [dadd, leib, hdb, mul_add, mul_neg]
        abel
      · rfl

def ad4 (x y : Bool × Bool) : Bool × Bool := (xor x.1 y.1, xor x.2 y.2)
def mu4 (x y : Bool × Bool) : Bool × Bool := (x.1 && y.1, xor (x.1 && y.2) (x.2 && y.1))

def S4 : CDGA where
  carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add := ad4
  neg := fun x => x
  mul := mu4
  d := fun _ => (false, false)
  eps := fun x => x
  IsHomog := fun n x => (x.1 = false ∨ n = 0) ∧ (x.2 = false ∨ n = 2)
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  eps_zero := rfl
  eps_one := rfl
  eps_add := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_invol := fun _ => rfl
  d_add := fun _ _ => rfl
  d_sq := fun _ => rfl
  d_eps := fun _ => rfl
  leibniz := by decide
  zero_homog := fun _ => ⟨Or.inl rfl, Or.inl rfl⟩
  one_homog := ⟨Or.inr rfl, Or.inl rfl⟩
  add_homog := fun n a b ha hb => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩ <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [ad4]
  neg_homog := fun _ _ ha => ha
  mul_homog := fun p q a b ha hb => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩ <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [mu4] <;>
      omega
  d_homog := fun _ _ _ => ⟨Or.inl rfl, Or.inl rfl⟩
  eps_homog_even := fun _ _ _ _ => rfl
  eps_homog_odd := fun _ _ _ _ => rfl
  graded_comm := fun p q a b _ _ => by
    have hc : mu4 a b = mu4 b a := by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    split <;> exact hc

def X4 : S4.carrier := (false, true)
lemma S4h2 : S4.IsHomog 2 X4 := ⟨Or.inl rfl, Or.inr rfl⟩
lemma S4z2 : S4.IsHomog 2 S4.zero := S4.zero_homog 2

def M0 : DGModule S4 := bundle S4 S4.zero S4z2 rfl
def Mx : DGModule S4 := bundle S4 X4 S4h2 rfl

lemma S4h1 (x : S4.carrier) (h : S4.IsHomog 1 x) : x = S4.zero := by
  obtain ⟨a, b⟩ := x
  have h' : (a = false ∨ 1 = 0) ∧ (b = false ∨ 1 = 2) := h
  rcases h' with ⟨rfl | h1, rfl | h2⟩
  · rfl
  all_goals (exfalso; omega)

lemma Mx_h2 : ∀ m, IsModCocycle Mx 2 m → IsModCoboundary Mx 2 m := by
  rintro ⟨⟨a1, a2⟩, b⟩ ⟨hh, -⟩
  have hh' : twistedS1Homog S4 2 ((a1, a2), b) := hh
  obtain ⟨hA, hB⟩ := thS (k := 1) hh'
  have ha1 : a1 = false := by
    have h' : (a1 = false ∨ 2 = 0) ∧ (a2 = false ∨ 2 = 2) := hA
    rcases h'.1 with h | h
    · exact h
    · exact absurd h (by decide)
  have hb : b = S4.zero := S4h1 b hB
  subst ha1 hb
  refine ⟨hh, Or.inr ⟨1, rfl, ((false, false), (a2, false)), ?_, ?_⟩⟩
  · exact thS' (k := 0) ⟨Or.inl rfl, Or.inl rfl⟩ ⟨Or.inr rfl, Or.inl rfl⟩
  · cases a2 <;> rfl

def m0 : M0.carrier := ((false, true), (false, false))

lemma m0_coc : IsModCocycle M0 2 m0 :=
  ⟨thS' (k := 1) ⟨Or.inl rfl, Or.inr rfl⟩ ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩

lemma m0_ncob : ¬ IsModCoboundary M0 2 m0 := by
  rintro ⟨-, ⟨h, -⟩ | ⟨k, -, ⟨y1, ⟨c1, c2⟩⟩, -, hdy⟩⟩
  · exact absurd h (by decide)
  · have := congrArg (fun z : (Bool × Bool) × (Bool × Bool) => z.1.2) hdy
    cases c1 <;> cases c2 <;> exact Bool.false_ne_true this

end OMA.P_mo_319308

open OMA.P_mo_319308

theorem OMA.solution : type_of% @OMA.S_mo_319308.main := by
  refine ⟨fun S M N f n => part1 S M N f n,
    fun S M p q a a' x x' ha hx => part2 S M p q a a' x x' ha hx,
    fun S e he => part3 S e he, fun S e1 e2 h1 h2 => gauge S e1 e2 h1 h2, ?_⟩
  exact ⟨S4, X4, M0, Mx, ⟨S4h2, rfl⟩, bundle_is S4 S4.zero S4z2 rfl, bundle_is S4 X4 S4h2 rfl,
    Mx_h2, ⟨m0, m0_coc, m0_ncob⟩,
    fun f => ⟨m0, m0_coc, m0_ncob, Mx_h2 _ ((part1 S4 M0 Mx f 2).1 m0 m0_coc)⟩⟩
