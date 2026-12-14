import OMAStatements.S_mo_480928
import Mathlib.Algebra.Group.Units.Basic

open OMA.S_mo_480928

namespace OMA.P_mo_480928

theorem ideal_eq {K : TTCat} {I J : ThickTensorIdeal K}
    (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  have he : I.mem = J.mem := funext fun a => propext (h a)
  cases I
  cases J
  cases he
  rfl

theorem prime_eq {K : TTCat} {P Q : PrimeIdeal K}
    (h : ∀ a, P.ideal.mem a ↔ Q.ideal.mem a) : P = Q := by
  have he : P.ideal = Q.ideal := ideal_eq h
  cases P
  cases Q
  cases he
  rfl

def supportPrime {K : TTCat} {X : Type} (S : SupportData K X) (x : X) : PrimeIdeal K :=
  ⟨⟨fun a => S.vanish a x, S.vanish_zero x,
    fun a => (S.vanish_shift a x).2,
    fun a ha => (S.vanish_shift (K.unshift a) x).1 (by rwa [K.shift_unshift]),
    fun a b c => S.vanish_cone a b c x,
    fun a b h => ((S.vanish_biproduct a b x).1 h).1,
    fun a b h => ((S.vanish_biproduct a b x).1 h).2,
    fun a b ha hb => (S.vanish_biproduct a b x).2 ⟨ha, hb⟩,
    fun a b ha => (S.vanish_tensor a b x).2 (Or.inl ha)⟩,
    S.vanish_one x, fun a b => (S.vanish_tensor a b x).1⟩

def pullPrime {K L : TTCat} (F : TTFunctor K L) (P : PrimeIdeal L) : PrimeIdeal K :=
  ⟨{
    mem := fun a => P.ideal.mem (F.map a)
    mem_zero := by rw [F.map_zero]; exact P.ideal.mem_zero
    mem_shift := fun a h => by rw [F.map_shift]; exact P.ideal.mem_shift _ h
    mem_unshift := fun a h => by rw [F.map_unshift]; exact P.ideal.mem_unshift _ h
    mem_cone := fun a b c h => P.ideal.mem_cone _ _ _ (F.map_cone a b c h)
    mem_summand_left := fun a b h => P.ideal.mem_summand_left _ _ (by rwa [← F.map_biproduct])
    mem_summand_right := fun a b h => P.ideal.mem_summand_right _ _ (by rwa [← F.map_biproduct])
    mem_biproduct := fun a b ha hb => by rw [F.map_biproduct]; exact P.ideal.mem_biproduct _ _ ha hb
    mem_tensor := fun a b h => by rw [F.map_tensor]; exact P.ideal.mem_tensor _ _ h },
    by change ¬ P.ideal.mem (F.map K.one); rw [F.map_one]; exact P.proper,
    fun a b h => P.prime _ _ (by rwa [← F.map_tensor])⟩

theorem suspension (K : TTCat) :
    ∃ φ : Int → PicardElem K,
      (∀ n, (φ n).obj = shiftInt K n K.one) ∧
      ∀ m n, (φ (m + n)).obj = (picMul K (φ m) (φ n)).obj := by
  letI : CommMonoid K.Obj :=
    { mul := K.tensor, one := K.one, mul_assoc := K.tensor_assoc,
      one_mul := K.tensor_one_left, mul_one := fun a => (K.tensor_comm a K.one).trans (K.tensor_one_left a),
      mul_comm := K.tensor_comm }
  have hs (a : K.Obj) : K.tensor (K.shift K.one) a = K.shift a := by
    rw [K.tensor_shift_left, K.tensor_one_left]
  have hu (a : K.Obj) : K.tensor (K.unshift K.one) a = K.unshift a := by
    have h := K.tensor_shift_left (K.unshift K.one) a
    rw [K.shift_unshift, K.tensor_one_left] at h
    have hh := congrArg K.unshift h
    rw [K.unshift_shift] at hh
    exact hh.symm
  let u : K.Objˣ := ⟨K.shift K.one, K.unshift K.one, (hs _).trans (K.shift_unshift _),
    (hu _).trans (K.unshift_shift _)⟩
  let φ (n : Int) : PicardElem K := ⟨(u ^ n : K.Objˣ).val, (u ^ n : K.Objˣ).inv, (u ^ n).val_inv⟩
  have hn (n : Nat) : (u ^ n : K.Objˣ).val = shiftNat K n K.one := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Units.val_mul, ih]
      exact hs _
  have hp (n : Nat) : (u⁻¹ ^ n : K.Objˣ).val = unshiftNat K n K.one := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Units.val_mul, ih]
      exact hu _
  refine ⟨φ, ?_, fun m n => congrArg Units.val (zpow_add u m n)⟩
  intro n
  cases n with
  | ofNat n =>
    change (u ^ (n : Int) : K.Objˣ).val = _
    rw [zpow_natCast]
    exact hn n
  | negSucc n =>
    change (u ^ (Int.negSucc n) : K.Objˣ).val = _
    rw [zpow_negSucc, ← inv_pow]
    exact hp (n + 1)

structure Obj where
  l : Bool
  r : Bool
  m : Int
  n : Int

def zero : Obj := ⟨false, false, 0, 0⟩
def one : Obj := ⟨true, true, 0, 0⟩
def left : Obj := ⟨true, false, 0, 0⟩
def right : Obj := ⟨false, true, 0, 0⟩
def mul (a b : Obj) : Obj := ⟨a.l && b.l, a.r && b.r, a.m + b.m, a.n + b.n⟩
def sum (a b : Obj) : Obj := ⟨a.l || b.l, a.r || b.r, 0, 0⟩

abbrev exampleCat : TTCat :=
  ⟨Obj, zero, one, id, id, fun _ => rfl, fun _ => rfl, sum, mul,
    fun a b c => by simp [mul, Bool.and_assoc, Int.add_assoc],
    fun a b => by simp [mul, Bool.and_comm, Int.add_comm],
    fun a => by cases a; simp [mul, one], fun _ _ => rfl, fun _ _ _ => False⟩

def mkPrime (f : Obj → Bool) (hz : f zero = false) (ho : f one = true)
    (hs : ∀ a b, f (sum a b) = (f a || f b))
    (hm : ∀ a b, f (mul a b) = (f a && f b)) : PrimeIdeal exampleCat :=
  ⟨⟨fun a => f a = false, hz, fun _ h => h, fun _ h => h, fun _ _ _ h => h.elim,
    fun a b h => by change f (sum a b) = false at h; rw [hs] at h; simp_all,
    fun a b h => by change f (sum a b) = false at h; rw [hs] at h; simp_all,
    fun a b ha hb => by change f (sum a b) = false; rw [hs, ha, hb]; rfl,
    fun a b h => by change f (mul a b) = false; rw [hm, h]; rfl⟩,
    by change f one ≠ false; simp [ho],
    fun a b h => by change f (mul a b) = false at h; rw [hm] at h; exact Bool.and_eq_false_iff.mp h⟩

def P₀ : PrimeIdeal exampleCat := mkPrime Obj.l rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
def P₁ : PrimeIdeal exampleCat := mkPrime Obj.r rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem recoverLeft (P : PrimeIdeal exampleCat) (h : P.ideal.mem right) : P = P₀ := by
  have hp : ¬ P.ideal.mem left := fun hl => P.proper (P.ideal.mem_biproduct left right hl h)
  apply prime_eq
  rintro ⟨l, r, m, n⟩
  change P.ideal.mem (⟨l, r, m, n⟩ : Obj) ↔ l = false
  cases l with
  | false =>
    exact ⟨fun _ => rfl, fun _ => P.ideal.mem_tensor right ⟨false, r, m, n⟩ h |> fun ht => by
      simpa [exampleCat, mul, right, Int.add_right_neg] using ht⟩
  | true =>
    refine ⟨fun ha => (hp ?_).elim, fun h' => by cases h'⟩
    have ht := P.ideal.mem_tensor ⟨true, r, m, n⟩ ⟨true, false, -m, -n⟩ ha
    simpa [exampleCat, mul, left, Int.add_right_neg] using ht

theorem recoverRight (P : PrimeIdeal exampleCat) (h : P.ideal.mem left) : P = P₁ := by
  have hp : ¬ P.ideal.mem right := fun hr => P.proper (P.ideal.mem_biproduct left right h hr)
  apply prime_eq
  rintro ⟨l, r, m, n⟩
  change P.ideal.mem (⟨l, r, m, n⟩ : Obj) ↔ r = false
  cases r with
  | false =>
    exact ⟨fun _ => rfl, fun _ => P.ideal.mem_tensor left ⟨l, false, m, n⟩ h |> fun ht => by
      simpa [exampleCat, mul, left, Int.add_right_neg] using ht⟩
  | true =>
    refine ⟨fun ha => (hp ?_).elim, fun h' => by cases h'⟩
    have ht := P.ideal.mem_tensor ⟨l, true, m, n⟩ ⟨false, true, -m, -n⟩ ha
    simpa [exampleCat, mul, right, Int.add_right_neg] using ht

def examplePic (p : Int × Int) : PicardElem exampleCat :=
  ⟨⟨true, true, p.1, p.2⟩, ⟨true, true, -p.1, -p.2⟩, by simp [exampleCat, mul, one, Int.add_right_neg]⟩

end OMA.P_mo_480928

open OMA.P_mo_480928

theorem OMA.solution : type_of% @OMA.S_mo_480928.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    refine ⟨⟨⟨fun a P => P.ideal.mem a, fun P => P.ideal.mem_zero, fun P => P.proper,
      fun a P => ⟨fun h => by simpa only [K.unshift_shift] using P.ideal.mem_unshift _ h,
        P.ideal.mem_shift a⟩,
      fun a b P => ⟨fun h => ⟨P.ideal.mem_summand_left _ _ h, P.ideal.mem_summand_right _ _ h⟩,
        fun h => P.ideal.mem_biproduct _ _ h.1 h.2⟩,
      fun a b P => ⟨P.prime a b, fun h => h.elim (P.ideal.mem_tensor a b)
        (fun hb => by rw [K.tensor_comm]; exact P.ideal.mem_tensor b a hb)⟩,
      fun a b c P => P.ideal.mem_cone a b c⟩, fun _ _ => Iff.rfl⟩, ?_⟩
    intro X S
    exact ⟨supportPrime S, fun _ _ => Iff.rfl, fun g h =>
      funext fun x => prime_eq fun a => (h a x).symm⟩
  · intro K
    exact ⟨fun C a h P hC => (P.prime a a (h P hC)).elim id id,
      fun I C => ⟨fun h a ha P hC => h P hC a ha, fun h P hC a ha => h a ha P hC⟩,
      fun I h => ideal_eq fun a => ⟨h a, fun ha P hP => hP a ha⟩⟩
  · exact fun K L F => ⟨pullPrime F, fun _ _ => Iff.rfl⟩
  · intro K
    have full (u : PicardElem K) (P : PrimeIdeal K) : balmerSupp K u.obj P :=
      fun h => P.proper (u.mul_inv ▸ P.ideal.mem_tensor _ _ h)
    exact ⟨fun u v w => ⟨K.tensor_assoc _ _ _, K.tensor_comm _ _, K.tensor_one_left _, u.mul_inv⟩,
      full, fun u a P => ⟨fun h ha => h (by rw [K.tensor_comm]; exact P.ideal.mem_tensor _ _ ha),
        fun h hm => (P.prime _ _ hm).elim (full u P) h⟩, suspension K⟩
  · refine ⟨exampleCat, P₀, P₁, ?_, ?_, examplePic, fun _ _ => rfl, ?_, ?_⟩
    · intro h
      have hr : P₁.ideal.mem right := h ▸ (show P₀.ideal.mem right from rfl)
      cases hr
    · intro P
      exact (P.prime left right P.ideal.mem_zero).elim
        (fun h => Or.inr (recoverRight P h)) (fun h => Or.inl (recoverLeft P h))
    · intro p q h
      exact Prod.ext (congrArg Obj.m h) (congrArg Obj.n h)
    · rintro ⟨⟨l, r, m, n⟩, ⟨l', r', m', n'⟩, h⟩
      have hl : l = true := by
        have hh := congrArg Obj.l h
        change (l && l') = true at hh
        cases l <;> simp_all
      have hr : r = true := by
        have hh := congrArg Obj.r h
        change (r && r') = true at hh
        cases r <;> simp_all
      subst l
      subst r
      exact ⟨(m, n), rfl⟩
