import OMAStatements.S_mo_438198
import Mathlib.Tactic

open OMA.S_mo_438198

namespace OMA.P_mo_438198

section
variable {A : Type} (R : CommRingData A)

theorem qadd_zero (a : A) : R.add a R.zero = a := by rw [R.add_comm]; exact R.zero_add a

theorem qneg_add (a : A) : R.add (R.neg a) a = R.zero := by rw [R.add_comm]; exact R.add_neg a

theorem qeq_neg_of_add (a b : A) (h : R.add a b = R.zero) : b = R.neg a := by
  calc b = R.add b R.zero := (qadd_zero R b).symm
    _ = R.add b (R.add a (R.neg a)) := by rw [R.add_neg]
    _ = R.add (R.add b a) (R.neg a) := (R.add_assoc _ _ _).symm
    _ = R.add (R.add a b) (R.neg a) := by rw [R.add_comm b a]
    _ = R.neg a := by rw [h, R.zero_add]

theorem qeq_of_sub (a b : A) (h : R.add a (R.neg b) = R.zero) : a = b := by
  calc a = R.add a R.zero := (qadd_zero R a).symm
    _ = R.add a (R.add (R.neg b) b) := by rw [qneg_add]
    _ = R.add (R.add a (R.neg b)) b := (R.add_assoc _ _ _).symm
    _ = b := by rw [h, R.zero_add]

theorem qadd_sub_cancel (a b : A) : R.add a (R.add b (R.neg a)) = b := by
  rw [R.add_comm b, ← R.add_assoc, R.add_neg, R.zero_add]

theorem qmul_one (a : A) : R.mul a R.one = a := by rw [R.mul_comm]; exact R.one_mul a

theorem qright_distrib (a b c : A) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]

theorem qself_eq_zero (x : A) (h : R.add x x = x) : x = R.zero := by
  have h2 : R.add (R.add x x) (R.neg x) = R.add x (R.neg x) := by rw [h]
  rw [R.add_assoc, R.add_neg, qadd_zero] at h2
  exact h2

theorem qmul_zero (a : A) : R.mul a R.zero = R.zero := by
  apply qself_eq_zero R
  rw [← R.left_distrib, R.zero_add]

theorem qzero_mul (a : A) : R.mul R.zero a = R.zero := by rw [R.mul_comm]; exact qmul_zero R a

theorem qadd4 (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b c, R.add_assoc c, ← R.add_assoc]

theorem ns_succ (m : Nat) (x : A) : rNsmul R (m + 1) x = R.add (rNsmul R m x) x := rfl

theorem ns_one (x : A) : rNsmul R 1 x = x := by
  show R.add R.zero x = x
  exact R.zero_add x

theorem ns_add_n (m n : Nat) (x : A) :
    rNsmul R (m + n) x = R.add (rNsmul R m x) (rNsmul R n x) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (qadd_zero R _).symm
  | succ n ih => rw [← Nat.add_assoc, ns_succ, ih, ns_succ, R.add_assoc]

theorem ns_mul_n (m n : Nat) (x : A) : rNsmul R (m * n) x = rNsmul R m (rNsmul R n x) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, ns_add_n, ih, ns_succ]

theorem ns_zero_x (n : Nat) : rNsmul R n R.zero = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ns_succ, ih, R.zero_add]

theorem ns_add_x (n : Nat) (x y : A) :
    rNsmul R n (R.add x y) = R.add (rNsmul R n x) (rNsmul R n y) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih => rw [ns_succ, ns_succ, ns_succ, ih, qadd4]

theorem ns_mul_l (n : Nat) (a b : A) : rNsmul R n (R.mul a b) = R.mul (rNsmul R n a) b := by
  induction n with
  | zero => exact (qzero_mul R b).symm
  | succ n ih => rw [ns_succ, ns_succ, ih, qright_distrib]

theorem ns_mul_r (n : Nat) (a b : A) : rNsmul R n (R.mul a b) = R.mul a (rNsmul R n b) := by
  rw [R.mul_comm, ns_mul_l, R.mul_comm]

theorem torsion_pow (p : Nat) (h : PTorsionFree R p) (k : Nat) :
    ∀ x : A, rNsmul R (p ^ k) x = R.zero → x = R.zero := by
  induction k with
  | zero => intro x hx; rw [Nat.pow_zero, ns_one] at hx; exact hx
  | succ k ih => intro x hx; rw [Nat.pow_succ, ns_mul_n] at hx; exact h x (ih _ hx)

end

theorem hom_neg {A B : Type} {RA : CommRingData A} {RB : CommRingData B}
    (f : RingHomData RA RB) (x : A) : f.toFun (RA.neg x) = RB.neg (f.toFun x) := by
  apply qeq_neg_of_add RB
  rw [← f.map_add, RA.add_neg, f.map_zero]

theorem part1 {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
    (p n r : Nat) (I : A → Prop) (φ : TruncPoly R n r → A)
    (hp : PTorsionFree RR p)
    (hadd : ∀ P Q, φ (polyAdd RR P Q) = RA.add (φ P) (φ Q))
    (hneg : ∀ P, φ (polyNeg RR P) = RA.neg (φ P))
    (hinj : ∀ P, (∃ k, IdealPow RA I r (rNsmul RA (p ^ k) (φ P))) →
          ∃ k, polyNsmul RR (p ^ k) P = polyZero RR n r) :
    ∀ P Q, IdealPow RA I r (RA.add (φ P) (RA.neg (φ Q))) → P = Q := by
  intro P Q h
  obtain ⟨k, hk⟩ := hinj (polyAdd RR P (polyNeg RR Q))
    ⟨0, by rw [Nat.pow_zero, ns_one, hadd, hneg]; exact h⟩
  apply funext
  intro α
  have h1 : rNsmul RR (p ^ k) (RR.add (P α) (RR.neg (Q α))) = RR.zero := congrFun hk α
  exact qeq_of_sub RR _ _ (torsion_pow RR p hp k _ h1)

section
variable {A : Type} (R : CommRingData A) (I : A → Prop)

theorem ip_mul_left (c : A) (k : Nat) (x : A) (h : IdealPow R I k x) :
    IdealPow R I k (R.mul c x) := by
  induction h with
  | zero_pow x => exact IdealPow.zero_pow _
  | zero_mem k => rw [qmul_zero]; exact IdealPow.zero_mem k
  | add_mem _ _ ih1 ih2 => rw [R.left_distrib]; exact IdealPow.add_mem ih1 ih2
  | @mul_step k a b ha _ ih =>
      rw [← R.mul_assoc, R.mul_comm c a, R.mul_assoc]; exact IdealPow.mul_step ha ih

theorem ip_mono (j : Nat) (x : A) (h : IdealPow R I j x) : ∀ k, k ≤ j → IdealPow R I k x := by
  induction h with
  | zero_pow x => intro k hk; rw [Nat.le_zero.mp hk]; exact IdealPow.zero_pow x
  | zero_mem j => intro k _; exact IdealPow.zero_mem k
  | add_mem _ _ ih1 ih2 => intro k hk; exact IdealPow.add_mem (ih1 k hk) (ih2 k hk)
  | @mul_step j a b ha _ ih =>
      intro k hk
      cases k with
      | zero => exact IdealPow.zero_pow _
      | succ k => exact IdealPow.mul_step ha (ih k (by omega))

theorem ip_mul (a : Nat) (x : A) (hx : IdealPow R I a x) :
    ∀ b y, IdealPow R I b y → IdealPow R I (a + b) (R.mul x y) := by
  induction hx with
  | zero_pow x =>
      intro b y hy; rw [Nat.zero_add]; exact ip_mul_left R I x b y hy
  | zero_mem k => intro b y _; rw [qzero_mul]; exact IdealPow.zero_mem _
  | add_mem _ _ ih1 ih2 =>
      intro b y hy; rw [qright_distrib]; exact IdealPow.add_mem (ih1 b y hy) (ih2 b y hy)
  | @mul_step k a' b' ha _ ih =>
      intro b y hy
      rw [R.mul_assoc, show k + 1 + b = (k + b) + 1 by omega]
      exact IdealPow.mul_step ha (ih b y hy)

end

section
variable {R A : Type} (RR : CommRingData R) (RA : CommRingData A)
  (s : RingHomData RR RA) {n : Nat} (X : Fin n → A)

theorem hg_smul (a0 : R) (k : Nat) (v : A) (h : HomogGen RR RA s X k v) :
    HomogGen RR RA s X k (RA.mul (s.toFun a0) v) := by
  induction h with
  | deg_zero a1 => rw [← s.map_mul]; exact HomogGen.deg_zero _
  | zero_mem k => rw [qmul_zero]; exact HomogGen.zero_mem k
  | add_mem _ _ ih1 ih2 => rw [RA.left_distrib]; exact HomogGen.add_mem ih1 ih2
  | @mul_var k j u _ ih =>
      rw [← RA.mul_assoc, RA.mul_comm (s.toFun a0) (X j), RA.mul_assoc]
      exact HomogGen.mul_var j ih

theorem hg_mul (a : Nat) (u : A) (hu : HomogGen RR RA s X a u) :
    ∀ b v, HomogGen RR RA s X b v → HomogGen RR RA s X (a + b) (RA.mul u v) := by
  induction hu with
  | deg_zero a0 => intro b v hv; rw [Nat.zero_add]; exact hg_smul RR RA s X a0 b v hv
  | zero_mem k => intro b v _; rw [qzero_mul]; exact HomogGen.zero_mem _
  | add_mem _ _ ih1 ih2 =>
      intro b v hv; rw [qright_distrib]; exact HomogGen.add_mem (ih1 b v hv) (ih2 b v hv)
  | @mul_var k j u' _ ih =>
      intro b v hv
      rw [RA.mul_assoc, show k + 1 + b = (k + b) + 1 by omega]
      exact HomogGen.mul_var j (ih b v hv)

theorem hg_ker (θ : RingHomData RA RR) (hX : ∀ j, θ.toFun (X j) = RR.zero)
    (k : Nat) (u : A) (h : HomogGen RR RA s X k u) :
    IdealPow RA (fun a => θ.toFun a = RR.zero) k u := by
  induction h with
  | deg_zero a => exact IdealPow.zero_pow _
  | zero_mem k => exact IdealPow.zero_mem k
  | add_mem _ _ ih1 ih2 => exact IdealPow.add_mem ih1 ih2
  | mul_var j _ ih => exact IdealPow.mul_step (hX j) ih

theorem hg_sub (k : Nat) (u : A) (h : HomogGen RR RA s X k u) : SubalgGen RR RA s X u := by
  induction h with
  | deg_zero a => exact SubalgGen.of_base a
  | zero_mem k => rw [← s.map_zero]; exact SubalgGen.of_base _
  | add_mem _ _ ih1 ih2 => exact SubalgGen.add_mem ih1 ih2
  | mul_var j _ ih => exact SubalgGen.mul_mem (SubalgGen.of_var j) ih

theorem sub_ns (m : Nat) (w : A) (h : SubalgGen RR RA s X w) :
    SubalgGen RR RA s X (rNsmul RA m w) := by
  induction m with
  | zero => show SubalgGen RR RA s X RA.zero; rw [← s.map_zero]; exact SubalgGen.of_base _
  | succ m ih => exact SubalgGen.add_mem ih h

theorem base_dec (θ : RingHomData RA RR) (hs : ∀ a : R, θ.toFun (s.toFun a) = a) (x : A) :
    ∃ m y, HomogGen RR RA s X 0 m ∧ IdealPow RA (fun a => θ.toFun a = RR.zero) 1 y ∧
      x = RA.add m y := by
  refine ⟨s.toFun (θ.toFun x), RA.add x (RA.neg (s.toFun (θ.toFun x))),
    HomogGen.deg_zero _, ?_, (qadd_sub_cancel RA _ _).symm⟩
  rw [← qmul_one RA (RA.add x (RA.neg (s.toFun (θ.toFun x))))]
  refine IdealPow.mul_step ?_ (IdealPow.zero_pow _)
  show θ.toFun _ = RR.zero
  rw [θ.map_add, hom_neg θ, hs, RR.add_neg]

theorem part2a (θ : RingHomData RA RR) (p c : Nat)
    (hs : ∀ a : R, θ.toFun (s.toFun a) = a)
    (hX : ∀ j : Fin n, θ.toFun (X j) = RR.zero)
    (hc : ∀ x : A, θ.toFun x = RR.zero →
          ∃ m y, HomogGen RR RA s X 1 m ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) 2 y ∧
            rNsmul RA (p ^ c) x = RA.add m y) :
    ∀ (k : Nat) (x : A),
          IdealPow RA (fun a => θ.toFun a = RR.zero) k x →
          ∃ m y, HomogGen RR RA s X k m ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) (k + 1) y ∧
            rNsmul RA (p ^ (k * c)) x = RA.add m y := by
  intro k x hx
  induction hx with
  | zero_pow x =>
      obtain ⟨m, y, hm, hy, he⟩ := base_dec RR RA s X θ hs x
      refine ⟨m, y, hm, hy, ?_⟩
      rw [Nat.zero_mul, Nat.pow_zero, ns_one]; exact he
  | zero_mem k =>
      exact ⟨RA.zero, RA.zero, HomogGen.zero_mem k, IdealPow.zero_mem _,
        by rw [ns_zero_x, RA.zero_add]⟩
  | add_mem _ _ ih1 ih2 =>
      obtain ⟨m1, y1, hm1, hy1, he1⟩ := ih1
      obtain ⟨m2, y2, hm2, hy2, he2⟩ := ih2
      exact ⟨RA.add m1 m2, RA.add y1 y2, HomogGen.add_mem hm1 hm2, IdealPow.add_mem hy1 hy2,
        by rw [ns_add_x, he1, he2, qadd4]⟩
  | @mul_step k a b ha _ ih =>
      obtain ⟨m1, y1, hm1, hy1, he1⟩ := hc a ha
      obtain ⟨m2, y2, hm2, hy2, he2⟩ := ih
      refine ⟨RA.mul m1 m2, RA.add (RA.mul m1 y2) (RA.mul y1 (RA.add m2 y2)), ?_, ?_, ?_⟩
      · have h3 := hg_mul RR RA s X 1 m1 hm1 k m2 hm2
        rw [Nat.add_comm] at h3; exact h3
      · apply IdealPow.add_mem
        · have h3 := ip_mul RA _ 1 m1 (hg_ker RR RA s X θ hX 1 m1 hm1) (k + 1) y2 hy2
          rw [show 1 + (k + 1) = k + 1 + 1 by omega] at h3; exact h3
        · have h3 := ip_mul RA _ 2 y1 hy1 k (RA.add m2 y2)
            (IdealPow.add_mem (hg_ker RR RA s X θ hX k m2 hm2)
              (ip_mono RA _ (k + 1) y2 hy2 k (by omega)))
          rw [show 2 + k = k + 1 + 1 by omega] at h3; exact h3
      · rw [show (k + 1) * c = k * c + c by rw [Nat.succ_mul], Nat.pow_add, ns_mul_n,
          ns_mul_l, ns_mul_r, he1, he2, qright_distrib, RA.left_distrib m1, RA.add_assoc]

theorem arith (c r : Nat) (hr : 1 ≤ r) :
    c * ((r + 1) * (r + 1 - 1) / 2) = r * c + c * (r * (r - 1) / 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have h1 : (t + 1 + 1) * (t + 1 + 1 - 1) = (t + 1) * (t + 1 - 1) + 2 * (t + 1) := by
    simp only [Nat.add_sub_cancel]; ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  ring

theorem part2b (θ : RingHomData RA RR) (p c : Nat)
    (hs : ∀ a : R, θ.toFun (s.toFun a) = a)
    (h2a : ∀ (k : Nat) (x : A),
          IdealPow RA (fun a => θ.toFun a = RR.zero) k x →
          ∃ m y, HomogGen RR RA s X k m ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) (k + 1) y ∧
            rNsmul RA (p ^ (k * c)) x = RA.add m y) :
    ∀ (r : Nat) (z : A), 1 ≤ r →
          ∃ w y, SubalgGen RR RA s X w ∧
            IdealPow RA (fun a => θ.toFun a = RR.zero) r y ∧
            rNsmul RA (p ^ (c * (r * (r - 1) / 2))) z = RA.add w y := by
  intro r z hr
  induction r, hr using Nat.le_induction with
  | base =>
      obtain ⟨m, y, hm, hy, he⟩ := base_dec RR RA s X θ hs z
      refine ⟨m, y, hg_sub RR RA s X 0 m hm, hy, ?_⟩
      rw [show c * (1 * (1 - 1) / 2) = 0 by simp, Nat.pow_zero, ns_one]; exact he
  | succ r hr ih =>
      obtain ⟨w, y, hw, hy, he⟩ := ih
      obtain ⟨m, y', hm, hy', he'⟩ := h2a r y hy
      refine ⟨RA.add (rNsmul RA (p ^ (r * c)) w) m, y',
        SubalgGen.add_mem (sub_ns RR RA s X _ w hw) (hg_sub RR RA s X r m hm), hy', ?_⟩
      rw [arith c r hr, Nat.pow_add, ns_mul_n, he, ns_add_x, he', RA.add_assoc]

end

end OMA.P_mo_438198

theorem OMA.solution : type_of% @OMA.S_mo_438198.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A RR RA p n r I φ hp hadd hneg hinj
    exact OMA.P_mo_438198.part1 RR RA p n r I φ hp hadd hneg hinj
  · intro R A RR RA θ s n X p c hs hX hc
    have h2a := OMA.P_mo_438198.part2a RR RA s X θ p c hs hX hc
    exact ⟨h2a, OMA.P_mo_438198.part2b RR RA s X θ p c hs h2a⟩
  · intro R A RR RA θ s n r X p c φ hr hp hs hX hc hadd hneg hinj
    have h2a := OMA.P_mo_438198.part2a RR RA s X θ p c hs hX hc
    exact ⟨OMA.P_mo_438198.part1 RR RA p n r _ φ hp hadd hneg hinj,
      fun z => OMA.P_mo_438198.part2b RR RA s X θ p c hs h2a r z hr⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      exact absurd (h true rfl) (by decide)
    · intro x
      exact ⟨1, by cases x <;> rfl⟩
    · exact ⟨true, false, rfl, by decide⟩
