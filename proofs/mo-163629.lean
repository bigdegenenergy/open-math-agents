import OMAStatements.S_mo_163629
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_163629

namespace OMA.P_mo_163629

abbrev groupOf {V : Type} (G : AbGroupData V) : AddCommGroup V :=
  letI : Add V := ⟨G.add⟩
  letI : Neg V := ⟨G.neg⟩
  letI : Zero V := ⟨G.zero⟩
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add
      (fun a => (G.add_comm _ _).trans (G.add_neg a)) with add_comm := G.add_comm }

abbrev ringOf {R : Type} (C : CommRingData R) : CommRing R :=
  letI : Add R := ⟨C.add⟩
  letI : Neg R := ⟨C.neg⟩
  letI : Zero R := ⟨C.zero⟩
  letI : Mul R := ⟨C.mul⟩
  letI : One R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add
    (fun a => (C.add_comm _ _).trans (C.add_neg a)) C.mul_assoc C.mul_comm C.one_mul C.left_distrib

lemma mapZero {V : Type} [AddCommGroup V] (f : V → V)
    (ha : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := ha 0 0
  simp only [add_zero] at h
  exact (add_left_cancel (show f 0 + 0 = f 0 + f 0 by simpa only [add_zero] using h)).symm

lemma mapNeg {V : Type} [AddCommGroup V] (f : V → V)
    (ha : ∀ x y, f (x + y) = f x + f y) (x : V) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ha, neg_add_cancel, mapZero f ha]

lemma part1 : Part1DGBVBracketAndVanishing := by
  intro V A
  letI := groupOf A.grp
  have da : ∀ x y, A.d (x + y) = A.d x + A.d y := A.d_add
  have ta : ∀ x y, A.tau (x + y) = A.tau x + A.tau y := A.tau_add
  have dw : ∀ x y, A.d (A.wedge x y) = A.wedge (A.d x) y + A.wedge (A.tau x) (A.d y) := A.d_wedge
  have ds : ∀ x, A.d (A.dStar x) = -A.dStar (A.d x) :=
    fun x => eq_neg_of_add_eq_zero_left (A.anticomm x)
  have td : ∀ x, A.d (A.tau x) = -A.tau (A.d x) := fun x => by
    have h : A.tau (A.d x) = -A.d (A.tau x) := A.tau_d x
    rw [h, neg_neg]
  have sa : ∀ x y, A.dStar (x + y) = A.dStar x + A.dStar y := A.dStar_add
  have st : ∀ x, A.dStar (A.tau x) = -A.tau (A.dStar x) := fun x => by
    have h : A.tau (A.dStar x) = -A.dStar (A.tau x) := A.tau_dStar x
    rw [h, neg_neg]
  have wl : ∀ x y, A.wedge (-x) y = -A.wedge x y :=
    fun x y => mapNeg (fun a => A.wedge a y) (fun a b => A.wedge_add_left a b y) x
  have wr : ∀ x y, A.wedge x (-y) = -A.wedge x y :=
    fun x y => mapNeg (A.wedge x) (A.wedge_add_right x) y
  have wl0 : ∀ y, A.wedge 0 y = 0 := A.wedge_zero_left
  have wr0 : ∀ x, A.wedge x 0 = 0 := A.wedge_zero_right
  have br : ∀ x y, bvBracket A x y =
      A.dStar (A.wedge x y) + -A.wedge (A.dStar x) y + -A.wedge (A.tau x) (A.dStar y) :=
    fun _ _ => rfl
  have rule : ∀ x y, A.d (bvBracket A x y) =
      -(bvBracket A (A.d x) y + bvBracket A (A.tau x) (A.d y)) := by
    intro x y
    simp only [br, da, mapNeg _ da, ds, dw, sa, td, st, A.tau_inv, wl, wr]
    abel
  have bz : ∀ x, bvBracket A x 0 = 0 := by
    intro x
    simp only [br, wr0, mapZero _ sa, neg_zero, add_zero]
  have zb : ∀ y, bvBracket A 0 y = 0 := by
    intro y
    simp only [br, wl0, mapZero _ sa, mapZero _ ta, neg_zero, add_zero]
  refine ⟨rule, ?_, ?_, ?_⟩
  · intro x y hx hy
    change A.d x = 0 at hx
    change A.d y = 0 at hy
    change A.d (bvBracket A x y) = 0
    simp only [rule, hx, hy, bz, zb, add_zero, neg_zero]
  · intro c y hy
    change A.d y = 0 at hy
    change bvBracket A (A.d c) y = A.d (-bvBracket A c y)
    rw [mapNeg _ da, rule, hy, bz, add_zero, neg_neg]
  · intro H x y hx hy
    change A.d x = 0 at hx
    change A.d y = 0 at hy
    rcases H (A.dStar (A.wedge x y)) (by
      change A.d (A.dStar (A.wedge x y)) = 0
      simp only [ds, dw, hx, hy, wl0, wr0, add_zero, mapZero _ sa, neg_zero])
      ⟨_, rfl⟩ with ⟨u, hu⟩
    rcases H (A.dStar x) (by change A.d (A.dStar x) = 0; simp only [ds, hx, mapZero _ sa, neg_zero]) ⟨_, rfl⟩ with ⟨v, hv⟩
    rcases H (A.dStar y) (by change A.d (A.dStar y) = 0; simp only [ds, hy, mapZero _ sa, neg_zero]) ⟨_, rfl⟩ with ⟨w, hw⟩
    refine ⟨A.dStar u + -A.wedge (A.dStar v) y + -A.wedge x (A.dStar w), ?_⟩
    simp only [br, da, mapNeg _ da, dw, hx, hy, hu, hv, hw, wl0, wr0, add_zero, zero_add]

lemma part2 : Part2DDStarLemmaAndTsengYau := by
  intro V B H
  letI := groupOf B.grp
  have da : ∀ x y, B.d (x + y) = B.d x + B.d y := B.d_add
  have sa : ∀ x y, B.dStar (x + y) = B.dStar x + B.dStar y := B.dStar_add
  have ds : ∀ x, B.d (B.dStar x) = -B.dStar (B.d x) :=
    fun x => eq_neg_of_add_eq_zero_left (B.anticomm x)
  have sd : ∀ x, B.dStar (B.d x) = -B.d (B.dStar x) :=
    fun x => eq_neg_of_add_eq_zero_right (B.anticomm x)
  have dd : ∀ x, B.d (B.d x) = 0 := B.d_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    change B.d x = 0 at hx
    rcases H.2 (B.dStar x) (by change B.d (B.dStar x) = 0; simp [ds, hx, mapZero _ sa]) ⟨x, rfl⟩ with ⟨z, hz⟩
    refine ⟨x + B.d z, ⟨?_, ?_⟩, z, ?_⟩
    · change B.d (x + B.d z) = 0
      simp [da, hx, dd]
    · change B.dStar (x + B.d z) = 0
      simp [sa, sd, hz]
    · change x + B.d z + -x = B.d z
      abel
  · intro h hh
    exact ⟨H.1 h hh.2, fun ⟨z, hz⟩ => ⟨B.dStar z, hz⟩⟩
  · rintro x hx ⟨u, v, rfl⟩
    change B.d (B.d u + B.dStar v) = 0 at hx
    simp only [da, dd, zero_add] at hx
    rcases H.2 (B.dStar v) hx ⟨v, rfl⟩ with ⟨z, hz⟩
    exact ⟨u + B.dStar z, by change B.d u + B.dStar v = B.d (u + B.dStar z); rw [da, hz]⟩
  · intro w hw
    change B.d (B.dStar w) = 0 at hw
    rcases H.1 (B.d w) (by change B.dStar (B.d w) = 0; simp [sd, hw]) ⟨w, rfl⟩ with ⟨z, hz⟩
    refine ⟨w + -B.dStar z, ?_, z, ?_⟩
    · change B.d (w + -B.dStar z) = 0
      simp [da, mapNeg _ da, hz]
    · change w + -(w + -B.dStar z) = B.dStar z
      abel

lemma part3 : Part3KodairaThurstonAndSensitivity := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ⟨rfl, rfl, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩⟩
  · intro a
    cases a
    simp [Form4.sub, Form4.wedge, lambda1, omega1, Form4.weightH] <;> ring_nf <;> simp
  · intro a
    simp [dKT, dStar1, Form4.sub, Form4.add, Form4.zero, lambda1]
  · intro h
    have hz := congrArg Form4.e12 h
    change (1 : Int) = 0 at hz
    omega
  · intro a _
    simp [dKT, dStar1, Form4.sub, Form4.zero, lambda1]

set_option maxHeartbeats 1000000 in
lemma part4 : Part4PoissonRecovery := by
  intro R D c
  letI := ringOf D.ring
  have qa : ∀ a b, D.Dq (a + b) = D.Dq a + D.Dq b := D.Dq_add
  have pa : ∀ a b, D.Dp (a + b) = D.Dp a + D.Dp b := D.Dp_add
  have qm : ∀ a b, D.Dq (a * b) = D.Dq a * b + a * D.Dq b := D.Dq_mul
  have pm : ∀ a b, D.Dp (a * b) = D.Dp a * b + a * D.Dp b := D.Dp_mul
  have p : ∀ f g, poissonFromDGBV D c f g = c * (D.Dq f * D.Dp g + -(D.Dp f * D.Dq g)) := by
    intro f g
    change -(0 + -(c * (D.Dq (f * D.Dp g) + -D.Dp (f * D.Dq g)))) = _
    rw [qm, pm, D.comm_deriv]
    ring
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    change poissonFromDGBV D c f g = -poissonFromDGBV D c g f
    simp only [p]
    ring
  · intro f g h
    change poissonFromDGBV D c f (g * h) = poissonFromDGBV D c f g * h + g * poissonFromDGBV D c f h
    simp only [p, qm, pm]
    ring
  · intro hq hp f g h
    change D.Dq c = 0 at hq
    change D.Dp c = 0 at hp
    change poissonFromDGBV D c f (poissonFromDGBV D c g h) +
      poissonFromDGBV D c g (poissonFromDGBV D c h f) +
      poissonFromDGBV D c h (poissonFromDGBV D c f g) = 0
    simp only [p, qm, pm, qa, pa, mapNeg _ qa, mapNeg _ pa, hq, hp, D.comm_deriv]
    ring
  · change poissonFromDGBV D c D.q D.p = c
    have hq : D.Dq D.q = 1 := D.Dq_q
    have hp : D.Dp D.p = 1 := D.Dp_p
    have hz : D.Dp D.q = 0 := D.Dp_q
    have hw : D.Dq D.p = 0 := D.Dq_p
    simp [p, hq, hp, hz, hw]
  · intro c₂ he
    have h := congrArg (fun a : DarbouxForm R => -a.f0)
      (he (DarbouxForm.smul D D.q (darbouxD D (DarbouxForm.ofFn D D.p))))
    change poissonFromDGBV D c D.q D.p = poissonFromDGBV D c₂ D.q D.p at h
    have recover : ∀ k : R, poissonFromDGBV D k D.q D.p = k := by
      intro k
      change -(0 + -(k * (D.Dq (D.q * D.Dp D.p) + -D.Dp (D.q * D.Dq D.p)))) = k
      have hq : D.Dq D.q = 1 := D.Dq_q
      have hp : D.Dp D.p = 1 := D.Dp_p
      have hw : D.Dq D.p = 0 := D.Dq_p
      simp [hq, hp, hw, mapZero _ pa]
    rwa [recover, recover] at h

lemma pointwise : PointwiseTensorRecovery := by
  intro F A B V K D
  have eval : ∀ (L : TensorContraction D K) f g,
      minusDStarAt D L (D.mul f (D.df g)) =
        L.bivector (D.value (D.df f)) (D.value (D.df g)) := by
    intro L f g
    rw [minusDStarAt, D.leibniz, D.d_sq, D.scale_zero, D.add_zero, L.wedge_eval]
  refine ⟨eval, ?_⟩
  intro L M h u v
  obtain ⟨f, hf⟩ := D.exactAt u
  obtain ⟨g, hg⟩ := D.exactAt v
  simpa only [eval, hf, hg] using h (D.mul f (D.df g))

end OMA.P_mo_163629

open OMA.P_mo_163629

theorem OMA.solution : type_of% @OMA.S_mo_163629.main :=
  ⟨part1, part2, part3, part4, pointwise⟩
