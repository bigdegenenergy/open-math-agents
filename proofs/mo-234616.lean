import OMAStatements.S_mo_234616
import Mathlib.Tactic

open OMA.S_mo_234616

namespace OMA.P_mo_234616

universe u v w

theorem cocycle_one {G : Type u} [Group G] {X : Type v} {U : Type w}
    [CommGroup U] {A : GroupAction G X} (c : LineBundleCocycle A U) (x : X) :
    c.val 1 x = 1 := by
  have h := c.val_mul 1 1 x
  rw [one_mul, A.act_one] at h
  simpa only [mul_inv_cancel, mul_inv_cancel_right] using
    (congrArg (fun t => t * (c.val 1 x)⁻¹) h).symm

theorem descent {G : Type u} [Group G] {X : Type v} {Y U : Type w}
    [CommGroup U] (A : GroupAction G X) (q : OrbitQuotient A Y)
    (c : LineBundleCocycle A U) : DescendsAlong q c ↔ StabilizersActTrivially c := by
  have orbit (g : G) (x : X) : q.proj x = q.proj (A.act g x) :=
    (q.proj_eq_iff _ _).2 ⟨g, rfl⟩
  constructor
  · rintro ⟨f, _, hf⟩ x g hg
    simpa only [hg, mul_inv_cancel] using (hf g x).symm
  · intro h
    classical
    let rep (y : Y) := Classical.choose (q.proj_surj y)
    have rep_proj (y : Y) : q.proj (rep y) = y := Classical.choose_spec (q.proj_surj y)
    have exists_transport (x : X) : ∃ g : G, A.act g (rep (q.proj x)) = x :=
      (q.proj_eq_iff _ _).1 (rep_proj _)
    let transport (x : X) := Classical.choose (exists_transport x)
    have transport_act (x : X) : A.act (transport x) (rep (q.proj x)) = x :=
      Classical.choose_spec (exists_transport x)
    have same_value (z : X) (a b : G) (hab : A.act a z = A.act b z) :
        c.val a z = c.val b z := by
      have fix : A.act (b⁻¹ * a) z = z := by
        rw [A.act_mul, hab, ← A.act_mul, inv_mul_cancel, A.act_one]
      have eq := c.val_mul b (b⁻¹ * a) z
      rw [mul_inv_cancel_left, fix, h z _ fix, mul_one] at eq
      exact eq
    refine ⟨fun x => c.val (transport x) (rep (q.proj x)), fun g x => (orbit g x).symm, ?_⟩
    intro g x
    have target_act : A.act (transport (A.act g x)) (rep (q.proj x)) = A.act g x := by
      rw [orbit g x]
      exact transport_act _
    have target_val := same_value (rep (q.proj x)) (transport (A.act g x))
      (g * transport x) (by rw [target_act, A.act_mul, transport_act])
    change c.val (transport (A.act g x)) (rep (q.proj (A.act g x))) *
      (c.val (transport x) (rep (q.proj x)))⁻¹ = c.val g x
    rw [← orbit g x, target_val, c.val_mul, transport_act, mul_inv_cancel_right]

theorem exponent_descent {G : Type u} [Group G] {X : Type v} {Y U : Type w}
    [CommGroup U] (A : GroupAction G X) (q : OrbitQuotient A Y)
    (c : LineBundleCocycle A U) (e : Nat) (he : ∀ g : G, grpPow g e = 1) :
    StabilizersActTrivially (cocyclePow c e) ∧ DescendsAlong q (cocyclePow c e) := by
  have trivial : StabilizersActTrivially (cocyclePow c e) := by
    intro x g hg
    have powers (n : Nat) : c.val (grpPow g n) x = grpPow (c.val g x) n := by
      induction n with
      | zero => exact cocycle_one c x
      | succ n ih =>
        simp only [grpPow, c.val_mul, hg, ih]
    change grpPow (c.val g x) e = 1
    rw [← powers e, he g, cocycle_one]
  exact ⟨trivial, (descent A q _).2 trivial⟩

theorem inertia {G : Type u} [Group G] {R : Type v} [CommRing R]
    {α : RingGroupAction G R} (χ : RingCocycle α) (I : RingIdeal R)
    (hgen : GeneratedByInvariants χ) (g : G) (hg : InInertiaGroup α I g) :
    I.mem (χ.val g - 1) := by
  obtain ⟨terms, ht, hsum⟩ := hgen
  have term (r b : R) (hb : IsInvariantSection χ b) :
      I.mem ((χ.val g - 1) * (r * b)) := by
    have h := I.mul_mem_left (-r * χ.val g) (hg b)
    convert h using 1
    linear_combination r * hb g
  have fold_mem (ts : List (R × R)) (hs : ∀ p ∈ ts, IsInvariantSection χ p.2) :
      I.mem ((χ.val g - 1) * ts.foldr (fun p acc => p.1 * p.2 + acc) 0) := by
    induction ts with
    | nil => simpa only [List.foldr_nil, mul_zero] using I.zero_mem
    | cons p rest ih =>
      rw [List.foldr_cons, mul_add]
      exact I.add_mem (term _ _ (hs p (List.mem_cons_self ..)))
        (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))
  simpa only [hsum, mul_one] using fold_mem terms ht

end OMA.P_mo_234616

open OMA.P_mo_234616

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  refine ⟨fun A q c => descent A q c, fun A q c e he => exponent_descent A q c e he, ?_, ?_⟩
  · intro G _ R _ α χ
    have val_one : χ.val 1 = 1 := by
      have h := χ.val_mul 1 1
      rw [one_mul, α.act_one] at h
      calc
        χ.val 1 = (χ.val 1 * χ.val 1) * χ.inv 1 := by
          rw [mul_assoc, χ.val_inv, mul_one]
        _ = 1 := by rw [← h, χ.val_inv]
    refine ⟨⟨{
      act := fun g b => α.act g b * χ.val g
      act_one := fun b => by rw [α.act_one, val_one, mul_one]
      act_mul := fun g h b => by
        rw [α.act_mul, χ.val_mul, α.act_ring_mul]
        ring
    }, fun _ _ => rfl⟩, ⟨?_, ?_, ?_⟩, fun I hg g hi => inertia χ I hg g hi⟩
    · intro g
      have h := α.act_add g 0 0
      rw [zero_add] at h
      have hz : α.act g 0 = 0 := by linear_combination -h
      rw [hz, zero_mul]
    · intro a b ha hb g
      rw [α.act_add, add_mul, ha g, hb g]
    · intro r b hr hb g
      rw [α.act_ring_mul, hr g, mul_assoc, hb g]
  · have hi : InInertiaGroup conjAction ramifiedIdeal C2.flip := by
      intro r
      refine ⟨0, ?_⟩
      change r.re - r.re = (3 : Int) * 0
      simp
    refine ⟨hi, ?_, ?_⟩
    · intro hg
      obtain ⟨k, hk⟩ := inertia signCocycle ramifiedIdeal hg C2.flip hi
      change (-1 : Int) - 1 = 3 * k at hk
      omega
    · refine ⟨[(1, 1)], ?_, by simp⟩
      intro p hp g
      simp only [List.mem_singleton] at hp
      subst p
      cases g <;> rfl
