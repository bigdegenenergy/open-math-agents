import OMAStatements.S_mo_499544

namespace OMA.P_mo_499544

open OMA.S_mo_499544

variable {R : Type} [CommRing R] {σ : R →+* R} {r p : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
variable {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
  {D : FilteredFrobenius σ r Z}

private theorem hom_ext {B : FilteredFrobenius σ r Z} {f g : Hom F B}
    (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (LinearMap.ext h)

private theorem separated_hom (P : PeriodMaps p A D) {f g : Hom F A}
    (h : ∀ n, postcompose (P.j n) f = postcompose (P.j n) g) : f = g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply P.separated
  funext n
  exact congrArg (fun u : Hom F D => u.val x) (h n)

private theorem complete_hom (P : PeriodMaps p A D) (s : ℕ → Hom F D)
    (hk : ∀ n, p ^ (n + 1) • s n = 0)
    (ht : ∀ n, p • s (n + 1) = s n) :
    ∃ f : Hom F A, ∀ n, postcompose (P.j n) f = s n := by
  classical
  have lift (x : X) : ∃ a, ∀ n, (P.j n).val a = (s n).val x := by
    refine P.complete (fun n => (s n).val x) ?_ ?_
    · intro n
      have h := congrArg (homEval x) (hk n)
      rw [map_nsmul, map_zero] at h
      exact h
    · intro n
      have h := congrArg (homEval x) (ht n)
      rw [map_nsmul] at h
      exact h
  let a (x : X) : Y := (lift x).choose
  have ha (x : X) (n : ℕ) : (P.j n).val (a x) = (s n).val x :=
    (lift x).choose_spec n
  let f : X →ₗ[R] Y :=
    { toFun := a
      map_add' := fun x y => P.separated (funext fun n => by
        change (P.j n).val (a (x + y)) = (P.j n).val (a x + a y)
        rw [map_add, ha, ha, ha, map_add])
      map_smul' := fun c x => P.separated (funext fun n => by
        change (P.j n).val (a (c • x)) = (P.j n).val (c • a x)
        rw [map_smul, ha, ha, map_smul]) }
  have hf : Preserves F A f := by
    intro i x
    have hx : a x ∈ A.fil i := by
      apply P.fil_reflect
      intro n
      rw [ha]
      obtain ⟨hs, _⟩ := (s n).property i x
      exact hs
    have hx' : f x ∈ A.fil i := hx
    refine ⟨hx', P.separated (funext fun n => ?_)⟩
    obtain ⟨hj, hjφ⟩ := (P.j n).property i ⟨a x, hx⟩
    obtain ⟨hs, hsφ⟩ := (s n).property i x
    change (P.j n).val (A.phi i ⟨a x, hx⟩) = (P.j n).val (a (F.phi i x))
    have hsub : (⟨(P.j n).val (a x), hj⟩ : D.fil i) = ⟨(s n).val x, hs⟩ :=
      Subtype.ext (ha x n)
    exact hjφ.symm.trans ((congrArg (D.phi i) hsub).trans (hsφ.trans (ha _ n).symm))
  exact ⟨⟨f, hf⟩, fun n => hom_ext (fun x => ha x n)⟩

private theorem period_transition (P : PeriodMaps p A D) (f : Hom F A) (n : ℕ) :
    p • postcompose (P.j (n + 1)) f = postcompose (P.j n) f :=
  hom_ext (fun x => by
    change homEval x (p • postcompose (P.j (n + 1)) f) =
      homEval x (postcompose (P.j n) f)
    rw [map_nsmul]
    exact P.transition n (f.val x))

private theorem compare_surjective (P : PeriodMaps p A D)
    (hExact : ∀ (n : ℕ) (f : Hom F D), p ^ (n + 1) • f = 0 →
      ∃ f' : Hom F D, p • f' = f) : Function.Surjective (compare (F := F) P) := by
  classical
  intro v
  let Level (n : ℕ) := {f : Hom F D // p ^ (n + 1) • f = 0}
  have lift (n : ℕ) (f : Level n) : ∃ g : Level (n + 1), p • g.val = f.val := by
    obtain ⟨g, hg⟩ := hExact n f.val f.property
    refine ⟨⟨g, ?_⟩, hg⟩
    rw [pow_succ', mul_nsmul, hg]
    exact f.property
  have hv : p • v.val = 0 := v.property
  let initial : Level 0 := ⟨v.val, by simpa using hv⟩
  let seq : ∀ n, Level n :=
    Nat.rec initial (fun n f => (lift n f).choose)
  obtain ⟨f, hf⟩ := complete_hom P (fun n => (seq n).val)
    (fun n => (seq n).property) (fun n => (lift n (seq n)).choose_spec)
  exact ⟨f, Subtype.ext (hf 0)⟩

private theorem compare_ker (P : PeriodMaps p A D) :
    (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
  ext f
  constructor
  · rintro ⟨b, rfl⟩
    change compare P (p • b) = 0
    rw [map_nsmul]
    exact Subtype.ext (compare P b).property
  · intro hf
    let s (n : ℕ) : Hom F D := postcompose (P.j n) f
    have ht (n : ℕ) : p • s (n + 1) = s n := period_transition P f n
    have h0 : s 0 = 0 := congrArg Subtype.val (show compare P f = 0 from hf)
    have hpower (n : ℕ) : p ^ n • s n = 0 := by
      induction n with
      | zero => simpa using h0
      | succ n ih => rw [pow_succ', mul_nsmul, ht, ih]
    obtain ⟨b, hb⟩ := complete_hom P (fun n => s (n + 1))
      (fun n => hpower (n + 1)) (fun n => ht (n + 1))
    refine ⟨b, separated_hom P (fun n => ?_)⟩
    change postcompose (P.j n) (p • b) = s n
    rw [map_nsmul, hb, ht]

theorem prove :
    type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  let c : Hom F A →+ Torsion p F D := compare P
  have heq : (timesNat p (Hom F A)).range = c.ker := compare_ker P
  let e := (QuotientAddGroup.quotientAddEquivOfEq heq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective c (compare_surjective P hExact))
  have he (f : Hom F A) : e (QuotientAddGroup.mk f) = compare P f := by
    simp only [e, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
    rfl
  refine ⟨e, he, fun g f => ?_⟩
  rw [he, he]
  exact Subtype.ext (hom_ext (fun x => hG 0 g (f.val x)))

end OMA.P_mo_499544

theorem OMA.solution : type_of% @OMA.S_mo_499544.main :=
  OMA.P_mo_499544.prove
