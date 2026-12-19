import OMAStatements.S_mo_215770
import Mathlib.Algebra.Ring.Shrink

/-! Credit: @bigdegenenergy. The square-zero family is excluded by two
separate obstructions: nilpotents and the mismatch of rank and point count. -/

namespace OMA.R_mo_215770_R1

open OMA.S_mo_215770

/-- Positive-rank square-zero ideals in the integral split extensions. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R],
    (∃ n : ℕ, 0 < n ∧ Nonempty (R ≃+* TrivSqZeroExt ℤ (Fin n → ℤ))) →
      ¬ realizable R ∧ (∀ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), ¬ boundedMatch b)

/-- The other nonreduced rings. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R], ¬ IsReduced R →
    ¬ (∃ n : ℕ, 0 < n ∧ Nonempty (R ≃+* TrivSqZeroExt ℤ (Fin n → ℤ))) →
      (realizable R ↔ ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), boundedMatch b)

/-- The reduced case. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R], IsReduced R →
    (realizable R ↔ ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), boundedMatch b)

/-- Uniform computability on integral multiplication tables. -/
def H4 : Prop :=
  ∃ recognize : ℕ × List ℤ → Bool, Computable recognize ∧
    ∀ (r : ℕ) (R : Type) [CommRing R] (b : Module.Basis (Fin r) ℤ R),
      recognize (tableCode b) = true ↔ boundedMatch b

section SquareZeroCase

private theorem one_complex_point (n : ℕ) :
    Subsingleton (TrivSqZeroExt ℤ (Fin n → ℤ) →+* ℂ) := by
  have vanish (f : TrivSqZeroExt ℤ (Fin n → ℤ) →+* ℂ) (v : Fin n → ℤ) :
      f (TrivSqZeroExt.inr v) = 0 := by
    have h := congrArg f (TrivSqZeroExt.inr_mul_inr ℤ v v)
    rw [map_mul, map_zero] at h
    exact (mul_eq_zero.mp h).elim id id
  constructor
  intro f g
  apply RingHom.ext
  intro x
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, map_add, map_add, vanish, vanish]
  have hi : f.comp (TrivSqZeroExt.inlHom ℤ (Fin n → ℤ)) =
      g.comp (TrivSqZeroExt.inlHom ℤ (Fin n → ℤ)) :=
    (RingHom.eq_intCast' _).trans (RingHom.eq_intCast' _).symm
  exact congrArg (fun h : ℤ →+* ℂ => h x.fst + 0) hi

private theorem extension_finrank (n : ℕ) :
    Module.finrank ℤ (TrivSqZeroExt ℤ (Fin n → ℤ)) = 1 + n := by
  let e : TrivSqZeroExt ℤ (Fin n → ℤ) ≃+ ℤ × (Fin n → ℤ) :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_pi]
  simp

private theorem extension_not_reduced {R : Type*} [CommRing R] {n : ℕ}
    (hn : 0 < n) (e : R ≃+* TrivSqZeroExt ℤ (Fin n → ℤ)) : ¬ IsReduced R := by
  intro h
  letI : IsReduced R := h
  let x : TrivSqZeroExt ℤ (Fin n → ℤ) := TrivSqZeroExt.inr (fun _ => 1)
  have hx : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun y : TrivSqZeroExt ℤ (Fin n → ℤ) => y.snd ⟨0, hn⟩) h0
    exact one_ne_zero (show (1 : ℤ) = 0 from h1)
  have hx2 : x * x = 0 := TrivSqZeroExt.inr_mul_inr ℤ _ _
  have hp : IsNilpotent (e.symm x) := by
    refine ⟨2, ?_⟩
    rw [pow_two, ← map_mul, hx2, map_zero]
  exact hx (e.symm.injective ((isNilpotent_iff_eq_zero.mp hp).trans (map_zero e.symm).symm))

/-- The first hypothesis is verified without using any of the remaining cases. -/
theorem squareZeroCase : H1 := by
  intro R _ hfamily
  obtain ⟨n, hn, ⟨e⟩⟩ := hfamily
  constructor
  · rintro ⟨G, _, _, ⟨f⟩⟩
    let ι : virtualCharacterRing G →+* (G → ℂ) := (virtualCharacterRing G).subtype
    exact extension_not_reduced hn e
      (isReduced_of_injective (ι.comp f.toRingHom) (Subtype.val_injective.comp f.injective))
  · intro r b hm
    obtain ⟨m, _, _, _, ⟨points, _⟩⟩ := hm
    have hs : Subsingleton (TrivSqZeroExt ℤ (Fin n → ℤ) →+* ℂ) := one_complex_point n
    have hr : r ≤ 1 := by
      haveI : Subsingleton (Fin r) := ⟨fun i j => points.injective <| by
        have h := hs.elim ((points i).comp e.symm.toRingHom) ((points j).comp e.symm.toRingHom)
        exact RingHom.ext fun x => by
          simpa using DFunLike.congr_fun h (e x)⟩
      simpa using (Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin r)))
    have he := e.toAddEquiv.toIntLinearEquiv.finrank_eq
    rw [extension_finrank] at he
    have hb : Module.finrank ℤ R = r := by simpa using Module.finrank_eq_card_basis b
    omega

end SquareZeroCase

/- Universe transfer: a basis or a realization gives a small model of the ring.
   Changing to this model preserves both evaluation lattices and table codes. -/
private theorem transport_match {R S : Type*} [CommRing R] [CommRing S]
    {r : ℕ} (e : R ≃+* S) (b : Module.Basis (Fin r) ℤ R)
    (c : Module.Basis (Fin r) ℤ S) (hc : ∀ i, c i = e (b i)) :
    boundedMatch b → boundedMatch c := by
  rintro ⟨m, hm, hb, _, points, reps, chars, hrep, σ, hspan⟩
  let ep : (R →+* ℂ) ≃ (S →+* ℂ) :=
    { toFun := fun f => f.comp e.symm.toRingHom
      invFun := fun f => f.comp e.toRingHom
      left_inv := fun f => RingHom.ext fun x => by simp
      right_inv := fun f => RingHom.ext fun x => by simp }
  refine ⟨m, hm, hb, inferInstance, points.trans ep, reps, chars, hrep, σ, ?_⟩
  have hcols : (fun j i : Fin r => (points.trans ep) (σ i) (c j)) =
      fun j i : Fin r => points (σ i) (b j) := by
    funext j i
    rw [hc]
    change points (σ i) (e.symm (e (b j))) = _
    rw [e.symm_apply_apply]
  rw [hcols, hspan]

private theorem transport_basis {R S : Type*} [CommRing R] [CommRing S]
    {r : ℕ} (e : R ≃+* S) (b : Module.Basis (Fin r) ℤ R) :
    ∃ c : Module.Basis (Fin r) ℤ S,
      tableCode c = tableCode b ∧ (boundedMatch c ↔ boundedMatch b) := by
  let c := b.map e.toAddEquiv.toIntLinearEquiv
  have hc (i : Fin r) : c i = e (b i) := Module.Basis.map_apply _ _ _
  have hrepr (x : S) : c.repr x = b.repr (e.symm x) := rfl
  refine ⟨c, ?_, ⟨transport_match e.symm c b ?_, transport_match e b c hc⟩⟩
  · simp only [tableCode, hrepr, hc, ← map_mul, e.symm_apply_apply, map_one]
  · intro i
    rw [hc, e.symm_apply_apply]

private theorem transport_realizable {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : realizable R → realizable S := by
  rintro ⟨G, _, _, ⟨f⟩⟩
  exact ⟨G, inferInstance, inferInstance, ⟨e.symm.trans f⟩⟩

private theorem small_equivalence (h1 : H1) (h2 : H2) (h3 : H3)
    (R : Type*) [CommRing R] [Small.{0} R] :
    realizable R ↔ ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), boundedMatch b := by
  classical
  let S := Shrink.{0} R
  let e : R ≃+* S := (Shrink.ringEquiv R).symm
  have hs : realizable S ↔ ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ S), boundedMatch b := by
    by_cases hf : ∃ n : ℕ, 0 < n ∧ Nonempty (S ≃+* TrivSqZeroExt ℤ (Fin n → ℤ))
    · obtain ⟨hn, hb⟩ := h1 S hf
      exact ⟨fun h => (hn h).elim, fun ⟨r, b, h⟩ => (hb r b h).elim⟩
    · by_cases hr : IsReduced S
      · exact h3 S hr
      · exact h2 S hr hf
  constructor
  · intro h
    obtain ⟨r, b, hb⟩ := hs.mp (transport_realizable e h)
    obtain ⟨c, _, hbc⟩ := transport_basis e.symm b
    exact ⟨r, c, hbc.mpr hb⟩
  · rintro ⟨r, b, hb⟩
    obtain ⟨c, _, hbc⟩ := transport_basis e b
    exact transport_realizable e.symm (hs.mpr ⟨r, c, hbc.mpr hb⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_215770.main := by
  intro h1 h2 h3 h4
  constructor
  · intro R _
    constructor
    · intro h
      have hs : Small.{0} R := by
        obtain ⟨G, _, _, ⟨e⟩⟩ := h
        exact small_of_injective e.injective
      exact (small_equivalence h1 h2 h3 R).mp h
    · rintro ⟨r, b, hb⟩
      have hs : Small.{0} R := small_of_injective b.repr.injective
      exact (small_equivalence h1 h2 h3 R).mpr ⟨r, b, hb⟩
  · obtain ⟨recognize, hcomp, hcorrect⟩ := h4
    refine ⟨recognize, hcomp, ?_⟩
    intro r R _ b
    have hs : Small.{0} R := small_of_injective b.repr.injective
    let e : R ≃+* Shrink.{0} R := (Shrink.ringEquiv R).symm
    obtain ⟨c, hcode, hmatch⟩ := transport_basis e b
    rw [← hcode, ← hmatch]
    exact hcorrect r _ c

end OMA.R_mo_215770_R1
