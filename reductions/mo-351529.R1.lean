import OMAStatements.S_mo_351529

/-!
Reduction of mo-351529 to two lemmas.
Credit: @bigdegenenergy

H1 (division algorithm): for any ideal over a field and any monomial order, every
polynomial has a remainder whose monomials are all standard.
H2 (generic support): over an infinite field, finitely many linear functionals that are
each nonzero on the span of the monomials in T all avoid some polynomial whose
support is exactly T.
-/

namespace OMA.R_mo_351529_R1

open Finset MvPolynomial

/-- Division algorithm: every polynomial has a remainder modulo `I` with respect to `m`. -/
def H1 : Prop :=
  ∀ (σ K : Type) [Field K] (I : Ideal (MvPolynomial σ K)) (m : MonomialOrder σ)
    (p : MvPolynomial σ K), ∃ r : MvPolynomial σ K, OMA.S_mo_351529.remainder I m p r

/-- Generic support: avoid finitely many functionals nonzero on the span of `T`. -/
def H2 : Prop :=
  ∀ (σ K : Type) [Field K] [Infinite K] (T : Finset (σ →₀ ℕ))
    (S : Finset (MvPolynomial σ K →ₗ[K] K)),
    (∀ f ∈ S, ∃ t ∈ T, f (monomial t 1) ≠ 0) →
    ∃ p : MvPolynomial σ K, p.support = T ∧ ∀ f ∈ S, f p ≠ 0

section
variable {σ K : Type} [Field K]

lemma rem_zero {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ} {r : MvPolynomial σ K}
    (hI : r ∈ I) (hs : ∀ t ∈ r.support, OMA.S_mo_351529.standard I m t) : r = 0 := by
  by_contra h
  exact hs _ ((m.degree_mem_support_iff r).2 h) r hI h le_rfl

lemma rem_unique {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ} {p r r' : MvPolynomial σ K}
    (h : OMA.S_mo_351529.remainder I m p r) (h' : OMA.S_mo_351529.remainder I m p r') :
    r = r' := by
  classical
  have : r - r' = 0 := by
    apply rem_zero (I := I) (m := m)
    · have := I.sub_mem h'.1 h.1
      convert this using 1; ring
    · intro t ht
      rcases Finset.mem_union.1 (MvPolynomial.support_sub σ r r' ht) with h1 | h1
      exacts [h.2 t h1, h'.2 t h1]
  exact sub_eq_zero.1 this

lemma exists_linear (h1 : H1) (I : Ideal (MvPolynomial σ K)) (m : MonomialOrder σ) :
    ∃ F : Module.End K (MvPolynomial σ K), OMA.S_mo_351529.normal I m F := by
  classical
  choose f hf using h1 σ K I m
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro p q
    apply rem_unique (hf (p + q))
    refine ⟨?_, ?_⟩
    · have := I.add_mem (hf p).1 (hf q).1
      convert this using 1; ring
    · intro t ht
      rcases Finset.mem_union.1 (MvPolynomial.support_add ht) with h | h
      exacts [(hf p).2 t h, (hf q).2 t h]
  · intro c p
    apply rem_unique (hf (c • p))
    refine ⟨?_, ?_⟩
    · have := I.mul_mem_left (C c) (hf p).1
      convert this using 1
      simp [RingHom.id_apply, MvPolynomial.smul_eq_C_mul, mul_sub]
    · intro t ht
      exact (hf p).2 t (MvPolynomial.support_smul ht)

lemma row_eq_zero_iff {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ}
    {F : Module.End K (MvPolynomial σ K)} (hF : OMA.S_mo_351529.normal I m F) (t : σ →₀ ℕ) :
    OMA.S_mo_351529.row F t = 0 ↔ monomial t (1 : K) ∈ I := by
  unfold OMA.S_mo_351529.row
  constructor
  · intro h
    have := (hF (monomial t 1)).1
    rw [h, sub_zero] at this
    exact this
  · intro h
    apply rem_zero (I := I) (m := m)
    · have := I.sub_mem h (hF (monomial t 1)).1
      convert this using 1; ring
    · exact (hF (monomial t 1)).2

lemma table {I : Ideal (MvPolynomial σ K)} {m : MonomialOrder σ}
    {F : Module.End K (MvPolynomial σ K)} (T : Finset (σ →₀ ℕ)) (p : MvPolynomial σ K)
    (hp : p.support ⊆ T) :
    F p = ∑ t ∈ T, coeff t p • OMA.S_mo_351529.row F t := by
  have hp' : p = ∑ t ∈ T, coeff t p • monomial t (1 : K) := by
    conv_lhs => rw [p.as_sum]
    rw [Finset.sum_subset hp]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    · intro t _ ht
      simp only [MvPolynomial.mem_support_iff, not_not] at ht
      simp [ht]
  conv_lhs => rw [hp']
  rw [map_sum]
  simp [map_smul, OMA.S_mo_351529.row]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_351529.main := by
  intro h1 h2 σ K _ _ I
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨F, hF⟩ := exists_linear h1 I m
    refine ⟨F, hF, fun F' hF' => ?_⟩
    exact LinearMap.ext fun p => rem_unique (hF' p) (hF p)
  · intro m G hG F hF p r
    have hstd : ∀ t, OMA.S_mo_351529.standard I m t ↔ ∀ g ∈ G, ¬ m.degree g ≤ t := by
      intro t; constructor
      · intro h g hg; exact h g (hG.1 g hg).1 (hG.1 g hg).2
      · intro h f hf hf0 hle
        obtain ⟨g, hg, hgf⟩ := hG.2 f hf hf0
        exact h g hg (le_trans hgf hle)
    constructor
    · rintro rfl; exact ⟨(hF p).1, fun t ht => (hstd t).1 ((hF p).2 t ht)⟩
    · rintro ⟨h1', h2'⟩
      exact rem_unique (hF p) ⟨h1', fun t ht => (hstd t).2 (h2' t ht)⟩
  · intro T m F hF
    refine ⟨?_, Finset.card_biUnion_le, ?_⟩
    · intro p hp
      refine ⟨table (I := I) (m := m) T p hp, ?_⟩
      intro s hs
      rw [table (I := I) (m := m) T p hp] at hs
      by_contra hns
      apply (MvPolynomial.mem_support_iff.1 hs)
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [MvPolynomial.coeff_smul]
      have : s ∉ (OMA.S_mo_351529.row F t).support := fun h =>
        hns (Finset.mem_biUnion.2 ⟨t, ht, h⟩)
      rw [MvPolynomial.notMem_support_iff.1 this, smul_zero]
    · intro hone
      refine ⟨?_, ?_⟩
      · calc OMA.S_mo_351529.work F T ≤ ∑ t ∈ T, 1 := Finset.sum_le_sum hone
          _ = T.card := by simp
      · intro m' F' hF'
        refine Finset.sum_le_sum fun t ht => ?_
        rcases Nat.eq_zero_or_pos (OMA.S_mo_351529.row F t).support.card with h0 | hpos
        · rw [h0]; exact Nat.zero_le _
        · have hne : OMA.S_mo_351529.row F t ≠ 0 := by
            intro h; rw [h] at hpos; simp at hpos
          have hnI : monomial t (1 : K) ∉ I := fun h => hne ((row_eq_zero_iff hF t).2 h)
          have hne' : OMA.S_mo_351529.row F' t ≠ 0 := fun h =>
            hnI ((row_eq_zero_iff hF' t).1 h)
          have hpos' : 0 < (OMA.S_mo_351529.row F' t).support.card := by
            apply Nat.pos_of_ne_zero
            rw [Ne, Finset.card_eq_zero, MvPolynomial.support_eq_empty]
            exact hne'
          have := hone t ht
          omega
  · intro T W hW F hF
    refine ⟨W.exists_min_image (fun m => OMA.S_mo_351529.work (F m) T) hW,
      W.exists_min_image (fun m => (OMA.S_mo_351529.positions (F m) T).card) hW, ?_⟩
    intro hK
    classical
    obtain ⟨p, hpT, hpS⟩ := h2 σ K T
      (W.biUnion fun m => (OMA.S_mo_351529.positions (F m) T).image
        fun s => (MvPolynomial.lcoeff K s) ∘ₗ F m) (by
      intro f hf
      obtain ⟨m, hm, hf⟩ := Finset.mem_biUnion.1 hf
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.1 hs
      refine ⟨t, ht, ?_⟩
      simpa [MvPolynomial.mem_support_iff, OMA.S_mo_351529.row] using hst)
    refine ⟨p, hpT, fun m hm => ?_⟩
    apply Finset.Subset.antisymm
    · intro s hs
      rw [table (I := I) (m := m) T p hpT.le] at hs
      by_contra hns
      apply (MvPolynomial.mem_support_iff.1 hs)
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [MvPolynomial.coeff_smul]
      have : s ∉ (OMA.S_mo_351529.row (F m) t).support := fun h =>
        hns (Finset.mem_biUnion.2 ⟨t, ht, h⟩)
      rw [MvPolynomial.notMem_support_iff.1 this, smul_zero]
    · intro s hs
      have := hpS ((MvPolynomial.lcoeff K s) ∘ₗ F m)
        (Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_image.2 ⟨s, hs, rfl⟩⟩)
      simpa [MvPolynomial.mem_support_iff] using this

end OMA.R_mo_351529_R1
