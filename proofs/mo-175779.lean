import OMAStatements.S_mo_175779
import Mathlib

open OMA.S_mo_175779

namespace OMA.P_mo_175779

lemma ne_zero_or {K : Type} [Field K] (t : { t : K × K // t ≠ (0, 0) }) :
    t.1.1 ≠ 0 ∨ t.1.2 ≠ 0 := by
  by_contra h
  push_neg at h
  exact t.2 (Prod.ext h.1 h.2)

lemma rel_sol {K : Type} [Field K] (a b : K) (hab : a ≠ 0 ∨ b ≠ 0)
    (u v : { t : K × K // t ≠ (0, 0) })
    (hu : u.1.1 * a + u.1.2 * b = 0) (hv : v.1.1 * a + v.1.2 * b = 0) :
    p1Rel K u v := by
  have hdet : u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0 := by
    rcases hab with ha | hb
    · have : a * (u.1.1 * v.1.2 - u.1.2 * v.1.1) = 0 := by
        linear_combination v.1.2 * hu - u.1.2 * hv
      exact (mul_eq_zero.mp this).resolve_left ha
    · have : b * (u.1.1 * v.1.2 - u.1.2 * v.1.1) = 0 := by
        linear_combination u.1.1 * hv - v.1.1 * hu
      exact (mul_eq_zero.mp this).resolve_left hb
  rcases ne_zero_or u with h1 | h2
  · have hv1 : v.1.1 ≠ 0 := by
      intro e
      rw [e, mul_zero, sub_zero] at hdet
      have : v.1.2 = 0 := (mul_eq_zero.mp hdet).resolve_left h1
      exact v.2 (Prod.ext e this)
    refine ⟨v.1.1 / u.1.1, div_ne_zero hv1 h1, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination -hdet
  · have hv2 : v.1.2 ≠ 0 := by
      intro e
      rw [e, mul_zero, zero_sub, neg_eq_zero] at hdet
      have : v.1.1 = 0 := (mul_eq_zero.mp hdet).resolve_left h2
      exact v.2 (Prod.ext this e)
    refine ⟨v.1.2 / u.1.2, div_ne_zero hv2 h2, ?_, ?_⟩
    · field_simp
      linear_combination hdet
    · field_simp

lemma part1a {K X : Type} [Field K] (s0 s1 : X → K) (x : X) (hx : s0 x ≠ 0 ∨ s1 x ≠ 0) :
    ∃! p : P1 K, inPencilGraph s0 s1 x p := by
  have hne : ((s1 x, -s0 x) : K × K) ≠ (0, 0) := by
    intro h
    simp only [Prod.mk.injEq, neg_eq_zero] at h
    tauto
  refine ⟨Quotient.mk _ ⟨(s1 x, -s0 x), hne⟩, ?_, ?_⟩
  · show s1 x * s0 x + -s0 x * s1 x = 0
    ring
  · intro p hp
    induction p using Quotient.inductionOn with
    | h t =>
      exact Quotient.sound (rel_sol (s0 x) (s1 x) hx t ⟨_, hne⟩ hp (by simp only; ring))

lemma part1b {K X : Type} [Field K] (s0 s1 : X → K) (x : X) (hx : s0 x = 0 ∧ s1 x = 0) :
    ∀ p : P1 K, inPencilGraph s0 s1 x p := by
  intro p
  induction p using Quotient.inductionOn with
  | h t =>
    show t.1.1 * s0 x + t.1.2 * s1 x = 0
    rw [hx.1, hx.2]
    ring

noncomputable def toOpt (K : Type) [Field K] : P1 K → Option K := by
  classical
  exact Quotient.lift (fun t => if t.1.2 = 0 then none else some (t.1.1 / t.1.2)) (by
    rintro u v ⟨c, hc, h1, h2⟩
    rw [← h1, ← h2]
    by_cases hu : u.1.2 = 0
    · simp [hu]
    · rw [if_neg hu, if_neg (mul_ne_zero hc hu), mul_div_mul_left _ _ hc])

def ofOpt (K : Type) [Field K] : Option K → P1 K
  | none => Quotient.mk _ ⟨(1, 0), by simp⟩
  | some a => Quotient.mk _ ⟨(a, 1), by simp⟩

noncomputable def equivOpt (K : Type) [Field K] : P1 K ≃ Option K where
  toFun := toOpt K
  invFun := ofOpt K
  left_inv p := by
    classical
    induction p using Quotient.inductionOn with
    | h t =>
      obtain ⟨⟨t1, t2⟩, ht⟩ := t
      by_cases h2 : t2 = 0
      · subst h2
        have h1 : t1 ≠ 0 := by rintro rfl; exact ht rfl
        have e : toOpt K (Quotient.mk _ ⟨(t1, 0), ht⟩) = none := by
          simp [toOpt]
        rw [e]
        exact Quotient.sound ⟨t1, h1, mul_one _, mul_zero _⟩
      · have e : toOpt K (Quotient.mk _ ⟨(t1, t2), ht⟩) = some (t1 / t2) := by
          simp [toOpt, h2]
        rw [e]
        exact Quotient.sound ⟨t2, h2, by field_simp, mul_one _⟩
  right_inv o := by
    classical
    cases o with
    | none => simp [toOpt, ofOpt]
    | some a => simp [toOpt, ofOpt]

end OMA.P_mo_175779

open OMA.P_mo_175779 in
theorem OMA.solution : type_of% @OMA.S_mo_175779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K X _ s0 s1
    exact ⟨fun x hx => part1a s0 s1 x hx, fun x hx => part1b s0 s1 x hx⟩
  · intro K X _ s0 s1
    refine ⟨fun x hx => part1b s0 s1 x hx, ?_⟩
    intro x p1 p2 hne h1 h2
    by_contra hB
    have hx : s0 x ≠ 0 ∨ s1 x ≠ 0 := by tauto
    obtain ⟨q, _, hq⟩ := part1a s0 s1 x hx
    exact hne ((hq p1 h1).trans (hq p2 h2).symm)
  · intro K V _ _ hV s0x s1x ds0 ds1
    constructor
    · intro hs t0 t1 _ hall
      obtain ⟨v⟩ := hV
      have h0 := hall v 0 0
      have h1 := hall v 1 0
      have h2 := hall v 0 1
      rcases hs with h | h
      · apply h; linear_combination h1 - h0
      · apply h; linear_combination h2 - h0
    · rintro ⟨h0, h1⟩
      constructor
      · intro H a b hab
        by_contra hn
        have hne : (a, b) ≠ ((0 : K), (0 : K)) := by
          intro e
          simp only [Prod.mk.injEq] at e
          exact hn e
        exact H a b hne (fun v u0 u1 => by rw [h0, h1]; simpa using hab v)
      · intro H t0 t1 ht hall
        apply ht
        have := H t0 t1 (fun v => by have := hall v 0 0; simpa [h0, h1] using this)
        rw [this.1, this.2]
  · intro K X _ _ _ _ _ s0 s1
    classical
    let iP : Fintype (P1 K) := Fintype.ofEquiv (Option K) (equivOpt K).symm
    have hP : Fintype.card (P1 K) = Fintype.card K + 1 := by
      rw [Fintype.card_congr (equivOpt K), Fintype.card_option]
    refine ⟨iP, inferInstance, inferInstance, hP, ?_⟩
    have e : PencilGraph s0 s1 ≃ Σ x : X, { p : P1 K // inPencilGraph s0 s1 x p } :=
      Equiv.subtypeProdEquivSigmaSubtype (fun x p => inPencilGraph s0 s1 x p)
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hf : ∀ x, Fintype.card { p : P1 K // inPencilGraph s0 s1 x p } =
        if (s0 x = 0 ∧ s1 x = 0) then Fintype.card K + 1 else 1 := by
      intro x
      split_ifs with hx
      · rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (part1b s0 s1 x hx)), hP]
      · obtain ⟨q, hq, huniq⟩ := part1a s0 s1 x (by tauto)
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨q, hq⟩, fun ⟨p, hp⟩ => Subtype.ext (huniq p hp)⟩
    rw [Finset.sum_congr rfl (fun x _ => hf x), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (fun x => s0 x = 0 ∧ s1 x = 0)
    rw [Finset.card_univ] at this
    rw [← this]
    ring
