import OMAStatements.S_mo_479486
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

open OMA.S_mo_479486 unitInterval

namespace OMA.P_mo_479486

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma near_pencil {a : A} (ha : IsUnit a) :
    ∃ ε > 0, ∀ b : A, dist b a < ε → SplitPencil a b := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Units.isOpen a ha
  refine ⟨ε, hε, fun b hb t ht₀ ht₁ => hball (Metric.mem_ball.mpr ?_)⟩
  have heq : (1 - t) • a + t • b - a = t • (b - a) := by
    simp [sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
  rw [dist_eq_norm] at hb
  exact (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans_lt hb

lemma joined_iff_chain {S : Set A} (hu : ∀ a : S, IsUnit (a : A))
    (hp : ∀ a b : S, SplitPencil (a : A) (b : A) → Joined a b) (a b : S) :
    Joined a b ↔ ByExactSequences S a b := by
  constructor
  · rintro ⟨p⟩
    let C : Set I := {t | ByExactSequences S a (p t)}
    have hnear (t : I) : ∃ ε > 0, ∀ s ∈ Metric.ball t ε,
        ByExactSequences S (p t) (p s) := by
      obtain ⟨δ, hδ, hδp⟩ := near_pencil (hu (p t))
      have hcont : Continuous (fun s : I => (p s : A)) :=
        continuous_subtype_val.comp p.continuous
      obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
      exact ⟨ε, hε, fun s hs => Relation.EqvGen.rel _ _ (hδp _ (h (Metric.mem_ball.mp hs)))⟩
    have hopen : IsOpen C := Metric.isOpen_iff.mpr fun t ht => by
      obtain ⟨ε, hε, h⟩ := hnear t
      exact ⟨ε, hε, fun s hs => Relation.EqvGen.trans _ _ _ ht (h s hs)⟩
    have hclosed : IsClosed C := isOpen_compl_iff.mp <| Metric.isOpen_iff.mpr fun t ht => by
      obtain ⟨ε, hε, h⟩ := hnear t
      refine ⟨ε, hε, fun s hs hsC => ht ?_⟩
      exact Relation.EqvGen.trans _ _ _ hsC (Relation.EqvGen.symm _ _ (h s hs))
    have hzero : (0 : I) ∈ C := by
      change ByExactSequences S a (p 0)
      rw [p.source]
      exact Relation.EqvGen.refl _
    have hone : (1 : I) ∈ C := by
      rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hzero⟩]
      trivial
    change ByExactSequences S a (p 1) at hone
    simpa only [p.target] using hone
  · intro h
    induction h with
    | rel x y h => exact hp x y h
    | refl x => exact Joined.refl x
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

lemma involution_unit {x : A} (hx : x * x = 1) : IsUnit x :=
  ⟨⟨x, x, hx, hx⟩, rfl⟩

lemma gradation_path (G : Set A) (x y : Gradations G)
    (hp : SplitPencil (x : A) (y : A)) : Joined x y := by
  let a : A := x
  let b : A := y
  have ha : a * a = 1 := x.property.1
  have hb : b * b = 1 := y.property.1
  let c (s : I) : A := (1 - (s : ℝ) / 2) • (1 : A) + ((s : ℝ) / 2) • (b * a)
  have hc (s : I) : IsUnit (c s) := by
    have h := (hp ((s : ℝ) / 2) (by linarith [s.property.1]) (by linarith [s.property.2])).mul
      (involution_unit ha)
    change IsUnit (((1 - (s : ℝ) / 2) • a + ((s : ℝ) / 2) • b) * a) at h
    simpa only [c, add_mul, smul_mul_assoc, ha] using h
  have hcc : Continuous c := by
    dsimp [c]
    fun_prop
  let f (s : I) : A := c s * a * Ring.inverse (c s)
  have hf : Continuous f := by
    have hi : Continuous (fun s => Ring.inverse (c s)) := continuous_iff_continuousAt.mpr fun s => by
      obtain ⟨u, hu⟩ := hc s
      have hi := NormedRing.inverse_continuousAt u
      rw [hu] at hi
      exact hi.comp hcc.continuousAt
    exact (hcc.mul continuous_const).mul hi
  have hfc (s : I) : f s * c s = c s * a :=
    Ring.inverse_mul_cancel_right _ _ (hc s)
  have hcancel (s : I) (u v : A) (h : u * c s = v * c s) : u = v := by
    simpa only [Ring.mul_inverse_cancel_right _ _ (hc s)] using
      congrArg (fun z => z * Ring.inverse (c s)) h
  have hG (s : I) : f s ∈ Gradations G := by
    refine ⟨hcancel s _ _ ?_, fun g hg => hcancel s _ _ ?_⟩
    · rw [mul_assoc, hfc, ← mul_assoc, hfc, mul_assoc, ha, mul_one, one_mul]
    · have hag : a * g = -(g * a) := x.property.2 g hg
      have hbg : b * g = -(g * b) := y.property.2 g hg
      have habg : (b * a) * g = g * (b * a) := by
        rw [mul_assoc, hag, mul_neg, ← mul_assoc, hbg, neg_mul, neg_neg, mul_assoc]
      have hcg : c s * g = g * c s := by
        simp only [c, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, habg, one_mul, mul_one]
      rw [mul_assoc, ← hcg, ← mul_assoc, hfc, mul_assoc, hag, mul_neg, ← mul_assoc,
        hcg, mul_assoc, neg_mul, mul_assoc, hfc]
  refine ⟨{ toFun := fun s => ⟨f s, hG s⟩
            continuous_toFun := hf.subtype_mk _
            source' := Subtype.ext (hcancel 0 _ _ ?_)
            target' := Subtype.ext (hcancel 1 _ _ ?_) }⟩
  · change f 0 * c 0 = a * c 0
    rw [hfc]
    simp [c]
  · change f 1 * c 1 = b * c 1
    rw [hfc]
    have he : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
    simp only [c, show ((1 : I) : ℝ) = 1 from rfl, he, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    rw [mul_assoc b a a, ha, mul_one, ← mul_assoc b b a, hb, one_mul]
    exact add_comm _ _

end OMA.P_mo_479486

open OMA.P_mo_479486

theorem OMA.solution : type_of% @OMA.S_mo_479486.main := by
  intro A _ _ _
  constructor
  · intro a b
    apply joined_iff_chain (fun x => x.property) _ a b
    intro x y h
    apply JoinedIn.joined_subtype
    apply JoinedIn.ofLine (f := fun t : ℝ => (1 - t) • (x : A) + t • (y : A))
    · fun_prop
    · simp
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      exact h t ht.1 ht.2
  · intro G a b
    exact joined_iff_chain (fun x => involution_unit x.property.1) (gradation_path G) a b
