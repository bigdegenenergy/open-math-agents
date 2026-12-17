import OMAStatements.S_mo_385188
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_385188

namespace OMA.P_mo_385188

open Classical in
noncomputable def upd {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : EastonCond Q where
  val := Function.update c.val κ v
  bounded := by
    obtain ⟨b, hb⟩ := c.bounded
    refine ⟨max b κ, fun i hi => ?_⟩
    by_cases h : i = κ
    · subst h; exact le_max_right _ _
    · rw [Function.update_of_ne h] at hi
      exact le_trans (hb i hi) (le_max_left _ _)
  easton := by
    intro μ hμ
    obtain ⟨α, hα, h⟩ := c.easton μ hμ
    by_cases hk : κ < μ
    · refine ⟨max α κ, max_lt hα hk, fun i hi hne => ?_⟩
      by_cases h' : i = κ
      · subst h'; exact le_max_right _ _
      · rw [Function.update_of_ne h'] at hne
        exact le_trans (h i hi hne) (le_max_left _ _)
    · refine ⟨α, hα, fun i hi hne => ?_⟩
      by_cases h' : i = κ
      · subst h'; exact absurd hi hk
      · rw [Function.update_of_ne h'] at hne
        exact h i hi hne

theorem upd_val {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (c : EastonCond Q) (κ : I) (v : (Q κ).Carrier) :
    (upd c κ v).val = Function.update c.val κ v := by
  unfold upd; congr

theorem ec_ext {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (c d : EastonCond Q) (h : c.val = d.val) : c = d := by
  rcases c with ⟨v, b, e⟩
  rcases d with ⟨v', b', e'⟩
  dsimp only at h
  subst h
  rfl

noncomputable def piK {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset} (κ : I)
    (q : EastonCond Q × EastonCond Q) : EastonCond Q × EastonCond Q :=
  (upd q.1 κ (q.2.val κ), upd q.2 κ (q.1.val κ))

theorem piK_invol {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset} (κ : I)
    (q : EastonCond Q × EastonCond Q) : piK κ (piK κ q) = q := by
  classical
  unfold piK
  refine Prod.ext (ec_ext _ _ ?_) (ec_ext _ _ ?_)
  · funext i
    simp only [upd_val]
    by_cases h : i = κ
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  · funext i
    simp only [upd_val]
    by_cases h : i = κ
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]

theorem piK_fix {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset} (κ : I)
    (q : EastonCond Q × EastonCond Q) (h : q.1.val κ = q.2.val κ) : piK κ q = q := by
  classical
  unfold piK
  refine Prod.ext (ec_ext _ _ ?_) (ec_ext _ _ ?_)
  · simp only [upd_val]; rw [← h]; exact Function.update_eq_self _ _
  · simp only [upd_val]; rw [h]; exact Function.update_eq_self _ _

theorem piK_mono {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset} (κ : I)
    (q r : EastonCond Q × EastonCond Q) (h : ProdCond.le q r) :
    ProdCond.le (piK κ q) (piK κ r) := by
  classical
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold piK; simp only [upd_val]
    by_cases hi : i = κ
    · subst hi; simp only [Function.update_self]; exact h2 i
    · simp only [Function.update_of_ne hi]; exact h1 i
  · unfold piK; simp only [upd_val]
    by_cases hi : i = κ
    · subst hi; simp only [Function.update_self]; exact h1 i
    · simp only [Function.update_of_ne hi]; exact h2 i

theorem top_of_gt {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (c : EastonCond Q) (b κ : I) (hb : ∀ i, c.val i ≠ (Q i).top → i ≤ b) (hk : b < κ) :
    c.val κ = (Q κ).top := by
  by_contra h
  exact absurd (hb κ h) (not_le.mpr hk)

theorem name_fix {I : Type 1} [LinearOrder I]
    (hI : ∀ (ι : Type) (f : ι → I), ∃ b : I, ∀ x : ι, f x < b)
    {Q : I → SplittingPoset} (a : ForcingName (EastonCond Q × EastonCond Q)) :
    ∃ b : I, ∀ κ, b < κ → ForcingName.map (piK κ) a = a := by
  induction a with
  | mk ι sub cond ih =>
    choose f hf using ih
    choose g1 hg1 using fun x => (cond x).1.bounded
    choose g2 hg2 using fun x => (cond x).2.bounded
    obtain ⟨B, hB⟩ := hI ι (fun x => max (f x) (max (g1 x) (g2 x)))
    refine ⟨B, fun κ hκ => ?_⟩
    simp only [ForcingName.map]
    congr 1
    · funext x
      exact hf x κ (lt_of_le_of_lt (le_max_left _ _) (lt_trans (hB x) hκ))
    · funext x
      apply piK_fix
      have hx := lt_trans (hB x) hκ
      rw [top_of_gt (cond x).1 (g1 x) κ (hg1 x)
            (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx),
          top_of_gt (cond x).2 (g2 x) κ (hg2 x)
            (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx)]

end OMA.P_mo_385188

open OMA.P_mo_385188 in
theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  classical
  intro I _ hI Q p a
  obtain ⟨ba, hba⟩ := name_fix hI (Q := Q) a
  obtain ⟨b1, hb1⟩ := p.1.bounded
  obtain ⟨b2, hb2⟩ := p.2.bounded
  obtain ⟨κ, hκ⟩ := hI Unit (fun _ => max ba (max b1 b2))
  have hk := hκ ()
  refine ⟨piK κ, κ, piK_invol κ, ?_, ?_, ?_, ?_, ?_⟩
  · intro q r
    refine ⟨piK_mono κ q r, fun h => ?_⟩
    have := piK_mono κ _ _ h
    rwa [piK_invol, piK_invol] at this
  · apply piK_fix
    rw [top_of_gt p.1 b1 κ hb1
          (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk),
        top_of_gt p.2 b2 κ hb2
          (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk)]
  · exact hba κ (lt_of_le_of_lt (le_max_left _ _) hk)
  · intro q
    unfold piK
    simp only [upd_val, Function.update_self]
    exact ⟨trivial, trivial⟩
  · intro q
    have key : ∃ y z, (Q κ).le y (q.1.val κ) ∧ (Q κ).le z (q.2.val κ) ∧
        ¬ ∃ w, (Q κ).le w y ∧ (Q κ).le w z := by
      by_cases hc : ∃ w, (Q κ).le w (q.1.val κ) ∧ (Q κ).le w (q.2.val κ)
      · obtain ⟨w, hw1, hw2⟩ := hc
        obtain ⟨y, z, hy, hz, hyz⟩ := (Q κ).splitting w
        exact ⟨y, z, (Q κ).le_trans _ _ _ hy hw1, (Q κ).le_trans _ _ _ hz hw2, hyz⟩
      · exact ⟨q.1.val κ, q.2.val κ, (Q κ).le_refl _, (Q κ).le_refl _, hc⟩
    obtain ⟨y, z, hy, hz, hyz⟩ := key
    refine ⟨(upd q.1 κ y, upd q.2 κ z), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [upd_val]
      by_cases hi : i = κ
      · subst hi; simp only [Function.update_self]; exact hy
      · simp only [Function.update_of_ne hi]; exact (Q i).le_refl _
    · simp only [upd_val]
      by_cases hi : i = κ
      · subst hi; simp only [Function.update_self]; exact hz
      · simp only [Function.update_of_ne hi]; exact (Q i).le_refl _
    · rintro ⟨w, hw1, hw2⟩
      apply hyz
      refine ⟨w.val κ, ?_, ?_⟩
      · have := hw1 κ
        simp only [upd_val, Function.update_self] at this
        exact this
      · have := hw2 κ
        unfold piK at this
        simp only [upd_val, Function.update_self] at this
        exact this
