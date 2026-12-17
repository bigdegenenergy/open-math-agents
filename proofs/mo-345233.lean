import OMAStatements.S_mo_345233
import Mathlib

open OMA.S_mo_345233 unitInterval Topology

namespace OMA.P_mo_345233

/-! ### Generic helpers -/

def imul (s t : I) : I := ⟨(s : ℝ) * t, mul_mem s.2 t.2⟩

lemma continuous_imul : Continuous fun p : I × I => imul p.1 p.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _

lemma imul_zero_right (s : I) : imul s 0 = 0 :=
  Subtype.ext (show (s : ℝ) * ((0 : I) : ℝ) = ((0 : I) : ℝ) by simp)

lemma imul_one_one : imul 1 1 = 1 :=
  Subtype.ext (show ((1 : I) : ℝ) * ((1 : I) : ℝ) = ((1 : I) : ℝ) by simp)

lemma contQ {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (s : Setoid X)
    (g : Quotient s × I → Z) (hg : Continuous fun p : X × I => g (Quotient.mk s p.1, p.2)) :
    Continuous g :=
  Topology.IsQuotientMap.continuous_lift_prod_left (isQuotientMap_quotient_mk' (s := s)) hg

lemma t2_of_sep {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] [T2Space W]
    (h : ∀ a b : Z, a ≠ b → ∃ f : Z → W, Continuous f ∧ f a ≠ f b) : T2Space Z := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨f, hf, hne⟩ := h a b hab
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hne
  exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage hf, hv.preimage hf, hau, hbv, huv.preimage f⟩

/-! ### Levels -/

def levS (Y : Type) : Susp Y → I :=
  Quotient.lift (fun p : Y × I => p.2) (fun a b h => by
    rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rfl
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm)

lemma continuous_levS (Y : Type) [TopologicalSpace Y] : Continuous (levS Y) :=
  Continuous.quotient_lift continuous_snd _

def levC (Y : Type) : Cone Y → I :=
  Quotient.lift (fun p : Y × I => p.2) (fun a b h => by
    rcases h with rfl | ⟨h1, h2⟩
    · rfl
    · exact h1.trans h2.symm)

lemma continuous_levC (Y : Type) [TopologicalSpace Y] : Continuous (levC Y) :=
  Continuous.quotient_lift continuous_snd _

lemma susp_eq_base {Y : Type} (c : Susp Y) (y₀ : Y) :
    levS Y c = 1 ↔ c = Quotient.mk (suspSetoid Y) (y₀, 1) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  constructor
  · intro h
    exact Quotient.sound (Or.inr (Or.inr ⟨h, rfl⟩))
  · intro h
    rw [h]
    rfl

lemma levC_eq_one {Y : Type} (c : Cone Y) :
    levC Y c = 1 ↔ ∃ y, c = Quotient.mk (coneSetoid Y) (y, 1) := by
  obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep c
  constructor
  · intro h
    change s = 1 at h
    subst h
    exact ⟨y, rfl⟩
  · rintro ⟨y', h⟩
    rw [h]
    rfl

/-! ### Separation in the suspension -/

def phiS (Y : Type) (g : Y → I) : Susp Y → ℝ :=
  Quotient.lift (fun p : Y × I => (g p.1 : ℝ) * p.2 * (1 - p.2)) (fun a b h => by
    rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rfl
    · simp [h1, h2]
    · simp [h1, h2])

lemma continuous_phiS (Y : Type) [TopologicalSpace Y] (g : Y → I) (hg : Continuous g) :
    Continuous (phiS Y g) :=
  Continuous.quotient_lift
    (((continuous_subtype_val.comp (hg.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))) _

lemma sepS (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (a b : Susp Y)
    (hab : a ≠ b) : ∃ f : Susp Y → ℝ × ℝ, Continuous f ∧ f a ≠ f b := by
  obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨y', s'⟩, rfl⟩ := Quotient.exists_rep b
  by_cases hs : s = s'
  · subst hs
    have hy : y ≠ y' := by
      rintro rfl
      exact hab rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hab (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hs1 : s ≠ 1 := by
      rintro rfl
      exact hab (Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    obtain ⟨g, hg, hgy, hgy'⟩ :=
      CompletelyRegularSpace.completely_regular y {y'} isClosed_singleton (by simpa using hy)
    refine ⟨fun c => ((levS Y c : ℝ), phiS Y g c),
      (continuous_subtype_val.comp (continuous_levS Y)).prodMk (continuous_phiS Y g hg), ?_⟩
    intro h
    have e : (g y : ℝ) * s * (1 - s) = (g y' : ℝ) * s * (1 - s) := congrArg Prod.snd h
    have h0 : ((g y : I) : ℝ) = 0 := by rw [hgy]; rfl
    have h1 : ((g y' : I) : ℝ) = 1 := by rw [hgy' (Set.mem_singleton _)]; rfl
    rw [h0, h1] at e
    have e2 : (s : ℝ) * (1 - s) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp e2 with e3 | e3
    · exact hs0 (Subtype.ext e3)
    · exact hs1 (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))
  · refine ⟨fun c => ((levS Y c : ℝ), (0 : ℝ)),
      (continuous_subtype_val.comp (continuous_levS Y)).prodMk continuous_const, ?_⟩
    intro h
    exact hs (Subtype.ext (congrArg Prod.fst h))

lemma t2Susp (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    T2Space (Susp Y) :=
  t2_of_sep (W := ℝ × ℝ) (sepS Y)

/-! ### Scaling a cone point -/

def scF (Y : Type) (c : Cone Y) (t : I) : Susp Y :=
  Quotient.lift (fun a : Y × I => (Quotient.mk (suspSetoid Y) (a.1, imul a.2 t) : Susp Y))
    (fun a b h => by
      rcases h with rfl | ⟨h1, h2⟩
      · rfl
      · apply Quotient.sound
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · show imul a.2 t = 0
          rw [h1]
          exact Subtype.ext (show ((0 : I) : ℝ) * t = ((0 : I) : ℝ) by simp)
        · show imul b.2 t = 0
          rw [h2]
          exact Subtype.ext (show ((0 : I) : ℝ) * t = ((0 : I) : ℝ) by simp)) c

lemma continuous_scF (Y : Type) [TopologicalSpace Y] :
    Continuous fun p : Cone Y × I => scF Y p.1 p.2 := by
  apply contQ (coneSetoid Y) (fun p : Cone Y × I => scF Y p.1 p.2)
  exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_imul.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

lemma levS_scF (Y : Type) (c : Cone Y) (t : I) :
    (levS Y (scF Y c t) : ℝ) = (levC Y c : ℝ) * t := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  rfl

lemma scF_zero (Y : Type) (c c' : Cone Y) : scF Y c 0 = scF Y c' 0 := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  obtain ⟨p', rfl⟩ := Quotient.exists_rep c'
  exact Quotient.sound (Or.inr (Or.inl ⟨imul_zero_right _, imul_zero_right _⟩))

lemma scF_inj (Y : Type) (c c' : Cone Y) (t : I) (ht0 : (0 : ℝ) < t) (ht1 : (t : ℝ) < 1)
    (h : scF Y c t = scF Y c' t) : c = c' := by
  obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨y', s'⟩, rfl⟩ := Quotient.exists_rep c'
  have h' := Quotient.exact h
  rcases h' with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hy : y = y' := congrArg Prod.fst h'
    have hst : (s : ℝ) * t = (s' : ℝ) * t := congrArg (fun p : Y × I => (p.2 : ℝ)) h'
    have hss : s = s' := Subtype.ext (mul_right_cancel₀ (ne_of_gt ht0) hst)
    rw [hy, hss]
  · have e1 : (s : ℝ) * t = 0 := congrArg Subtype.val h1
    have e2 : (s' : ℝ) * t = 0 := congrArg Subtype.val h2
    have hs : s = 0 := Subtype.ext ((mul_eq_zero.mp e1).resolve_right (ne_of_gt ht0))
    have hs' : s' = 0 := Subtype.ext ((mul_eq_zero.mp e2).resolve_right (ne_of_gt ht0))
    exact Quotient.sound (Or.inr ⟨hs, hs'⟩)
  · exfalso
    have e1 : (s : ℝ) * t = 1 := congrArg Subtype.val h1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    nlinarith

/-! ### The scaling map on the join -/

def sc (n : ℕ) (Y : Type) (p : JoinSpace n Y × I) : Fin n → Susp Y :=
  fun i => scF Y (Subtype.val p.1 i) p.2

lemma continuous_sc (n : ℕ) (Y : Type) [TopologicalSpace Y] : Continuous (sc n Y) :=
  continuous_pi fun i => (continuous_scF Y).comp
    (f := fun a : JoinSpace n Y × I => (Subtype.val a.1 i, a.2))
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)

lemma join_lev (n : ℕ) (Y : Type) (z : JoinSpace n Y) :
    ∃ i, levC Y (Subtype.val z i) = 1 := by
  obtain ⟨i, y, h⟩ := Subtype.property z
  exact ⟨i, by rw [h]; rfl⟩

lemma levS_sc (n : ℕ) (Y : Type) (z : JoinSpace n Y) (t : I) (i : Fin n) :
    (levS Y (sc n Y (z, t) i) : ℝ) = (levC Y (Subtype.val z i) : ℝ) * t :=
  levS_scF Y _ t

lemma sc_lev_lt (n : ℕ) (Y : Type) (z : JoinSpace n Y) (t : I) (ht : t < 1) (i : Fin n) :
    (levS Y (sc n Y (z, t) i) : ℝ) < 1 := by
  rw [levS_sc]
  have h1 : (levC Y (Subtype.val z i) : ℝ) ≤ 1 := (levC Y (Subtype.val z i)).2.2
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have ht' : (t : ℝ) < 1 := unitInterval.coe_lt_one.mpr ht
  nlinarith

lemma sc_one_lev (n : ℕ) (Y : Type) (z : JoinSpace n Y) :
    ∃ i, levS Y (sc n Y (z, 1) i) = 1 := by
  obtain ⟨i, hi⟩ := join_lev n Y z
  refine ⟨i, Subtype.ext ?_⟩
  rw [levS_sc, hi]
  simp

lemma sc_ne_base (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (z : JoinSpace n Y) (t : I) (ht : t < 1)
    (i : Fin n) : sc n Y (z, t) i ≠ (pointedSusp Y y₀).base := by
  intro h
  have := sc_lev_lt n Y z t ht i
  rw [h] at this
  have e : (levS Y (pointedSusp Y y₀).base : ℝ) = 1 := rfl
  rw [e] at this
  exact lt_irrefl _ this

lemma sc_one_fw (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (z : JoinSpace n Y) :
    ∃ i, sc n Y (z, 1) i = (pointedSusp Y y₀).base := by
  obtain ⟨i, hi⟩ := sc_one_lev n Y z
  exact ⟨i, (susp_eq_base _ y₀).mp hi⟩

lemma scEq (n : ℕ) (Y : Type) {z z' : JoinSpace n Y} {t t' : I}
    (h : sc n Y (z, t) = sc n Y (z', t')) (ht : t < 1) (ht' : t' < 1) :
    t = t' ∧ (t = 0 ∨ z = z') := by
  have key : ∀ {z z' : JoinSpace n Y} {t t' : I},
      sc n Y (z, t) = sc n Y (z', t') → (t : ℝ) ≤ t' := by
    intro z z' t t' h
    obtain ⟨i, hi⟩ := join_lev n Y z
    have e := congrArg (fun x => (levS Y (x i) : ℝ)) h
    simp only [levS_sc] at e
    have hi' : (levC Y (Subtype.val z i) : ℝ) = 1 := by rw [hi]; rfl
    rw [hi', one_mul] at e
    rw [e]
    exact mul_le_of_le_one_left t'.2.1 (levC Y (Subtype.val z' i)).2.2
  have htt : t = t' := Subtype.ext (le_antisymm (key h) (key h.symm))
  subst htt
  refine ⟨rfl, ?_⟩
  by_cases h0 : t = 0
  · exact Or.inl h0
  · right
    have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun e => h0 (Subtype.ext e.symm))
    exact Subtype.ext (funext fun i =>
      scF_inj Y _ _ t ht0 (unitInterval.coe_lt_one.mpr ht) (congrFun h i))

lemma sc_eq_cases (n : ℕ) (Y : Type) {z z' : JoinSpace n Y} {t t' : I}
    (h : sc n Y (z, t) = sc n Y (z', t')) :
    (t = 1 ∧ t' = 1) ∨ (t = t' ∧ (t = 0 ∨ z = z')) := by
  by_cases ht : t = 1 <;> by_cases ht' : t' = 1
  · exact Or.inl ⟨ht, ht'⟩
  · exfalso
    subst ht
    obtain ⟨i, hi⟩ := sc_one_lev n Y z
    rw [h] at hi
    have := sc_lev_lt n Y z' t' (unitInterval.lt_one_iff_ne_one.mpr ht') i
    rw [hi] at this
    simp at this
  · exfalso
    subst ht'
    obtain ⟨i, hi⟩ := sc_one_lev n Y z'
    rw [← h] at hi
    have := sc_lev_lt n Y z t (unitInterval.lt_one_iff_ne_one.mpr ht) i
    rw [hi] at this
    simp at this
  · exact Or.inr (scEq n Y h (unitInterval.lt_one_iff_ne_one.mpr ht)
      (unitInterval.lt_one_iff_ne_one.mpr ht'))

/-! ### The attaching map and the mapping cone homeomorphism -/

def mu (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (z : JoinSpace n Y) : FatWedge n (pointedSusp Y y₀) :=
  Subtype.mk (sc n Y (z, 1)) (sc_one_fw n Y y₀ z)

lemma continuous_mu (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Continuous (mu n Y y₀) :=
  Continuous.subtype_mk ((continuous_sc n Y).comp (continuous_id.prodMk continuous_const)) _

def phi0 (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    (JoinSpace n Y × I) ⊕ FatWedge n (pointedSusp Y y₀) → (Fin n → (pointedSusp Y y₀).carrier) :=
  Sum.elim (sc n Y) (fun w => Subtype.val w)

lemma phi0_wd (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (a b : (JoinSpace n Y × I) ⊕ FatWedge n (pointedSusp Y y₀))
    (h : (mappingConeSetoid (mu n Y y₀)).r a b) : phi0 n Y y₀ a = phi0 n Y y₀ b := by
  rcases h with rfl | ⟨c₁, c₂, rfl, rfl⟩ | ⟨c₁, c₂, rfl, rfl, hμ⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · rfl
  · funext i
    exact scF_zero Y _ _
  · exact congrArg Subtype.val hμ
  · rfl
  · rfl

def Phi (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    MappingCone (mu n Y y₀) → (Fin n → (pointedSusp Y y₀).carrier) :=
  Quotient.lift (phi0 n Y y₀) (fun a b h => phi0_wd n Y y₀ a b h)

lemma continuous_Phi (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Continuous (Phi n Y y₀) :=
  Continuous.quotient_lift (Continuous.sumElim (continuous_sc n Y) continuous_subtype_val) _

lemma inl_inl (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) {z z' : JoinSpace n Y} {t t' : I}
    (h : sc n Y (z, t) = sc n Y (z', t')) :
    (Quotient.mk (mappingConeSetoid (mu n Y y₀)) (Sum.inl (z, t)) : MappingCone (mu n Y y₀)) =
      Quotient.mk _ (Sum.inl (z', t')) := by
  rcases sc_eq_cases n Y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact Quotient.sound (Or.inr (Or.inr (Or.inl ⟨z, z', rfl, rfl, Subtype.ext h⟩)))
  · exact Quotient.sound (Or.inr (Or.inl ⟨z, z', rfl, rfl⟩))
  · rfl

lemma inl_inr (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) {z : JoinSpace n Y} {t : I}
    {w : FatWedge n (pointedSusp Y y₀)} (h : sc n Y (z, t) = Subtype.val w) :
    (Quotient.mk (mappingConeSetoid (mu n Y y₀)) (Sum.inl (z, t)) : MappingCone (mu n Y y₀)) =
      Quotient.mk _ (Sum.inr w) := by
  by_cases ht : t = 1
  · subst ht
    have hw : w = mu n Y y₀ z := Subtype.ext h.symm
    subst hw
    exact Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩))))
  · exfalso
    obtain ⟨i, hi⟩ := Subtype.property w
    exact sc_ne_base n Y y₀ z t (unitInterval.lt_one_iff_ne_one.mpr ht) i
      (by rw [h]; exact hi)

lemma Phi_inj (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Function.Injective (Phi n Y y₀) := by
  intro a b hab
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  obtain ⟨v, rfl⟩ := Quotient.exists_rep b
  change phi0 n Y y₀ u = phi0 n Y y₀ v at hab
  rcases u with ⟨z, t⟩ | w <;> rcases v with ⟨z', t'⟩ | w'
  · exact inl_inl n Y y₀ hab
  · exact inl_inr n Y y₀ hab
  · exact (inl_inr n Y y₀ hab.symm).symm
  · have : w = w' := Subtype.ext hab
    rw [this]

lemma Phi_surj (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (hn : 1 ≤ n) :
    Function.Surjective (Phi n Y y₀) := by
  intro x
  by_cases hx : ∃ i, x i = (pointedSusp Y y₀).base
  · exact ⟨Quotient.mk _ (Sum.inr (Subtype.mk x hx)), rfl⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let q : Fin n → Y × I := fun i => Quotient.out (s := suspSetoid Y) (x i)
    have hq : ∀ i, Quotient.mk (suspSetoid Y) (q i) = x i := fun i => Quotient.out_eq _
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ((q i).2 : ℝ))
    by_cases hT : ((q m).2 : ℝ) = 0
    · let c₀ : JoinSpace n Y :=
        Subtype.mk (fun _ => Quotient.mk (coneSetoid Y) (y₀, 1)) ⟨⟨0, hn⟩, y₀, rfl⟩
      refine ⟨Quotient.mk _ (Sum.inl (c₀, 0)), ?_⟩
      funext i
      show scF Y (Quotient.mk (coneSetoid Y) (y₀, 1)) 0 = x i
      rw [← hq i]
      have hi0 : (q i).2 = 0 := by
        apply Subtype.ext
        have h1 : ((q i).2 : ℝ) ≤ (q m).2 := hm i
        have h2 : (0 : ℝ) ≤ (q i).2 := (q i).2.2.1
        show ((q i).2 : ℝ) = 0
        linarith
      exact Quotient.sound (Or.inr (Or.inl ⟨imul_zero_right _, hi0⟩))
    · have hTpos : (0 : ℝ) < (q m).2 := lt_of_le_of_ne (q m).2.2.1 (Ne.symm hT)
      let z : Fin n → Cone Y := fun i =>
        Quotient.mk (coneSetoid Y)
          ((q i).1, ⟨((q i).2 : ℝ) / (q m).2, div_mem (q i).2.2.1 (q m).2.2.1 (hm i)⟩)
      have hz : ∃ i : Fin n, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1) :=
        ⟨m, (q m).1, congrArg (Quotient.mk (coneSetoid Y))
          (Prod.ext rfl (Subtype.ext (show ((q m).2 : ℝ) / (q m).2 = 1 from div_self hT)))⟩
      refine ⟨Quotient.mk _ (Sum.inl (Subtype.mk z hz, (q m).2)), ?_⟩
      funext i
      show Quotient.mk (suspSetoid Y) ((q i).1, imul ⟨((q i).2 : ℝ) / (q m).2, _⟩ (q m).2) = x i
      rw [← hq i]
      exact congrArg (Quotient.mk (suspSetoid Y)) (Prod.ext rfl (Subtype.ext
        (show ((q i).2 : ℝ) / (q m).2 * (q m).2 = (q i).2 from div_mul_cancel₀ _ hT)))

/-! ### Compactness -/

lemma compactJ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] :
    CompactSpace (JoinSpace n Y) := by
  have : CompactSpace (Cone Y) := Quotient.compactSpace
  have hc : IsClosed {z : Fin n → Cone Y | ∃ i, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1)} := by
    have : {z : Fin n → Cone Y | ∃ i, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1)} =
        ⋃ i, {z | levC Y (z i) = 1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, levC_eq_one]
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_levC Y).comp (continuous_apply i)) continuous_const
  exact isCompact_iff_compactSpace.mp hc.isCompact

lemma compactFW (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) :
    CompactSpace (FatWedge n (pointedSusp Y y₀)) := by
  have : T2Space (pointedSusp Y y₀).carrier := t2Susp Y
  have : CompactSpace (pointedSusp Y y₀).carrier := (Quotient.compactSpace : CompactSpace (Susp Y))
  have hc : IsClosed {f : Fin n → (pointedSusp Y y₀).carrier | ∃ i, f i = (pointedSusp Y y₀).base} := by
    have : {f : Fin n → (pointedSusp Y y₀).carrier | ∃ i, f i = (pointedSusp Y y₀).base} =
        ⋃ i, {f | f i = (pointedSusp Y y₀).base} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-! ### The smash product is Hausdorff -/

def Gf (n : ℕ) (Y : Type) (x : Fin n → Susp Y) : ℝ := ∏ i, (1 - (levS Y (x i) : ℝ))

lemma continuous_Gf (n : ℕ) (Y : Type) [TopologicalSpace Y] : Continuous (Gf n Y) :=
  continuous_finsetProd _ fun i _ =>
    continuous_const.sub (continuous_subtype_val.comp ((continuous_levS Y).comp (continuous_apply i)))

lemma Gf_fw (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (x : Fin n → (pointedSusp Y y₀).carrier)
    (h : ∃ i, x i = (pointedSusp Y y₀).base) : Gf n Y x = 0 := by
  obtain ⟨i, hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi]
  show (1 : ℝ) - ((1 : I) : ℝ) = 0
  simp

lemma Gf_pos (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (x : Fin n → (pointedSusp Y y₀).carrier)
    (h : ¬ ∃ i, x i = (pointedSusp Y y₀).base) : 0 < Gf n Y x := by
  apply Finset.prod_pos
  intro i _
  have h1 : levS Y (x i) ≠ 1 := fun e => h ⟨i, (susp_eq_base _ y₀).mp e⟩
  have h2 : (levS Y (x i) : ℝ) < 1 :=
    unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr h1)
  linarith

def Hm (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (i : Fin n) (f : Susp Y → ℝ × ℝ) :
    SmashProd n (pointedSusp Y y₀) → ℝ × (ℝ × ℝ) :=
  Quotient.lift (fun x : Fin n → (pointedSusp Y y₀).carrier => (Gf n Y x, Gf n Y x • f (x i)))
    (by
      intro a b h
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · simp [Gf_fw n Y y₀ a ha, Gf_fw n Y y₀ b hb])

lemma continuous_Hm (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (i : Fin n)
    (f : Susp Y → ℝ × ℝ) (hf : Continuous f) : Continuous (Hm n Y y₀ i f) :=
  Continuous.quotient_lift ((continuous_Gf n Y).prodMk
    ((continuous_Gf n Y).smul (hf.comp (continuous_apply i)))) _

lemma t2Smash (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) :
    T2Space (SmashProd n (pointedSusp Y y₀)) := by
  apply t2_of_sep (W := ℝ × (ℝ × ℝ))
  intro a b hab
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨x', rfl⟩ := Quotient.exists_rep b
  have hrel : ¬ (x = x' ∨ ((∃ i, x i = (pointedSusp Y y₀).base) ∧
      ∃ j, x' j = (pointedSusp Y y₀).base)) := fun h => hab (Quotient.sound h)
  by_cases hx : ∃ i, x i = (pointedSusp Y y₀).base
  · have hx' : ¬ ∃ j, x' j = (pointedSusp Y y₀).base := fun h' => hrel (Or.inr ⟨hx, h'⟩)
    obtain ⟨i, _⟩ := hx
    refine ⟨Hm n Y y₀ i (fun _ => 0), continuous_Hm n Y y₀ i _ continuous_const, ?_⟩
    intro h
    have e : Gf n Y x = Gf n Y x' := congrArg Prod.fst h
    rw [Gf_fw n Y y₀ x ⟨i, by assumption⟩] at e
    exact (Gf_pos n Y y₀ x' hx').ne e
  · by_cases hx' : ∃ j, x' j = (pointedSusp Y y₀).base
    · obtain ⟨i, hi⟩ := hx'
      refine ⟨Hm n Y y₀ i (fun _ => 0), continuous_Hm n Y y₀ i _ continuous_const, ?_⟩
      intro h
      have e : Gf n Y x = Gf n Y x' := congrArg Prod.fst h
      rw [Gf_fw n Y y₀ x' ⟨i, hi⟩] at e
      exact (Gf_pos n Y y₀ x hx).ne' e
    · have hne : x ≠ x' := fun h => hrel (Or.inl h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      obtain ⟨f, hf, hfne⟩ := sepS Y (x i) (x' i) hi
      refine ⟨Hm n Y y₀ i f, continuous_Hm n Y y₀ i f hf, ?_⟩
      intro h
      have e : Gf n Y x = Gf n Y x' := congrArg Prod.fst h
      have e2 : Gf n Y x • f (x i) = Gf n Y x' • f (x' i) := congrArg Prod.snd h
      rw [← e] at e2
      exact hfne (smul_right_injective _ (Gf_pos n Y y₀ x hx).ne' e2)

/-! ### The suspension homeomorphism -/

def psi0 (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (p : JoinSpace n Y × I) : SmashProd n (pointedSusp Y y₀) :=
  smashQuot n (pointedSusp Y y₀) (sc n Y p)

lemma psi0_wd (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) (a b : JoinSpace n Y × I)
    (h : (suspSetoid (JoinSpace n Y)).r a b) : psi0 n Y y₀ a = psi0 n Y y₀ b := by
  obtain ⟨z, t⟩ := a
  obtain ⟨z', t'⟩ := b
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · change t = 0 at h1
    change t' = 0 at h2
    subst h1 h2
    exact congrArg (smashQuot n (pointedSusp Y y₀)) (funext fun i => scF_zero Y _ _)
  · change t = 1 at h1
    change t' = 1 at h2
    subst h1 h2
    exact Quotient.sound (Or.inr ⟨sc_one_fw n Y y₀ z, sc_one_fw n Y y₀ z'⟩)

def Psi (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Susp (JoinSpace n Y) → SmashProd n (pointedSusp Y y₀) :=
  Quotient.lift (psi0 n Y y₀) (fun a b h => psi0_wd n Y y₀ a b h)

lemma continuous_Psi (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Continuous (Psi n Y y₀) :=
  have h : Continuous (smashQuot n (pointedSusp Y y₀)) := continuous_quot_mk
  Continuous.quotient_lift (h.comp (continuous_sc n Y)) _

lemma Psi_inj (n : ℕ) (Y : Type) [TopologicalSpace Y] (y₀ : Y) : Function.Injective (Psi n Y y₀) := by
  intro a b hab
  obtain ⟨⟨z, t⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨z', t'⟩, rfl⟩ := Quotient.exists_rep b
  have hab' : smashQuot n (pointedSusp Y y₀) (sc n Y (z, t)) =
      smashQuot n (pointedSusp Y y₀) (sc n Y (z', t')) := hab
  have h := Quotient.exact hab'
  rcases h with h | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rcases sc_eq_cases n Y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rfl
  · have ht : t = 1 := by
      by_contra ht
      exact sc_ne_base n Y y₀ z t (unitInterval.lt_one_iff_ne_one.mpr ht) i hi
    have ht' : t' = 1 := by
      by_contra ht'
      exact sc_ne_base n Y y₀ z' t' (unitInterval.lt_one_iff_ne_one.mpr ht') j hj
    subst ht ht'
    exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem part1 (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ (μ : JoinSpace n Y → FatWedge n (pointedSusp Y y₀)) (c₀ : JoinSpace n Y)
        (Φ : MappingCone μ ≃ₜ (Fin n → (pointedSusp Y y₀).carrier))
        (Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n (pointedSusp Y y₀)),
        Continuous μ ∧
        (∀ w : FatWedge n (pointedSusp Y y₀),
          Φ (mappingConeIncl μ w) = fatWedgeIncl n (pointedSusp Y y₀) w) ∧
        (∀ z : MappingCone μ,
          Ψ (mappingConeCollapse μ c₀ z) = smashQuot n (pointedSusp Y y₀) (Φ z)) := by
  have : T2Space (pointedSusp Y y₀).carrier := t2Susp Y
  have : CompactSpace (pointedSusp Y y₀).carrier := (Quotient.compactSpace : CompactSpace (Susp Y))
  have : CompactSpace (JoinSpace n Y) := compactJ n Y
  have : CompactSpace (FatWedge n (pointedSusp Y y₀)) := compactFW n Y y₀
  have : CompactSpace (MappingCone (mu n Y y₀)) := Quotient.compactSpace
  have : CompactSpace (Susp (JoinSpace n Y)) := Quotient.compactSpace
  have : T2Space (SmashProd n (pointedSusp Y y₀)) := t2Smash n Y y₀
  let c₀ : JoinSpace n Y :=
    Subtype.mk (fun _ => Quotient.mk (coneSetoid Y) (y₀, 1)) ⟨⟨0, hn⟩, y₀, rfl⟩
  have hid : ∀ z, Psi n Y y₀ (mappingConeCollapse (mu n Y y₀) c₀ z) =
      smashQuot n (pointedSusp Y y₀) (Phi n Y y₀ z) := by
    intro z
    obtain ⟨u, rfl⟩ := Quotient.exists_rep z
    rcases u with p | w
    · rfl
    · show smashQuot n (pointedSusp Y y₀) (sc n Y (c₀, 1)) =
        smashQuot n (pointedSusp Y y₀) (Subtype.val w)
      exact Quotient.sound (Or.inr ⟨sc_one_fw n Y y₀ c₀, Subtype.property w⟩)
  have hPsurj := Phi_surj n Y y₀ hn
  have hΨbij : Function.Bijective (Psi n Y y₀) := by
    refine ⟨Psi_inj n Y y₀, fun s => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep s
    obtain ⟨a, ha⟩ := hPsurj x
    exact ⟨_, (hid a).trans (by rw [ha]; rfl)⟩
  refine ⟨mu n Y y₀, c₀,
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (Phi n Y y₀) ⟨Phi_inj n Y y₀, hPsurj⟩) (continuous_Phi n Y y₀),
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (Psi n Y y₀) hΨbij) (continuous_Psi n Y y₀),
    continuous_mu n Y y₀, fun w => rfl, fun z => hid z⟩

/-! ### Part 2: LS category of a suspension -/

def g0 (s t : I) : I := ⟨(s : ℝ) * (1 - (t : ℝ) * min 1 (3 * (1 - (s : ℝ)))), by
  have hs := s.2
  have ht := t.2
  have hm0 : (0 : ℝ) ≤ min 1 (3 * (1 - (s : ℝ))) := le_min zero_le_one (by linarith [hs.2])
  have hm1 : min 1 (3 * (1 - (s : ℝ))) ≤ 1 := min_le_left _ _
  have h1 : 0 ≤ (t : ℝ) * min 1 (3 * (1 - (s : ℝ))) := mul_nonneg ht.1 hm0
  have h2 : (t : ℝ) * min 1 (3 * (1 - (s : ℝ))) ≤ 1 := mul_le_one₀ ht.2 hm0 hm1
  exact ⟨mul_nonneg hs.1 (by linarith), mul_le_one₀ hs.2 (by linarith) (by linarith)⟩⟩

lemma continuous_g0 : Continuous fun p : I × I => g0 p.1 p.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.min (continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))))) _

lemma g0_zero_left (t : I) : g0 0 t = 0 :=
  Subtype.ext (show ((0 : I) : ℝ) * (1 - (t : ℝ) * min 1 (3 * (1 - ((0 : I) : ℝ)))) = ((0 : I) : ℝ) by
    simp)

lemma g0_one_left (t : I) : g0 1 t = 1 := by
  apply Subtype.ext
  show ((1 : I) : ℝ) * (1 - (t : ℝ) * min 1 (3 * (1 - ((1 : I) : ℝ)))) = ((1 : I) : ℝ)
  have : min (1 : ℝ) (3 * (1 - 1)) = 0 := by
    rw [sub_self, mul_zero]
    exact min_eq_right zero_le_one
  simp

lemma g0_zero_right (s : I) : g0 s 0 = s :=
  Subtype.ext (show (s : ℝ) * (1 - ((0 : I) : ℝ) * min 1 (3 * (1 - (s : ℝ)))) = s by simp)

lemma g0_one_right (s : I) (hs : (s : ℝ) < 2 / 3) : g0 s 1 = 0 := by
  apply Subtype.ext
  show (s : ℝ) * (1 - ((1 : I) : ℝ) * min 1 (3 * (1 - (s : ℝ)))) = ((0 : I) : ℝ)
  rw [min_eq_left (by linarith)]
  simp

def g1 (s t : I) : I := σ (g0 (σ s) t)

lemma continuous_g1 : Continuous fun p : I × I => g1 p.1 p.2 :=
  continuous_symm.comp (continuous_g0.comp
    ((continuous_symm.comp continuous_fst).prodMk continuous_snd))

lemma g1_zero_left (t : I) : g1 0 t = 0 := by
  simp only [g1, symm_zero, g0_one_left, symm_one]

lemma g1_one_left (t : I) : g1 1 t = 1 := by
  simp only [g1, symm_one, g0_zero_left, symm_zero]

lemma g1_zero_right (s : I) : g1 s 0 = s := by
  simp only [g1, g0_zero_right, symm_symm]

lemma g1_one_right (s : I) (hs : (1 : ℝ) / 3 < s) : g1 s 1 = 1 := by
  have : (σ s : ℝ) < 2 / 3 := by
    rw [coe_symm_eq]
    linarith
  simp only [g1, g0_one_right _ this, symm_zero]

def Kh (C : Type) (g : I → I → I) (hg0 : ∀ t, g 0 t = 0) (hg1 : ∀ t, g 1 t = 1)
    (c : Susp C) (t : I) : Susp C :=
  Quotient.lift (fun a : C × I => (Quotient.mk (suspSetoid C) (a.1, g a.2 t) : Susp C))
    (fun a b h => by
      rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rfl
      · apply Quotient.sound
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · show g a.2 t = 0
          rw [h1, hg0]
        · show g b.2 t = 0
          rw [h2, hg0]
      · apply Quotient.sound
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · show g a.2 t = 1
          rw [h1, hg1]
        · show g b.2 t = 1
          rw [h2, hg1]) c

lemma continuous_Kh (C : Type) [TopologicalSpace C] (g : I → I → I) (hg0 : ∀ t, g 0 t = 0)
    (hg1 : ∀ t, g 1 t = 1) (hgc : Continuous fun p : I × I => g p.1 p.2) :
    Continuous fun p : Susp C × I => Kh C g hg0 hg1 p.1 p.2 := by
  apply contQ (suspSetoid C) (fun p : Susp C × I => Kh C g hg0 hg1 p.1 p.2)
  exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_fst).prodMk
    (hgc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

theorem part2 (C : Type) [TopologicalSpace C] (hC : Nonempty C) : HasLSCatLeOne (Susp C) := by
  obtain ⟨c₀⟩ := hC
  refine ⟨{c | (levS C c : ℝ) < 2 / 3}, {c | (1 : ℝ) / 3 < levS C c},
    isOpen_lt (continuous_subtype_val.comp (continuous_levS C)) continuous_const,
    isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_levS C)), ?_, ?_, ?_⟩
  · intro z
    by_cases h : (levS C z : ℝ) < 2 / 3
    · exact Or.inl h
    · right
      show (1 : ℝ) / 3 < levS C z
      linarith [not_lt.mp h]
  · refine ⟨Quotient.mk (suspSetoid C) (c₀, 0),
      fun p => Kh C g0 g0_zero_left g0_one_left (Subtype.val p.1) p.2,
      (continuous_Kh C g0 g0_zero_left g0_one_left continuous_g0).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · rintro ⟨c, hc⟩
      obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep c
      show Quotient.mk (suspSetoid C) (y, g0 s 0) = Quotient.mk (suspSetoid C) (y, s)
      rw [g0_zero_right]
    · rintro ⟨c, hc⟩
      obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep c
      change (s : ℝ) < 2 / 3 at hc
      show Quotient.mk (suspSetoid C) (y, g0 s 1) = Quotient.mk (suspSetoid C) (c₀, 0)
      exact Quotient.sound (Or.inr (Or.inl ⟨g0_one_right s hc, rfl⟩))
  · refine ⟨Quotient.mk (suspSetoid C) (c₀, 1),
      fun p => Kh C g1 g1_zero_left g1_one_left (Subtype.val p.1) p.2,
      (continuous_Kh C g1 g1_zero_left g1_one_left continuous_g1).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · rintro ⟨c, hc⟩
      obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep c
      show Quotient.mk (suspSetoid C) (y, g1 s 0) = Quotient.mk (suspSetoid C) (y, s)
      rw [g1_zero_right]
    · rintro ⟨c, hc⟩
      obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep c
      change (1 : ℝ) / 3 < s at hc
      show Quotient.mk (suspSetoid C) (y, g1 s 1) = Quotient.mk (suspSetoid C) (c₀, 1)
      exact Quotient.sound (Or.inr (Or.inr ⟨g1_one_right s hc, rfl⟩))

/-! ### Part 3 and 4 -/

theorem part3 (n : ℕ) (hn : 1 ≤ n) :
    (∀ f g h : (Fin n → Fin 2) → ℤ,
        cp2SmashCup (cp2SmashCup f g) h = cp2SmashCup f (cp2SmashCup g h)) ∧
      (∀ f g : (Fin n → Fin 2) → ℤ, cp2SmashCup f g = cp2SmashCup g f) ∧
      (∃ u : (Fin n → Fin 2) → ℤ, cp2SmashCup u u ≠ 0) := by
  have hF : ¬ (∀ i : Fin n, (fun _ => (0 : Fin 2)) i = 1) := fun h =>
    absurd (h ⟨0, hn⟩) (show ¬ ((0 : Fin 2) = 1) by decide)
  have h0 : ∀ f g : (Fin n → Fin 2) → ℤ, cp2SmashCup f g (fun _ => 0) = 0 :=
    fun f g => if_neg hF
  refine ⟨fun f g h => ?_, fun f g => ?_, ⟨fun _ => 1, ?_⟩⟩
  · funext k
    show (if ∀ i : Fin n, k i = 1 then cp2SmashCup f g (fun _ => 0) * h (fun _ => 0) else 0) =
      (if ∀ i : Fin n, k i = 1 then f (fun _ => 0) * cp2SmashCup g h (fun _ => 0) else 0)
    rw [h0, h0, zero_mul, mul_zero]
  · funext k
    show (if ∀ i : Fin n, k i = 1 then f (fun _ => 0) * g (fun _ => 0) else 0) =
      (if ∀ i : Fin n, k i = 1 then g (fun _ => 0) * f (fun _ => 0) else 0)
    rw [mul_comm]
  · intro h
    have := congrFun h (fun _ => (1 : Fin 2))
    have e : cp2SmashCup (n := n) (fun _ => (1 : ℤ)) (fun _ => 1) (fun _ => (1 : Fin 2)) = 1 * 1 :=
      if_pos (fun _ => rfl)
    rw [e] at this
    exact absurd this (by simp)

theorem part4 (n : ℕ) (_hn : 1 ≤ n) :
    ∃ x : Fin n → (pointedSusp Bool false).carrier,
      ¬ (∃ i : Fin n, x i = (pointedSusp Bool false).base) := by
  refine ⟨fun _ => Quotient.mk (suspSetoid Bool) (false, 0), ?_⟩
  rintro ⟨i, h⟩
  have h' : (suspSetoid Bool).r (false, 0) (false, 1) := Quotient.exact h
  rcases h' with h' | ⟨_, h'⟩ | ⟨h', _⟩
  · exact zero_ne_one (congrArg Prod.snd h')
  · exact one_ne_zero h'
  · exact zero_ne_one h'

end OMA.P_mo_345233

theorem OMA.solution : type_of% @OMA.S_mo_345233.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y _ _ _ y₀ n hn
    exact OMA.P_mo_345233.part1 Y y₀ n hn
  · intro C _ hC
    exact OMA.P_mo_345233.part2 C hC
  · intro n hn
    exact OMA.P_mo_345233.part3 n hn
  · intro n hn
    exact OMA.P_mo_345233.part4 n hn
