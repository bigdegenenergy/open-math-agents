import OMAStatements.S_mo_270151
import Mathlib

open OMA.S_mo_270151

namespace OMA.P_mo_270151

lemma evpush {X Y : Type*} (T : X → Y) (f : Y → ℝ) (m : Molecule X) :
    evalMol f (pushMol T m) = evalMol (fun x => f (T x)) m := by
  induction m with
  | nil => rfl
  | cons p m ih => rcases p with ⟨c, x⟩; simp [pushMol, evalMol] at ih ⊢; rw [ih]

lemma evadd {X : Type*} (f : X → ℝ) (m n : Molecule X) :
    evalMol f (addMol m n) = evalMol f m + evalMol f n := by
  induction m with
  | nil => simp [addMol, evalMol]
  | cons p m ih => rcases p with ⟨c, x⟩; simp [addMol, evalMol, ← ih, add_assoc]

lemma evneg {X : Type*} (f : X → ℝ) (m : Molecule X) :
    evalMol f (negMol m) = -evalMol f m := by
  induction m with
  | nil => simp [negMol, evalMol]
  | cons p m ih => rcases p with ⟨c, x⟩; simp [negMol, evalMol] at ih ⊢; rw [ih]; ring

lemma evlin {X : Type*} (a b : ℝ) (f g : X → ℝ) (m : Molecule X) :
    evalMol (fun x => a * f x + b * g x) m = a * evalMol f m + b * evalMol g m := by
  induction m with
  | nil => simp [evalMol]
  | cons p m ih => rcases p with ⟨c, x⟩; simp only [evalMol, ih]; ring

lemma evmul {X : Type*} (a : ℝ) (f : X → ℝ) (m : Molecule X) :
    evalMol (fun x => a * f x) m = a * evalMol f m := by
  simpa using evlin a 0 f f m

lemma evzero {X : Type*} (m : Molecule X) : evalMol (fun _ => 0) m = 0 := by
  simpa using evmul 0 (fun _ : X => 0) m

lemma lipdist {X : Type*} (M : PointedMetric X) (z : X) :
    IsLip0Unit M (fun x => M.dist x z - M.dist M.base z) := by
  refine ⟨sub_self _, fun x y => ?_⟩
  rw [sub_sub_sub_cancel_right, abs_sub_le_iff]
  have h := M.dist_triangle x y z
  have h' := M.dist_triangle y x z
  rw [M.dist_symm y x] at h'
  constructor <;> linarith

lemma pairNorm {X : Type*} (M : PointedMetric X) (x y : X) :
    IsExactKRNorm M [(1, x), (-1, y)] (M.dist x y) := by
  refine ⟨fun f hf => ?_, fun K h => ?_⟩
  · simpa [evalMol, sub_eq_add_neg] using hf.2 x y
  · simpa [evalMol, M.dist_self, abs_of_nonneg (M.dist_nonneg x y), sub_eq_add_neg,
      add_assoc] using h _ (lipdist M y)

lemma pushBound {X Y : Type*} (MX : PointedMetric X) (MY : PointedMetric Y)
    (T : X → Y) (C : ℝ) (hc : 0 ≤ C) (hb : T MX.base = MY.base)
    (hd : ∀ x y, MY.dist (T x) (T y) ≤ C * MX.dist x y)
    (m : Molecule X) (K : ℝ) (h : KRBound MX m K) : KRBound MY (pushMol T m) (C * K) := by
  intro f hf
  rw [evpush]
  rcases hc.eq_or_lt with rfl | hc
  · have hz : (fun x => f (T x)) = fun _ => 0 := by
      funext x
      have hh := (hf.2 (T x) (T MX.base)).trans (hd x MX.base)
      simpa [hb, hf.1] using hh
    simp [hz, evzero]
  · let g := fun x => C⁻¹ * f (T x)
    have hg : IsLip0Unit MX g := by
      refine ⟨by simp [g, hb, hf.1], fun x y => ?_⟩
      dsimp [g]
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hc.le)]
      exact (mul_le_mul_of_nonneg_left ((hf.2 _ _).trans (hd x y)) (inv_nonneg.mpr hc.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
    have he : (fun x => f (T x)) = fun x => C * g x := by
      funext x
      simp [g, ← mul_assoc, hc.ne']
    rw [he, evmul, abs_mul, abs_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (h g hg) hc.le

lemma pushOne {X Y : Type*} {MX : PointedMetric X} {MY : PointedMetric Y}
    (T : X → Y) (hb : T MX.base = MY.base) (hd : ∀ x y, MY.dist (T x) (T y) ≤ MX.dist x y)
    {m K} (h : KRBound MX m K) : KRBound MY (pushMol T m) K := by
  intro f hf
  rw [evpush]
  exact h _ ⟨by simpa only [hb] using hf.1, fun x y => (hf.2 _ _).trans (hd x y)⟩

variable {X Y : Type*} (A : PointedMetric X) (B : PointedMetric Y)

lemma i₁ {m K} (h : KRBound A m K) : KRBound (prodMaxMetric A B) (pushMol (incl₁ B) m) K :=
  pushOne (incl₁ B) rfl (fun x y => by simp [prodMaxMetric, incl₁, B.dist_self, A.dist_nonneg]) h
lemma i₂ {m K} (h : KRBound B m K) : KRBound (prodMaxMetric A B) (pushMol (incl₂ A) m) K :=
  pushOne (incl₂ A) rfl (fun x y => by simp [prodMaxMetric, incl₂, A.dist_self, B.dist_nonneg]) h
lemma p₁ {m K} (h : KRBound (prodMaxMetric A B) m K) : KRBound A (pushMol Prod.fst m) K :=
  pushOne Prod.fst rfl (fun _ _ => le_max_left _ _) h
lemma p₂ {m K} (h : KRBound (prodMaxMetric A B) m K) : KRBound B (pushMol Prod.snd m) K :=
  pushOne Prod.snd rfl (fun _ _ => le_max_right _ _) h

lemma pushcomp {X Y Z : Type*} (f : X → Y) (g : Y → Z) (m : Molecule X) :
    pushMol g (pushMol f m) = pushMol (fun x => g (f x)) m := by
  simp [pushMol, List.map_map, Function.comp_def]

lemma lipSign {X : Type*} {M : PointedMetric X} {f : X → ℝ}
    (hf : IsLip0Unit M f) (m : Molecule X) :
    ∃ g, IsLip0Unit M g ∧ evalMol g m = |evalMol f m| := by
  by_cases h : 0 ≤ evalMol f m
  · exact ⟨f, hf, (abs_of_nonneg h).symm⟩
  · refine ⟨fun x => (-1) * f x, ⟨by simp [hf.1], fun x y => ?_⟩, ?_⟩
    · simpa only [neg_one_mul, neg_sub_neg, abs_sub_comm] using hf.2 x y
    · rw [evmul, abs_of_neg (lt_of_not_ge h), neg_one_mul]

end OMA.P_mo_270151

open OMA.P_mo_270151

theorem OMA.solution : type_of% @OMA.S_mo_270151.main := by
  refine ⟨fun _ => pairNorm, fun _ _ => pushBound, ?_, ?_, ?_, ?_⟩
  · intro X Y A B
    refine ⟨fun m K => ⟨i₁ A B, fun h => ?_⟩, fun m K => ⟨i₂ A B, fun h => ?_⟩,
      fun m => ?_, fun m K h => i₁ A B (p₁ A B h), fun m K h => i₂ A B (p₂ A B h)⟩
    · simpa [pushMol, incl₁, List.map_map, Function.comp_def] using p₁ A B h
    · simpa [pushMol, incl₂, List.map_map, Function.comp_def] using p₂ A B h
    · simp only [pushcomp, incl₁]
  · intro X Y A B m n K L
    constructor
    · intro h j f hf
      rw [evadd]
      exact (abs_add_le ..).trans (add_le_add (i₁ A B h f hf) (i₂ A B j f hf))
    · intro D h f g hf hg
      obtain ⟨F, hF, eF⟩ := lipSign hf m
      obtain ⟨G, hG, eG⟩ := lipSign hg n
      let H := fun p : X × Y => (2 : ℝ)⁻¹ * F p.1 + (2 : ℝ)⁻¹ * G p.2
      have hH : IsLip0Unit (prodMaxMetric A B) H := by
        refine ⟨by simp [H, prodMaxMetric, hF.1, hG.1], fun x y => ?_⟩
        dsimp [H, prodMaxMetric]
        rw [show (2 : ℝ)⁻¹ * F x.1 + 2⁻¹ * G x.2 - (2⁻¹ * F y.1 + 2⁻¹ * G y.2) =
          ((F x.1 - F y.1) + (G x.2 - G y.2)) / 2 by ring, abs_div, abs_two]
        have h₁ := (hF.2 x.1 y.1).trans (le_max_left (A.dist x.1 y.1) (B.dist x.2 y.2))
        have h₂ := (hG.2 x.2 y.2).trans (le_max_right (A.dist x.1 y.1) (B.dist x.2 y.2))
        linarith [abs_add_le (F x.1 - F y.1) (G x.2 - G y.2)]
      have hh := le_trans (le_abs_self _) (h H hH)
      change evalMol H (addMol (pushMol (incl₁ B) m) (pushMol (incl₂ A) n)) ≤ D at hh
      simp [evadd, evpush, H, incl₁, incl₂, hF.1, hG.1, evmul, eF, eG] at hh
      linarith
  · let M := prodMaxMetric twoPointMetric twoPointMetric
    have h := pairNorm M (true, false) (false, true)
    refine ⟨?_, ?_⟩
    · simpa [M, prodMaxMetric, twoPointMetric, addMol, pushMol, incl₁, incl₂] using h
    · constructor
      · intro f hf
        change |evalMol f [(1, (true, false)), (1, (false, true))]| ≤ 2
        have h₁ := hf.2 (true, false) (false, false)
        have h₂ := hf.2 (false, true) (false, false)
        have hf0 := hf.1
        change f (false, false) = 0 at hf0
        norm_num [prodMaxMetric, twoPointMetric, hf0] at h₁ h₂
        simp only [evalMol, one_mul, add_zero]
        exact (abs_add_le ..).trans (by linarith)
      · intro K hK
        have hh := hK _ (lipdist M (false, false))
        norm_num [M, prodMaxMetric, twoPointMetric, evalMol, addMol, pushMol, incl₁, incl₂] at hh
        exact hh
  · intro X Y A B x y m n K M J h
    let F := fun p : X × Y => min (A.dist p.1 A.base) (B.dist p.2 B.base)
    have hF : IsLip0Unit (prodMaxMetric A B) F := by
      refine ⟨by simp [F, prodMaxMetric, A.dist_self, B.dist_self], fun p q => ?_⟩
      have h₁ := (lipdist A A.base).2 p.1 q.1
      have h₂ := (lipdist B B.base).2 p.2 q.2
      simp only [A.dist_self, B.dist_self, sub_zero] at h₁ h₂
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max h₁ h₂)
    have hh := le_trans (le_abs_self _) (h F hF)
    dsimp only [J] at hh
    simpa [evadd, evneg, evalMol, evpush, F, incl₁, incl₂, A.dist_self, B.dist_self,
      min_eq_left, min_eq_right, A.dist_nonneg, B.dist_nonneg, evzero] using hh
