import OMAStatements.S_mo_83329
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.Tactic

open OMA.S_mo_83329

namespace OMA.P_mo_83329

theorem bij_det {R : Type*} [CommRing R] {g : ℕ} (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔ IsUnit A.det := by
  change Function.Bijective A.mulVec ↔ _
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h => Matrix.mulVec_surjective_iff_isUnit.mp h.2,
    fun h => ⟨Matrix.mulVec_injective_of_isUnit h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩⟩

theorem spec_det {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}
    (s : R →+* S) (A : Matrix (Fin g) (Fin g) R) :
    (hwSpec s A).det = s A.det :=
  (s.map_det A).symm

theorem det_one_entry {R : Type*} [CommRing R] (a : R) : (hwMat1 a).det = a := by
  rw [Matrix.det_fin_one]
  rfl

theorem ordinary_one_entry {R K : Type*} [CommRing R] [Field K]
    (a : R) (s : R →+* K) : IsFiberOrdinary (hwMat1 a) s ↔ s a ≠ 0 := by
  rw [IsFiberOrdinary, bij_det, spec_det, det_one_entry, isUnit_iff_ne_zero]

theorem smooth_eval (a : ZMod 3) (h : a ^ 2 + 1 ≠ 0) :
    ∃ s : SmoothBaseF3 →+* ZMod 3, s paramSmooth = a := by
  have hu : IsUnit (Polynomial.evalRingHom a (Polynomial.X ^ 2 + 1)) := by
    simpa [isUnit_iff_ne_zero] using h
  exact ⟨IsLocalization.Away.lift _ hu, by simp [paramSmooth]⟩

end OMA.P_mo_83329

open OMA.P_mo_83329

theorem OMA.solution : type_of% @OMA.S_mo_83329.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R hR hchar g A
    refine ⟨?_, ?_, bij_det A, ?_, ?_⟩
    · intro v w
      have h : (fun j => ((v + w) j) ^ p) = (fun j => v j ^ p) + (fun j => w j ^ p) := by
        funext j
        exact add_pow_char (v j) (w j) p
      rw [hwFrobOp, h, Matrix.mulVec_add]
      rfl
    · intro r v
      have h : (fun j => ((r • v) j) ^ p) = r ^ p • (fun j => v j ^ p) := by
        funext j
        exact mul_pow r (v j) p
      rw [hwFrobOp, h, Matrix.mulVec_smul]
      rfl
    · constructor
      · intro h m hm
        rw [bij_det, spec_det]
        exact ((bij_det A).mp h).map (Ideal.Quotient.mk m)
      · intro h
        apply (bij_det A).mpr
        by_contra hu
        obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits hu
        have hf := (bij_det _).mp (@h m hm)
        letI : Field (R ⧸ m) := @Ideal.Quotient.field R _ m hm
        exact hf.ne_zero ((spec_det _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
    · constructor
      · intro h K hK s
        exact (bij_det _).mpr ((spec_det s A).symm ▸ (((bij_det A).mp h).map s))
      · intro h
        apply (bij_det A).mpr
        by_contra hu
        obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits hu
        letI : Field (R ⧸ m) := @Ideal.Quotient.field R _ m hm
        have hf := (bij_det _).mp (@h (R ⧸ m) _ (Ideal.Quotient.mk m))
        exact hf.ne_zero ((spec_det _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  · intro p hp K hK hchar g A
    let F : (Fin g → K) → (Fin g → K) := fun v j => v j ^ p
    have hi : Function.Injective F := by
      intro v w h
      exact funext fun j => frobenius_inj K p (congrFun h j)
    have hinj : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A) := by
      change Function.Bijective (hwLinearMap A) ↔ Function.Injective A.mulVec
      rw [Matrix.mulVec_injective_iff_isUnit, bij_det, Matrix.isUnit_iff_isUnit_det]
    refine ⟨(bij_det A).trans isUnit_iff_ne_zero, hinj, fun h => h.1.comp hi, ?_⟩
    intro hroot
    have hs : Function.Surjective F := by
      intro v
      choose w hw using fun j => hroot (v j)
      exact ⟨w, funext hw⟩
    change (_ ↔ Function.Injective (hwLinearMap A ∘ F)) ∧
      (_ ↔ Function.Bijective (hwLinearMap A ∘ F)) ∧
      (_ ↔ ∀ m : ℕ, Function.Bijective ((hwLinearMap A ∘ F)^[m]))
    have hb := (Function.Bijective.of_comp_iff (hwLinearMap A) ⟨hi, hs⟩).symm
    exact ⟨⟨fun h => h.1.comp hi, fun h => hinj.mpr (h.of_comp_right hs)⟩,
      hb, ⟨fun h m => (hb.mp h).iterate m, fun h => hb.mpr (by simpa using h 1)⟩⟩
  · intro p hp R hR hchar
    refine ⟨(bij_det _).mpr (by rw [det_one_entry]; exact isUnit_one), ?_⟩
    intro v
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [hwFrobOp, hwMat1, Matrix.mulVec, dotProduct]
  · intro R hR hchar a b c x y z hy hz
    have hz2 : x ^ 2 * z ^ 2 = 1 := by rw [← mul_pow, hz, one_pow]
    have hz3 : x ^ 3 * z ^ 3 = 1 := by rw [← mul_pow, hz, one_pow]
    calc
      (y * z) ^ 3 = y ^ 2 * (y * z ^ 3) := by ring
      _ = y * (x ^ 3 * z ^ 3) + a * (y * (x ^ 2 * z ^ 2) * z) +
          b * (y * (x * z) * z ^ 2) + c * (y * z ^ 3) := by rw [hy]; ring
      _ = _ := by rw [hz, hz2, hz3]; ring
  · obtain ⟨s₀, h₀⟩ := smooth_eval 0 (by decide +kernel)
    obtain ⟨s₁, h₁⟩ := smooth_eval 1 (by decide +kernel)
    have hsmooth : IsUnit (paramSmooth ^ 2 + 1) := by
      let f := algebraMap (Polynomial (ZMod 3)) SmoothBaseF3
      change IsUnit (f Polynomial.X ^ 2 + 1)
      have he : f (Polynomial.X ^ 2 + 1) = f Polynomial.X ^ 2 + 1 := by
        rw [map_add f, map_pow f, map_one f]
      rw [← he]
      exact IsLocalization.Away.algebraMap_isUnit (S := SmoothBaseF3) _
    have hprod : IsUnit (paramOrdinary * (paramOrdinary ^ 2 + 1)) := by
      let f := algebraMap (Polynomial (ZMod 3)) OrdinaryBaseF3
      change IsUnit (f Polynomial.X * (f Polynomial.X ^ 2 + 1))
      have he : f (Polynomial.X * (Polynomial.X ^ 2 + 1)) =
          f Polynomial.X * (f Polynomial.X ^ 2 + 1) := by
        rw [map_mul f, map_add f, map_pow f, map_one f]
      rw [← he]
      exact IsLocalization.Away.algebraMap_isUnit (S := OrdinaryBaseF3) _
    obtain ⟨ht, ht₂⟩ := (Commute.all _ _).isUnit_mul_iff.mp hprod
    refine ⟨hsmooth, ⟨s₀, h₀, by simp [ordinary_one_entry, h₀]⟩,
      ⟨s₁, h₁, by simp [ordinary_one_entry, h₁]⟩, ?_, ht₂, ?_⟩
    · intro h
      have hu : IsUnit paramSmooth := by simpa only [det_one_entry] using (bij_det _).mp h
      exact (hu.map s₀).ne_zero h₀
    · exact (bij_det _).mpr (by simpa only [det_one_entry] using ht)
