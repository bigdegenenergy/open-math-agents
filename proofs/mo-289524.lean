import OMAStatements.S_mo_289524
import Mathlib.Tactic.Ring

open OMA.S_mo_289524

namespace OMA.P_mo_289524

variable {R : Type} [CommRing R]

lemma cancelFactor {a b x y : R} (hab : a * b = 1) (h : a * x = a * y) : x = y := by
  have heq := congrArg (fun z => z * b) h
  change (a * x) * b = (a * y) * b at heq
  calc
    x = (a * x) * b := by calc
      x = (a * b) * x := by rw [hab, one_mul]
      _ = _ := by ring
    _ = (a * y) * b := heq
    _ = (a * b) * y := by ring
    _ = y := by rw [hab, one_mul]

lemma inversePow {a b : R} (h : a * b = 1) (n : Nat) : a ^ n * b ^ n = 1 := by
  rw [← mul_pow, h, one_pow]

lemma transform
    (cancelTwo : ∀ a b : R, 2 * a = 2 * b → a = b)
    (cancelThree : ∀ a b : R, 3 * a = 3 * b → a = b)
    {l li r s t g2 g3 g2' g3' : R} (hl : l * li = 1)
    (h : IsWeierstrassTransform l r s t g2 g3 g2' g3') :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ g2' = l ^ 4 * g2 ∧ g3' = l ^ 6 * g3 := by
  obtain ⟨hs, ht, hr, h2, h3⟩ := h
  have hs0 : s = 0 := cancelFactor (inversePow hl 3) (cancelTwo _ _ (by simpa [mul_assoc] using hs))
  have ht0 : t = 0 := cancelFactor (inversePow hl 3) (cancelTwo _ _ (by simpa [mul_assoc] using ht))
  have hr0 : r = 0 := cancelFactor (inversePow hl 4) (cancelThree _ _ (by simpa [hs0, mul_assoc] using hr))
  subst r
  subst s
  subst t
  refine ⟨rfl, rfl, rfl, cancelFactor (inversePow hl 2) ?_, ?_⟩
  · calc
      l ^ 2 * g2' = l ^ 6 * g2 := by simpa using h2
      _ = l ^ 2 * (l ^ 4 * g2) := by ring
  · simpa using h3

lemma discScaling (l g2 g3 : R) :
    weierstrassDisc (l ^ 4 * g2) (l ^ 6 * g3) = l ^ 12 * weierstrassDisc g2 g3 := by
  unfold weierstrassDisc
  ring

lemma weightScaling {k : Nat} {c : R} (M : Fin 2 → Fin 2 → R) (tau q : R) (f : R → R)
    (hc : ∀ a b : R, c * a = c * b → a = b) :
    IsWeightSection k (fun z => c * f z) M tau q ↔ IsWeightSection k f M tau q := by
  unfold IsWeightSection
  rw [mul_left_comm (autFactor M tau ^ k) c]
  exact ⟨hc _ _, congrArg (fun z => c * z)⟩

end OMA.P_mo_289524

open OMA.P_mo_289524

theorem OMA.solution : type_of% @OMA.S_mo_289524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ hTwo hThree l li r s t g2 g3 g2' g3' hl h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := transform hTwo hThree hl h
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, discScaling l g2 g3, ?_, ?_⟩
    · intro x y
      unfold weierstrassPoly
      ring
    · calc
        l ^ 2 * li ^ 3 = (l * li) ^ 2 * li := by ring
        _ = li := by rw [hl, one_pow, one_mul]
    · intro f f'
      constructor
      · intro heq
        calc
          f' = (l * li) * f' := by rw [hl, one_mul]
          _ = l * (f' * li) := by ring
          _ = l * f := by rw [heq]
      · intro heq
        calc
          f' * li = (l * f) * li := by rw [heq]
          _ = (l * li) * f := by ring
          _ = f := by rw [hl, one_mul]
  · intro R _ I u ui h
    obtain ⟨hinv, hdiag, hcomp⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨fun i j => inversePow (hinv i j) k, ?_, ?_⟩
      · intro i
        simp [cocyclePow, hdiag]
      · intro i j m
        simp only [cocyclePow, ← mul_pow, hcomp]
    · refine ⟨fun i j => (mul_comm _ _).trans (hinv i j), ?_, ?_⟩
      · intro i
        simpa [hdiag] using hinv i i
      · intro i j k
        apply cancelFactor (hinv i k)
        calc
          u i k * (ui i j * ui j k) = (u i j * ui i j) * (u j k * ui j k) := by
            rw [← hcomp i j k]
            ring
          _ = u i k * ui i k := by rw [hinv i j, hinv j k, hinv i k, mul_one]
    · intro s
      simp [IsSection, cocyclePow]
    · intro s t hs ht i j
      calc
        s i * t i = (u i j * s j) * (ui i j * t j) := congrArg₂ (· * ·) (hs i j) (ht i j)
        _ = (u i j * ui i j) * (s j * t j) := by ring
        _ = cocyclePow u 0 i j * (s j * t j) := by simp [hinv, cocyclePow]
    · intro a b s t hs ht i j
      calc
        s i * t i = (u i j ^ a * s j) * (u i j ^ b * t j) :=
          congrArg₂ (· * ·) (hs i j) (ht i j)
        _ = cocyclePow u (a + b) i j * (s j * t j) := by
          rw [cocyclePow, pow_add]
          ring
    · intro k c s t hs ht i j
      calc
        c * s i + t i = c * (cocyclePow u k i j * s j) + cocyclePow u k i j * t j := by
          rw [hs i j, ht i j]
        _ = cocyclePow u k i j * (c * s j + t j) := by ring
    · intro hTwo hThree r s t g2 g3 hg
      have weights i j := transform hTwo hThree (hinv i j) (hg i j)
      refine ⟨fun i j => (weights i j).2.2.2.1, fun i j => (weights i j).2.2.2.2, ?_⟩
      intro i j
      change weierstrassDisc (g2 i) (g3 i) = u i j ^ 12 * weierstrassDisc (g2 j) (g3 j)
      rw [(weights i j).2.2.2.1, (weights i j).2.2.2.2]
      exact discScaling _ _ _
  · intro R _
    refine ⟨?_, ?_, ?_⟩
    · intro M N tau q hq
      unfold autFactor mobiusAct mat2Mul at *
      calc
        _ = M 1 0 * (N 0 0 * tau + N 0 1) * ((N 1 0 * tau + N 1 1) * q) +
            M 1 1 * (N 1 0 * tau + N 1 1) := by rw [hq, mul_one]; ring
        _ = _ := by ring
    · intro k l li w v hl
      rw [mul_pow]
      calc
        _ = (l ^ (2 * k) * li ^ (2 * k)) * (w ^ (2 * k) * v) := by ring
        _ = _ := by rw [inversePow hl, one_mul]
    · intro M tau q G4 G6
      exact ⟨weightScaling M tau q G4, weightScaling M tau q G6⟩
