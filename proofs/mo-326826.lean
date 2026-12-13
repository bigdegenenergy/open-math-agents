import OMAStatements.S_mo_326826
import Mathlib.Tactic

open OMA.S_mo_326826

namespace OMA.P_mo_326826

lemma twist_involutive (b : Bool) (i : ℕ) {n : ℕ} (x : Fin n → ℚ) :
    signTwist b i (signTwist b i x) = x := by
  cases b <;> by_cases h : i % 2 = 1 <;> simp [signTwist, h]

lemma twist_even (b : Bool) (k : ℕ) {n : ℕ} (x : Fin n → ℚ) :
    signTwist b (2 * k) x = x := by
  have h : (2 * k) % 2 = 0 := by omega
  simp [signTwist, h]

lemma twist_cup (b : Bool) (p q : ℕ)
    (x : Fin (torusDim p) → ℚ) (y : Fin (torusDim q) → ℚ) :
    signTwist b (p + q) (torusCup p q x y) =
      torusCup p q (signTwist b p x) (signTwist b q y) := by
  by_cases h : p + q < 3
  · have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    cases b <;> interval_cases p <;> interval_cases q <;>
      funext j <;> simp [torusCup, signTwist] <;> ring
  · have hd : torusDim (p + q) = 0 := by
      have hk : p + q = (p + q - 3) + 3 := by omega
      rw [hk]
      rfl
    funext j
    exact Fin.elim0 (Fin.cast hd j)

end OMA.P_mo_326826

open OMA.P_mo_326826

theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro Obj Hom idM prodObj prodHom dim H G kunneth hId gId hinj hNat gNat hEven hOdd
    have agreeEven : ∀ {M N : Obj} (f : Hom M N) (d : ℕ), d % 2 = 0 →
        ∀ x : Fin (dim N d) → ℚ, G f d x = H f d x := by
      intro M N f d hd
      obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      exact hEven f k
    intro M N f i x
    by_cases hi : i % 2 = 0
    · exact agreeEven f i hi x
    · obtain ⟨T, m, hm⟩ := hOdd
      let y : Fin (dim T (2 * m + 1)) → ℚ := fun _ => 1
      have he := agreeEven (prodHom f (idM T)) (i + (2 * m + 1)) (by omega)
        (kunneth N T i (2 * m + 1) (pureTensor x y))
      rw [gNat f (idM T) i (2 * m + 1) x y,
        hNat f (idM T) i (2 * m + 1) x y, gId T, hId T] at he
      have ht := hinj M T i (2 * m + 1) _ _ he
      funext a
      simpa [pureTensor, y] using congrFun (congrFun ht a) ⟨0, hm⟩
  · intro b
    exact ⟨by simp [signTwist], twist_cup b⟩
  · intro Obj Hom idM comp dim H ε hId hComp
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro M i x
      rw [hId, twist_involutive]
    · intro M N P g f i x
      rw [twist_involutive, hComp]
    · intro M N f k x
      rw [twist_even, twist_even]
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    change (-1 : ℚ) = 1 at h0
    norm_num at h0
