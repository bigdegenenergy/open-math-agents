import OMAStatements.S_mo_282082

namespace OMA.P_mo_282082

open OMA.S_mo_282082

def signMatrix : Mat := !![1, 0; 0, -1]

def swapMatrix : Mat := !![0, 1; 1, 0]

def repOnBits (p : Bool × Bool) : Mat :=
  match p with
  | (false, false) => 1
  | (true, false) => signMatrix
  | (false, true) => swapMatrix
  | (true, true) => !![0, 1; -1, 0]

def rep (g : LorentzPlane) : Mat := repOnBits g.2

lemma rep_det (g : LorentzPlane) : (rep g).det ≠ 0 := by
  rcases g with ⟨t, s, r⟩
  cases s <;> cases r <;>
    norm_num [rep, repOnBits, signMatrix, swapMatrix, Matrix.det_fin_two, Matrix.one_apply]

lemma rep_mul (g h : LorentzPlane) :
    ∃ c : ℂˣ, rep g * rep h = (c : ℂ) • rep (lorentzMul g h) := by
  refine ⟨if g.2.2 && h.2.1 then -1 else 1, ?_⟩
  rcases g with ⟨t, s, r⟩
  rcases h with ⟨u, a, b⟩
  cases s <;> cases r <;> cases a <;> cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rep, repOnBits, lorentzMul, signMatrix, swapMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

def firstVector : Vec := ![1, 0]

def secondVector : Vec := ![0, 1]

lemma sum_sign (v : Vec) :
    v + signMatrix.mulVec v = (2 * v 0) • firstVector := by
  funext i
  fin_cases i <;>
    simp [signMatrix, firstVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma sub_sign (v : Vec) :
    v - signMatrix.mulVec v = (2 * v 1) • secondVector := by
  funext i
  fin_cases i <;>
    simp [signMatrix, secondVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma swap_first : swapMatrix.mulVec firstVector = secondVector := by
  funext i
  fin_cases i <;>
    simp [swapMatrix, firstVector, secondVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma swap_second : swapMatrix.mulVec secondVector = firstVector := by
  funext i
  fin_cases i <;>
    simp [swapMatrix, firstVector, secondVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rep_irreducible (W : Submodule ℂ Vec)
    (hW : ∀ g v, v ∈ W → (rep g).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv⟩ := (W.ne_bot_iff).mp hbot
  have hsign : signMatrix.mulVec v ∈ W := hW (0, true, false) v hvW
  have hswap (w : Vec) (hw : w ∈ W) : swapMatrix.mulVec w ∈ W :=
    hW (0, false, true) w hw
  have removeScalar (a : ℂ) (ha : a ≠ 0) (w : Vec) (hw : a • w ∈ W) : w ∈ W := by
    simpa [smul_smul, inv_mul_cancel₀ ha] using W.smul_mem a⁻¹ hw
  have hbasis : firstVector ∈ W ∧ secondVector ∈ W := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        funext i
        fin_cases i
        · exact h0
        · exact h1
      have hmem := W.sub_mem hvW hsign
      rw [sub_sign] at hmem
      have hsecond := removeScalar _ (mul_ne_zero (by norm_num) h1) _ hmem
      exact ⟨swap_second ▸ hswap _ hsecond, hsecond⟩
    · have hmem := W.add_mem hvW hsign
      rw [sum_sign] at hmem
      have hfirst := removeScalar _ (mul_ne_zero (by norm_num) h0) _ hmem
      exact ⟨hfirst, swap_first ▸ hswap _ hfirst⟩
  apply top_unique
  intro w _
  have hw : w 0 • firstVector + w 1 • secondVector = w := by
    funext i
    fin_cases i <;> simp [firstVector, secondVector]
  rw [← hw]
  exact W.add_mem (W.smul_mem _ hbasis.1) (W.smul_mem _ hbasis.2)

lemma rep_nonsplit :
    ¬ ∃ c : LorentzPlane → ℂˣ, ∀ g h,
      ((c g : ℂ) • rep g) * ((c h : ℂ) • rep h) =
        (c (lorentzMul g h) : ℂ) • rep (lorentzMul g h) := by
  rintro ⟨c, hc⟩
  let g : LorentzPlane := (0, true, false)
  let h : LorentzPlane := (0, false, true)
  have hcomm : lorentzMul g h = lorentzMul h g := by
    simp [g, h, lorentzMul]
  have hm := (hc g h).trans (hcomm ▸ hc h g).symm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul] at hm
  have he := congrArg (fun M : Mat => M 0 1) hm
  change (c g : ℂ) • ((c h : ℂ) • (signMatrix * swapMatrix) 0 1) =
    (c h : ℂ) • ((c g : ℂ) • (swapMatrix * signMatrix) 0 1) at he
  norm_num [signMatrix, swapMatrix, Matrix.mul_apply, Fin.sum_univ_two] at he
  have hz : (2 : ℂ) * (c g : ℂ) * (c h : ℂ) = 0 := by
    linear_combination he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Units.ne_zero (c g))) (Units.ne_zero (c h)) hz

end OMA.P_mo_282082

open OMA.P_mo_282082 in
theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  refine ⟨rep, ?_, rep_det, rfl, rep_mul, fun _ => rfl, rep_irreducible, rep_nonsplit⟩
  exact continuous_of_discreteTopology.comp continuous_snd
