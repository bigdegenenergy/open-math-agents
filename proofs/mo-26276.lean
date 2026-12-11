import OMAStatements.S_mo_26276

open OMA.S_mo_26276
open scoped BigOperators

namespace OMA.P_mo_26276

theorem prodPower {ι : Type*} [Fintype ι] (a : ι → ℂ) (ha : ∀ i, a i ^ 5 = 1) :
    (∏ i, a i) ^ 5 = 1 := by
  rw [← Finset.prod_pow]
  simp [ha]

theorem coordNe {z : ℂ} (hz : z ^ 5 = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

theorem scaledPartial (c : ℂ) (a : Fin 4 → ℂ) (i : Fin 4) :
    quinticPartial c a i * a i = 5 * a i ^ 5 + c * ∏ k, a k := by
  unfold quinticPartial
  rw [add_mul, mul_assoc c, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ring

theorem singularIff (c : ℂ) (a : Fin 4 → ℂ) :
    IsSingular c a ↔ (∀ i, a i ^ 5 = 1) ∧ c * (∏ i, a i) = -5 := by
  constructor
  · rintro ⟨hq, hd⟩
    have hscaled (i : Fin 4) : 5 * a i ^ 5 + c * (∏ k, a k) = 0 := by
      rw [← scaledPartial, hd, zero_mul]
    have heq (i j : Fin 4) : a i ^ 5 = a j ^ 5 := by
      linear_combination (hscaled i - hscaled j) / 5
    have hsum (i : Fin 4) : (∑ j, a j ^ 5) = 4 * a i ^ 5 := by
      calc
        _ = ∑ _ : Fin 4, a i ^ 5 := Finset.sum_congr rfl (fun j _ => heq j i)
        _ = _ := by simp [Fin.sum_univ_succ] <;> ring
    unfold quintic at hq
    have hp (i : Fin 4) : a i ^ 5 = 1 := by
      have hi := hq
      rw [hsum i] at hi
      linear_combination hscaled i - hi
    refine ⟨hp, ?_⟩
    have h0 := hscaled 0
    rw [hp] at h0
    linear_combination h0
  · rintro ⟨hp, hc⟩
    constructor
    · unfold quintic
      norm_num [hp, hc, Fin.sum_univ_succ]
    · intro i
      apply mul_right_cancel₀ (coordNe (hp i))
      rw [scaledPartial, hp, hc]
      ring

def fixed : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if i = j then 20 else -5
def testMatrix : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if i = j then 2 else 1

theorem fixedDet : fixed.det ≠ 0 := by
  have he : fixed * testMatrix = Matrix.diagonal (fun _ => (25 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp (disch := decide) only [Matrix.mul_apply, Fin.sum_univ_succ, fixed, testMatrix,
        Matrix.diagonal_apply, if_pos, if_neg] <;> norm_num)
  intro h
  have hz := congrArg Matrix.det he
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_diagonal] at hz
  norm_num [Fin.prod_univ_succ] at hz

theorem hessianDet {c : ℂ} {a : Fin 4 → ℂ} (hp : ∀ i, a i ^ 5 = 1)
    (hc : c * (∏ k, a k) = -5) : (hessian c a).det ≠ 0 := by
  have he : Matrix.diagonal a * hessian c a * Matrix.diagonal a = fixed := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst j
      simp only [hessian, fixed, if_pos (rfl : i = i), if_true]
      calc
        _ = 20 * a i ^ 5 := by ring
        _ = _ := by rw [hp, mul_one]
    · simp only [hessian, fixed, if_neg hij]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      calc
        _ = c * (a i * ((∏ k ∈ (Finset.univ.erase i).erase j, a k) * a j)) := by ring
        _ = -5 := by rw [Finset.prod_erase_mul _ _ hj,
            Finset.mul_prod_erase _ _ (Finset.mem_univ i), hc]
  intro h
  apply fixedDet
  rw [← he, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]

theorem coeffNecessary {c : ℂ} {a : Fin 4 → ℂ} (h : IsSingular c a) :
    c ^ 5 = (-5 : ℂ) ^ 5 := by
  obtain ⟨hp, hc⟩ := (singularIff c a).mp h
  have he : (c * (∏ i, a i)) ^ 5 = (-5 : ℂ) ^ 5 := congrArg (fun z : ℂ => z ^ 5) hc
  rwa [mul_pow, prodPower a hp, mul_one] at he

theorem countRoot : Nat.card {z : ℂ // z ^ 5 = 1} = 5 := by
  let e : {z : ℂ // z ^ 5 = 1} ≃ {z : ℂ // z ∈ Polynomial.nthRoots 5 1} :=
    Equiv.subtypeEquivRight (fun _ => (Polynomial.mem_nthRoots (by decide : 0 < 5)).symm)
  rw [Nat.card_congr e, ← Nat.card_congr (rootsOfUnityEquivNthRoots ℂ 5)]
  exact Complex.card_rootsOfUnity 5

theorem countSingular (c : ℂ) (hc : c ^ 5 = (-5 : ℂ) ^ 5) :
    Nat.card {a // IsSingular c a} = 125 := by
  have cn : c ≠ 0 := by
    intro h
    norm_num [h] at hc
  let f (a : {a // IsSingular c a}) (i : Fin 3) : {z : ℂ // z ^ 5 = 1} :=
    ⟨a.val i.succ, ((singularIff c a.val).mp a.property).1 i.succ⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨_, ha⟩ := (singularIff c a.val).mp a.property
      obtain ⟨hbpow, hb⟩ := (singularIff c b.val).mp b.property
      have htail (i : Fin 3) : a.val i.succ = b.val i.succ :=
        congrArg Subtype.val (congrFun hab i)
      rw [Fin.prod_univ_succ] at ha hb
      simp only [htail] at ha
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ htail i
      have he := mul_left_cancel₀ cn (ha.trans hb.symm)
      apply mul_right_cancel₀ (coordNe (prodPower _ fun j : Fin 3 => hbpow j.succ)) he
    · intro b
      let t := ∏ j : Fin 3, (b j).val
      have ht : t ^ 5 = 1 := prodPower _ fun j => (b j).property
      have hd : c * t ≠ 0 := mul_ne_zero cn (coordNe ht)
      let x : ℂ := -5 / (c * t)
      have hx : x ^ 5 = 1 := by
        change (-5 / (c * t)) ^ 5 = 1
        rw [div_pow, mul_pow, ht, mul_one, hc, div_self (by norm_num : (-5 : ℂ) ^ 5 ≠ 0)]
      let a : Fin 4 → ℂ := Fin.cons x (fun j => (b j).val)
      have ha : IsSingular c a := by
        apply (singularIff c a).mpr
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [a] using hx
          · simpa [a] using (b j).property
        · rw [Fin.prod_univ_succ]
          simp only [a, Fin.cons_zero, Fin.cons_succ]
          change c * (x * t) = -5
          rw [mul_left_comm]
          exact ((div_eq_iff hd).mp (rfl : (-5 : ℂ) / (c * t) = x)).symm
      refine ⟨⟨a, ha⟩, funext fun j => Subtype.ext ?_⟩
      change a j.succ = (b j).val
      simp [a]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, countRoot]
  simp

end OMA.P_mo_26276

open OMA.P_mo_26276

theorem OMA.solution : type_of% @OMA.S_mo_26276.main := by
  classical
  constructor
  · intro c a h
    obtain ⟨hp, hc⟩ := (singularIff c a).mp h
    exact ⟨fun i => coordNe (hp i), hessianDet hp hc⟩
  · intro c
    by_cases hc : c ^ 5 = (-5 : ℂ) ^ 5
    · rw [if_pos hc, countSingular c hc]
    · rw [if_neg hc]
      letI : IsEmpty {a // IsSingular c a} := ⟨fun a => hc (coeffNecessary a.property)⟩
      exact Nat.card_of_isEmpty
