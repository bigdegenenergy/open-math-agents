import OMAStatements.S_mo_403119
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

open OMA.S_mo_403119

namespace OMA.P_mo_403119

variable {A : Type} [AddCommGroup A]

lemma zero_value (f : A → Circle) (hf : ∀ x y, f (x + y) = f x * f y) :
    f 0 = 1 := by
  have h : f 0 = f 0 * f 0 := by simpa using hf 0 0
  apply mul_left_cancel (a := f 0)
  simpa using h.symm

lemma neg_value (f : A → Circle) (hf : ∀ x y, f (x + y) = f x * f y) (x : A) :
    f (-x) = (f x)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  simpa [zero_value f hf] using (hf (-x) x).symm

lemma nsmul_value (f : A → Circle) (hf : ∀ x y, f (x + y) = f x * f y)
    (n : ℕ) (x : A) : f (n • x) = f x ^ n := by
  induction n with
  | zero => simp [zero_value f hf]
  | succ n ih => rw [succ_nsmul, hf, ih, pow_succ]

lemma refinement_eq (b : A → A → Circle) (q : A → Circle) (x y : A) :
    q (x + y) * (q x)⁻¹ * (q y)⁻¹ = b x y ↔
      q (x + y) = b x y * q x * q y := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  ac_nf <;> rfl

end OMA.P_mo_403119

open OMA.P_mo_403119

theorem OMA.solution : type_of% @OMA.S_mo_403119.main := by
  intro A _ _ b hb
  obtain ⟨hadd, hsym⟩ := hb
  have ratio (p q : A → Circle) (hp : IsQuadRefinement b p)
      (hq : IsQuadRefinement b q) :
      (∀ x y, p (x + y) * (q (x + y))⁻¹ =
        (p x * (q x)⁻¹) * (p y * (q y)⁻¹)) ∧
      (∀ x, (p x * (q x)⁻¹) ^ 2 = 1) := by
    have h (x y : A) : p (x + y) * (q (x + y))⁻¹ =
        (p x * (q x)⁻¹) * (p y * (q y)⁻¹) := by
      rw [(refinement_eq b p x y).mp (hp.2.2 x y),
        (refinement_eq b q x y).mp (hq.2.2 x y)]
      simp only [mul_inv_rev]
      calc
        _ = (b x y * (b x y)⁻¹) * ((p x * (q x)⁻¹) * (p y * (q y)⁻¹)) := by
          ac_rfl
        _ = _ := by simp
    refine ⟨h, fun x => ?_⟩
    simpa [hp.1, hq.1, hp.2.1, hq.2.1, pow_two] using (h x (-x)).symm
  refine ⟨ratio, ?_, ?_⟩
  · intro q χ hq hχ hsq
    refine ⟨by simp [hq.1, zero_value χ hχ], fun x => ?_, fun x y => ?_⟩
    · have hs : χ x = (χ x)⁻¹ :=
        eq_inv_iff_mul_eq_one.mpr (by simpa [pow_two] using hsq x)
      simp only [hq.2.1, neg_value χ hχ, ← hs]
    · apply (refinement_eq b (fun a => q a * χ a) x y).mpr
      rw [(refinement_eq b q x y).mp (hq.2.2 x y), hχ]
      ac_rfl
  · rintro ⟨n, hn⟩
    let k := n + 1
    let q : A → Circle := fun x => b (k • x) x
    have haddR (x y z : A) : b x (y + z) = b x y * b x z := by
      rw [hsym x (y + z), hadd, hsym y x, hsym z x]
    have hcross (x y : A) : b (k • x) y * b (k • y) x = b x y := by
      have hk : k + k = Fintype.card A + 1 := by dsimp [k]; omega
      have hc : b x y ^ Fintype.card A = 1 := by
        rw [← nsmul_value (fun a => b a y) (fun a c => hadd a c y),
          card_nsmul_eq_zero, zero_value (fun a => b a y) (fun a c => hadd a c y)]
      calc
        _ = b x y ^ k * b x y ^ k := by
          rw [nsmul_value (fun a => b a y) (fun a c => hadd a c y),
            nsmul_value (fun a => b a x) (fun a c => hadd a c x), hsym y x]
        _ = b x y := by rw [← pow_add, hk, pow_succ, hc, one_mul]
    have hq : IsQuadRefinement b q := by
      refine ⟨?_, ?_, ?_⟩
      · change b (k • (0 : A)) 0 = 1
        rw [nsmul_zero, zero_value (fun a => b a 0) (fun a c => hadd a c 0)]
      · intro x
        change b (k • (-x)) (-x) = b (k • x) x
        rw [smul_neg, neg_value (fun a => b a (-x)) (fun a c => hadd a c (-x)),
          neg_value (b (k • x)) (haddR (k • x)), inv_inv]
      · intro x y
        apply (refinement_eq b q x y).mpr
        change b (k • (x + y)) (x + y) = b x y * b (k • x) x * b (k • y) y
        rw [smul_add, hadd, haddR, haddR, ← hcross x y]
        ac_rfl
    refine ⟨q, hq, ?_⟩
    intro p hp
    obtain ⟨hr, hs⟩ := ratio p q hp hq
    funext x
    suffices h : p x * (q x)⁻¹ = 1 by
      simpa using mul_inv_eq_iff_eq_mul.mp h
    have hc := nsmul_value (fun a => p a * (q a)⁻¹) hr (Fintype.card A) x
    rw [card_nsmul_eq_zero, zero_value (fun a => p a * (q a)⁻¹) hr,
      hn, pow_succ, pow_mul, hs, one_pow, one_mul] at hc
    exact hc.symm
