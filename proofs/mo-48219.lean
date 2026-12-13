import OMAStatements.S_mo_48219
import Mathlib.Tactic.Ring

open OMA.S_mo_48219

namespace OMA.P_mo_48219

theorem unit_of_mul {k : Type} [CommRing k] {a b c : k}
    (hab : a * b = 1) (hcb : c * a = a) : c = 1 := by
  calc
    c = c * (a * b) := by rw [hab, mul_one]
    _ = a * b := by rw [← mul_assoc, hcb]
    _ = 1 := hab

theorem inverse_unique {k : Type} [CommRing k] {a b c : k}
    (hab : a * b = 1) (hac : a * c = 1) : b = c := by
  calc
    b = b * (a * c) := by rw [hac, mul_one]
    _ = (a * b) * c := by ring
    _ = c := by rw [hab, one_mul]

theorem twist_skew {k Γ : Type} [CommRing k]
    (ε σ τ : Γ → Γ → k) (he : ∀ a b, ε a b * ε b a = 1)
    (hi : ∀ a b, σ a b * τ a b = 1) (a b : Γ) :
    twistedFactor ε σ τ a b * twistedFactor ε σ τ b a = 1 := by
  unfold twistedFactor
  calc
    _ = (ε a b * ε b a) * (σ a b * τ a b) * (σ b a * τ b a) := by ring
    _ = 1 := by rw [he, hi, hi, one_mul, one_mul]

end OMA.P_mo_48219

open OMA.P_mo_48219

theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  intro k Γ L _ _ _ _ H ε br hε hbr
  rcases hε with ⟨el, er, es⟩
  rcases hbr with ⟨⟨_, _, hs⟩, _, _, sl, sr, hg, sk, jac⟩
  have e0 (a : Γ) : ε 0 a = 1 := by
    apply unit_of_mul (es a a)
    simpa only [zero_add] using (el 0 a a).symm
  have e0r (a : Γ) : ε a 0 = 1 := by
    simpa only [e0, mul_one] using es a 0
  have jac0 (a : Γ) (x y z : L) (hx : H 0 x) (hy : H a y) :
      br x (br y z) = br (br x y) z + br y (br x z) := by
    simpa only [e0, one_smul] using jac 0 a x y z hx hy
  refine ⟨⟨fun a => ⟨e0 a, e0r a⟩, fun a => es a a, ?_⟩, ?_, ?_, ?_⟩
  · intro a b
    rw [el, er, er]
    calc
      _ = (ε a a * ε b b) * (ε a b * ε b a) := by ring
      _ = _ := by rw [es, mul_one]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      simpa only [zero_add] using hg 0 0 x y hx hy
    · intro x y hx hy
      simpa only [e0, one_smul] using sk 0 0 x y hx hy
    · intro x y z hx hy _
      exact jac0 0 x y z hx hy
    · intro a x v hx hv
      simpa only [zero_add] using hg 0 a x v hx hv
    · intro a x y v hx hy _
      rw [jac0 0 x y v hx hy, add_sub_cancel_right]
    · intro a b x u v hx hu _
      exact jac0 a x u v hx hu
  · intro σ τ hc
    rcases hc with ⟨hi, coc⟩
    refine ⟨?_, twist_skew ε σ τ es hi, ?_, ?_, ?_, ?_⟩
    · intro a
      unfold twistedFactor
      rw [mul_assoc, hi, mul_one]
    · intro a b x y hx hy
      exact hs (a + b) (σ a b) (br x y) (hg a b x y hx hy)
    · intro a b x y hx hy
      unfold twistedBr twistedFactor
      rw [sk a b x y hx hy, smul_neg, ← mul_smul, ← mul_smul]
      congr 2
      calc
        σ a b * ε a b = (ε a b * σ a b) * (σ b a * τ b a) := by
          rw [hi, mul_one, mul_comm]
        _ = ε a b * σ a b * τ b a * σ b a := by ring
    · intro a b c x y z hx hy _
      have hcoeff :
          twistedFactor ε σ τ a b * (σ b (a + c) * σ a c) =
            (σ a b * σ (a + b) c) * ε a b := by
        unfold twistedFactor
        rw [← coc b a c, add_comm b a]
        calc
          _ = ((σ a b * σ (a + b) c) * ε a b) * (σ b a * τ b a) := by ring
          _ = _ := by rw [hi, mul_one]
      simp only [twistedBr, sl, sr, ← mul_smul]
      rw [← coc a b c, jac a b x y z hx hy, smul_add, ← mul_smul, hcoeff,
        mul_comm (σ (a + b) c) (σ a b)]
    · intro h a x v
      simp only [twistedBr, h, one_smul]
  · intro σ τ ml mr hi
    have il (a b c : Γ) : τ (a + b) c = τ a c * τ b c := by
      apply inverse_unique (hi (a + b) c)
      rw [ml]
      calc
        _ = (σ a c * τ a c) * (σ b c * τ b c) := by ring
        _ = 1 := by rw [hi, hi, one_mul]
    have ir (a b c : Γ) : τ a (b + c) = τ a b * τ a c := by
      apply inverse_unique (hi a (b + c))
      rw [mr]
      calc
        _ = (σ a b * τ a b) * (σ a c * τ a c) := by ring
        _ = 1 := by rw [hi, hi, one_mul]
    refine ⟨⟨hi, ?_⟩, ⟨?_, ?_, twist_skew ε σ τ es hi⟩⟩
    · intro a b c
      rw [ml, mr]
      ring
    · intro a b c
      unfold twistedFactor
      rw [el, ml, ir]
      ring
    · intro a b c
      unfold twistedFactor
      rw [er, mr, il]
      ring
