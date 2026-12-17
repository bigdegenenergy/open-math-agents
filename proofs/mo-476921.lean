import OMAStatements.S_mo_476921
import Mathlib

open OMA.S_mo_476921

namespace OMA.P_mo_476921

section one

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma om0 (S : SurrealLikeField F) : S.omega 0 = 1 := by
  have h := S.omega_add 0 0
  rw [add_zero] at h
  have hp := S.omega_pos 0
  have h2 : S.omega 0 * (S.omega 0 - 1) = 0 := by rw [mul_sub, ← h]; ring
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd h1 hp.ne'
  · linarith

lemma omneg (S : SurrealLikeField F) (x : F) : S.omega (-x) = (S.omega x)⁻¹ := by
  have h := S.omega_add x (-x)
  rw [add_neg_cancel, om0] at h
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

lemma mono (S : SurrealLikeField F) : StrictMono S.omega := fun x y h => by
  have := S.omega_dom x y h 1
  simpa using this

lemma uniq (S : SurrealLikeField F) (c : F) (hc : 0 < c) (x₁ x₂ : F)
    (h₁ : x₁ = S.omega (-c * x₁)) (h₂ : x₂ = S.omega (-c * x₂)) : x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · exfalso
    have h3 : -c * x₂ < -c * x₁ := by nlinarith
    have h4 := mono S h3
    rw [← h₁, ← h₂] at h4
    linarith
  · exact h
  · exfalso
    have h3 : -c * x₁ < -c * x₂ := by nlinarith
    have h4 := mono S h3
    rw [← h₁, ← h₂] at h4
    linarith

lemma infin (S : SurrealLikeField F) (c : F) (hc : 0 < c) (x : F)
    (hx : x = S.omega (-c * x)) : 0 < x ∧ ∀ n : ℕ, (n : F) * x < 1 := by
  have p : 0 < x := by rw [hx]; exact S.omega_pos _
  refine ⟨p, fun n => ?_⟩
  have h0 : -c * x < 0 := by nlinarith
  have h1 := S.omega_dom _ _ h0 n
  rw [om0, ← hx] at h1
  exact h1

lemma lt_absurd (S : SurrealLikeField F) (q₁ q₂ : ℚ) (hq1 : 0 < q₁) (hq2 : 0 < q₂) (x₁ x₂ : F)
    (hx1 : x₁ = S.omega (-(q₁ : F) * x₁)) (hx2 : x₂ = S.omega (-(q₂ : F) * x₂))
    (h : x₁ < x₂) : False := by
  have c1 : (0:F) < q₁ := Rat.cast_pos.mpr hq1
  have c2 : (0:F) < q₂ := Rat.cast_pos.mpr hq2
  have p1 : 0 < x₁ := by rw [hx1]; exact S.omega_pos _
  have h' : S.omega (-(q₁ : F) * x₁) < S.omega (-(q₂ : F) * x₂) := by
    rw [← hx1, ← hx2]; exact h
  have hlt : -(q₁ : F) * x₁ < -(q₂ : F) * x₂ := (mono S).lt_iff_lt.mp h'
  obtain ⟨n, hn⟩ := exists_nat_gt (q₁ / q₂)
  have hn' : q₁ < (n : ℚ) * q₂ := by rwa [div_lt_iff₀ hq2] at hn
  have hnF : (q₁ : F) < (n : F) * (q₂ : F) := by exact_mod_cast hn'
  have hd := S.omega_dom _ _ hlt n
  rw [← hx1, ← hx2] at hd
  nlinarith [mul_pos c2 (sub_pos.mpr hd), mul_pos p1 (sub_pos.mpr hnF)]

lemma spec_uniq (S : SurrealLikeField F) (q₁ q₂ : ℚ)
    (h1 : InFixedPointSpec S q₁) (h2 : InFixedPointSpec S q₂) : q₁ = q₂ := by
  obtain ⟨hq1, x₁, hx1⟩ := h1
  obtain ⟨hq2, x₂, hx2⟩ := h2
  have p1 : 0 < x₁ := by rw [hx1]; exact S.omega_pos _
  have hx : x₁ = x₂ := by
    rcases lt_trichotomy x₁ x₂ with h | h | h
    · exact (lt_absurd S q₁ q₂ hq1 hq2 x₁ x₂ hx1 hx2 h).elim
    · exact h
    · exact (lt_absurd S q₂ q₁ hq2 hq1 x₂ x₁ hx2 hx1 h).elim
  subst hx
  have h3 : S.omega (-(q₁ : F) * x₁) = S.omega (-(q₂ : F) * x₁) := hx1.symm.trans hx2
  have h4 := (mono S).injective h3
  have h5 : (q₁ : F) = (q₂ : F) := by
    have h6 : (q₁ : F) * x₁ = (q₂ : F) * x₁ := by linarith
    exact mul_right_cancel₀ p1.ne' h6
  exact_mod_cast h5

lemma resc_spec (S : SurrealLikeField F) (h1 : InFixedPointSpec S 1) (r : ℚ) (hr : 0 < r)
    (q : ℚ) : InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹ := by
  constructor
  · rintro ⟨hq, x, hx⟩
    have hs : InFixedPointSpec S (r * q) := ⟨mul_pos hr hq, x, by
      have hx' : x = S.omega ((r : F) * (-(q : F) * x)) := hx
      refine hx'.trans ?_
      congr 1
      push_cast
      ring⟩
    have h2 := spec_uniq S _ _ hs h1
    exact eq_inv_of_mul_eq_one_right h2
  · rintro rfl
    obtain ⟨_, x, hx⟩ := h1
    have hr' : (r : F) ≠ 0 := (Rat.cast_pos.mpr hr).ne'
    have hrr : (r : F) * (r : F)⁻¹ = 1 := mul_inv_cancel₀ hr'
    refine ⟨inv_pos.mpr hr, x, hx.trans ?_⟩
    show S.omega (-((1 : ℚ) : F) * x) = S.omega ((r : F) * (-((r⁻¹ : ℚ) : F) * x))
    congr 1
    push_cast
    linear_combination x * hrr

end one

section two

variable {F₁ F₂ : Type} [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
  [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
  {S₁ : SurrealLikeField F₁} {S₂ : SurrealLikeField F₂}

def toRE (e : SurrealLikeIso S₁ S₂) : F₁ ≃+* F₂ :=
  { e.toEquiv with map_mul' := e.map_mul, map_add' := e.map_add }

lemma e_q (e : SurrealLikeIso S₁ S₂) (q : ℚ) (x : F₁) :
    e.toEquiv (-(q : F₁) * x) = -(q : F₂) * e.toEquiv x := by
  have h : (toRE e) (-(q : F₁) * x) = -(q : F₂) * (toRE e) x := by
    rw [map_mul, map_neg, map_ratCast]
  exact h

lemma e_zero (e : SurrealLikeIso S₁ S₂) : e.toEquiv 0 = 0 := by
  have h : (toRE e) 0 = 0 := map_zero _
  exact h

lemma spec_iff (e : SurrealLikeIso S₁ S₂) (q : ℚ) :
    InFixedPointSpec S₁ q ↔ InFixedPointSpec S₂ q := by
  constructor
  · rintro ⟨hq, x, hx⟩
    refine ⟨hq, e.toEquiv x, ?_⟩
    rw [← e_q, ← e.map_omega, ← hx]
  · rintro ⟨hq, y, hy⟩
    refine ⟨hq, e.toEquiv.symm y, ?_⟩
    apply e.toEquiv.injective
    rw [e.map_omega, e_q, Equiv.apply_symm_apply]
    exact hy

end two

end OMA.P_mo_476921

open OMA.P_mo_476921

theorem OMA.solution : type_of% @OMA.S_mo_476921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ S
    exact ⟨om0 S, omneg S, mono S, (mono S).injective⟩
  · intro F _ _ _ S c hc
    exact ⟨fun x₁ x₂ h1 h2 => uniq S c hc x₁ x₂ h1 h2, fun x hx => infin S c hc x hx⟩
  · intro F _ _ _ S q₁ q₂ h1 h2
    exact spec_uniq S q₁ q₂ h1 h2
  · intro F₁ F₂ _ _ _ _ _ _ S₁ S₂ e q
    exact spec_iff e q
  · intro F _ _ _ S e
    refine ⟨fun q x hq hx => ?_, fun n => ?_⟩
    · have h : e.toEquiv x = S.omega (-(q : F) * e.toEquiv x) := by
        rw [← e_q, ← e.map_omega, ← hx]
      exact uniq S (q : F) (Rat.cast_pos.mpr hq) _ _ h hx
    · induction n with
      | zero => exact e_zero e
      | succ n ih =>
        show e.toEquiv (S.omega (iterOmega S n 0)) = S.omega (iterOmega S n 0)
        rw [e.map_omega, ih]
  · intro F _ _ _ S h1
    refine ⟨fun r hr q => resc_spec S h1 r hr q, fun r₁ r₂ hr₁ hr₂ hne => ⟨fun e => hne ?_⟩⟩
    have h2 : InFixedPointSpec (S.rescale r₁ hr₁) r₁⁻¹ := (resc_spec S h1 r₁ hr₁ _).mpr rfl
    have h3 := (resc_spec S h1 r₂ hr₂ _).mp ((spec_iff e _).mp h2)
    exact inv_inj.mp h3
