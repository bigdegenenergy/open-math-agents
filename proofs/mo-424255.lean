import OMAStatements.S_mo_424255
import Mathlib

open OMA.S_mo_424255

namespace OMA.P_mo_424255

variable {k : Type} [Field k]

lemma projection_scale (x y w t : k) (ht : t ≠ 0) :
    equivP3 (veronese x y w) (veronese (t * x) (t * y) (t ^ 2 * w)) := by
  refine ⟨t ^ 2, pow_ne_zero _ ht, ?_, ?_, ?_, rfl⟩ <;>
    dsimp [veronese] <;> ring

lemma recover_scale {a b w A B W s : k} (ha : a ≠ 0) (hs : s ≠ 0)
    (hA : A ^ 2 = s * a ^ 2) (hB : A * B = s * (a * b)) (hW : W = s * w) :
    ∃ t : k, t ≠ 0 ∧ A = t * a ∧ B = t * b ∧ W = t ^ 2 * w := by
  have hAn : A ≠ 0 := by
    intro h
    exact (mul_ne_zero hs (pow_ne_zero 2 ha)) (by simpa [h] using hA.symm)
  let t := A / a
  have ht : t ≠ 0 := div_ne_zero hAn ha
  have hta : A = t * a := by dsimp [t]; field_simp
  have hts : t ^ 2 = s := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [hta] at hA
    calc
      t ^ 2 * a ^ 2 = (t * a) ^ 2 := by ring
      _ = _ := hA
  refine ⟨t, ht, hta, ?_, by rwa [hts]⟩
  apply mul_left_cancel₀ hAn
  rw [hB, hta, ← hts]
  ring

lemma lift_quadric {a b c d : k} (h : onQuadricCone a b c d)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ x y w : k, (x ≠ 0 ∨ y ≠ 0) ∧ equivP3 (veronese x y w) (a, b, c, d) := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have hb2 : b ^ 2 = 0 := by simpa [ha] using h.2.symm
      by_contra hb
      exact pow_ne_zero 2 hb hb2
    have hc : c ≠ 0 := by simpa [ha, hb] using hn
    refine ⟨0, 1, d / c, Or.inr one_ne_zero, c, hc, ?_, ?_, ?_, ?_⟩
    · simp [veronese, ha]
    · simp [veronese, hb]
    · simp [veronese]
    · dsimp [veronese]; field_simp
  · refine ⟨1, b / a, d / a, Or.inl one_ne_zero, a, ha, ?_, ?_, ?_, ?_⟩
    · simp [veronese]
    · dsimp [veronese]; field_simp
    · dsimp [veronese]; field_simp; linear_combination h.2
    · dsimp [veronese]; field_simp

lemma scaled_equation (F : Fin 15 → k) (x y w s : k) (hs : s ≠ 0) :
    (s * w) ^ 2 = quadricF4 F (s * x ^ 2) (s * (x * y)) (s * y ^ 2) ↔
      w ^ 2 = evalF4 F x y := by
  have h : quadricF4 F (s * x ^ 2) (s * (x * y)) (s * y ^ 2) =
      s ^ 2 * evalF4 F x y := by unfold quadricF4 evalF4; ring
  rw [h, mul_pow]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ hs), fun h => by rw [h]⟩

end OMA.P_mo_424255

open OMA.P_mo_424255

theorem OMA.solution : type_of% @OMA.S_mo_424255.main := by
  intro k _ h2 F
  have hp : isSingularDP2 F 0 0 1 0 ↔ F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 := by
    simp [isSingularDP2, onDelPezzo2, evalQuartic, dQuarticDx, dQuarticDy,
      dQuarticDz, evalQ2, evalC3, evalF4]
    aesop
  refine ⟨by simp [onDelPezzo2, evalQuartic, evalQ2, evalC3, evalF4], ?_, hp, ?_⟩
  · rintro x y z w ⟨⟨_, he⟩, hw, hx, hy, hz⟩
    have hw0 := (mul_eq_zero.mp hw).resolve_left h2
    exact ⟨hw0, by simpa [hw0] using he.symm, hx, hy, hz⟩
  intro hP
  obtain ⟨h0, h1, h2F⟩ := hp.mp hP
  have quartic (x y z : k) : evalQuartic F x y z =
      evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y := by
    simp [evalQuartic, h0, h1, h2F]
  have surface {x y z w : k} (h : x ≠ 0 ∨ y ≠ 0) :
      onDelPezzo2 F x y z w ↔
        w ^ 2 = evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y := by
    rw [onDelPezzo2, quartic, and_iff_right]
    exact h.imp id Or.inl
  have away {x y z w : k} (h : x ≠ 0 ∨ y ≠ 0) :
      ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w) := by
    rintro ⟨_, _, hx, hy, _, _⟩
    simp only [Prod.fst, Prod.snd, mul_zero] at hx hy
    exact h.elim (fun hn => hn hx) (fun hn => hn hy)
  have project {x y z w : k} (h : onDelPezzo2 F x y z w)
      (hn : ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w)) : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨hnz, hw⟩ := h
    have hw0 : w = 0 := by simpa [quartic, evalQ2, evalC3, evalF4] using hw
    subst w
    exact hn ⟨z, by simpa using hnz, by simp, by simp, by simp, by simp⟩
  refine ⟨?_, ?_, fun _ _ _ _ => lift_quadric, ?_, ?_, ?_, ?_⟩
  · intro x y z w h hn
    have hxy := project h hn
    exact ⟨hxy, hxy.elim (fun hx => Or.inl (pow_ne_zero _ hx))
      (fun hy => Or.inr (Or.inr (Or.inl (pow_ne_zero _ hy)))), by ring⟩
  · rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ ⟨t,ht,hx,hy,_,hw⟩
    dsimp at hx hy hw
    subst X Y W
    exact projection_scale x y w t ht
  · intro x y w X Y W hxy
    constructor
    · rintro ⟨s,hs,hx,hm,hy,hw⟩
      change X ^ 2 = s * x ^ 2 at hx
      change X * Y = s * (x * y) at hm
      change Y ^ 2 = s * y ^ 2 at hy
      change W = s * w at hw
      rcases hxy with h | h
      · exact recover_scale h hs hx hm hw
      · rw [mul_comm X Y, mul_comm x y] at hm
        obtain ⟨t,ht,hY,hX,hW⟩ := recover_scale h hs hy hm hw
        exact ⟨t,ht,hX,hY,hW⟩
    · rintro ⟨t,ht,hX,hY,hW⟩
      dsimp at hX hY hW
      subst X Y W
      exact projection_scale x y w t ht
  · intro x y w hq
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      exact hq (by simp [evalQ2, h.1, h.2])
    let a := evalQ2 F x y
    let b := evalC3 F x y
    have ha : 2 * a ≠ 0 := mul_ne_zero h2 hq
    have he (z : k) : onDelPezzo2 F x y z w ↔
        (2 * a * z + b) ^ 2 = discrimDP2 F x y w := by
      rw [surface hxy]
      change _ ↔ (2 * a * z + b) ^ 2 = b ^ 2 - 4 * a * (evalF4 F x y - w ^ 2)
      constructor
      · intro h; linear_combination (-4 * a) * h
      · intro h
        apply mul_left_cancel₀ (mul_ne_zero ha h2)
        linear_combination -h
    have flip (z : k) : 2 * a * (-z - b / a) + b = -(2 * a * z + b) := by
      have han : a ≠ 0 := hq
      field_simp
      <;> ring
    refine ⟨he, ?_, ?_, ?_⟩
    · intro z hz
      apply (he _).mpr
      rw [flip, neg_sq]
      exact (he _).mp hz
    · intro z Z hz hZ
      have hs := ((he _).mp hZ).trans ((he _).mp hz).symm
      have hm : ((2 * a * Z + b) - (2 * a * z + b)) *
          ((2 * a * Z + b) + (2 * a * z + b)) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hm with h | h
      · exact Or.inl (mul_left_cancel₀ ha (by linear_combination h))
      · refine Or.inr (mul_left_cancel₀ ha ?_)
        have hf := flip z
        linear_combination h - hf
    · intro d hd
      have han : a ≠ 0 := hq
      have h : 2 * a * ((d - b) / (2 * a)) + b = d := by
        field_simp [ha, han, h2] <;> ring
      exact ⟨_, (he _).mpr (h.symm ▸ hd), h⟩
  · rintro ⟨h3,h4,h5⟩ x y w hc
    let t := evalC3 F x y
    let d := w ^ 2 - evalF4 F x y
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      exact hc (by simp [evalC3, h.1, h.2])
    have hscaled : x * t ≠ 0 ∨ y * t ≠ 0 :=
      hxy.imp (fun h => mul_ne_zero h hc) (fun h => mul_ne_zero h hc)
    change onDelPezzo2 F (x * t) (y * t) d (w * t ^ 2) ∧
      ¬ equivP1112 (0,0,1,0) (x * t,y * t,d,w * t ^ 2) ∧
      equivP3 (veronese (x * t) (y * t) (w * t ^ 2)) (veronese x y w) ∧ _
    refine ⟨?_, away hscaled, ?_, ?_⟩
    · rw [surface hscaled]
      simp only [evalQ2, h3, h4, h5, zero_mul, add_zero, zero_add]
      have ht : evalC3 F (x * t) (y * t) = evalC3 F x y * t ^ 3 := by unfold evalC3; ring
      have hf : evalF4 F (x * t) (y * t) = evalF4 F x y * t ^ 4 := by unfold evalF4; ring
      rw [ht, hf]
      change (w * t ^ 2) ^ 2 = t * t ^ 3 * (w ^ 2 - evalF4 F x y) + _
      ring
    · have htn : t ≠ 0 := hc
      refine ⟨(t ^ 2)⁻¹, inv_ne_zero (pow_ne_zero _ htn), ?_, ?_, ?_, ?_⟩ <;>
        dsimp only [veronese, Prod.fst, Prod.snd] <;>
        field_simp [htn] <;> ring
    · intro z hz
      have he := (surface hxy).mp hz
      refine ⟨t, hc, mul_comm _ _, mul_comm _ _, ?_, mul_comm _ _⟩
      change d = t * z
      simp only [evalQ2, h3, h4, h5, zero_mul, add_zero, zero_add] at he
      exact sub_eq_iff_eq_add.mpr he
  · rintro ⟨h3,h4,h5,h6,h7,h8,h9⟩
    have cone {x y z w : k} (h : x ≠ 0 ∨ y ≠ 0) :
        onDelPezzo2 F x y z w ↔ w ^ 2 = evalF4 F x y := by
      rw [surface h]
      simp [evalQ2, evalC3, h3, h4, h5, h6, h7, h8, h9]
    refine ⟨?_, fun x y w h he z => ⟨(cone h).mpr he, away h⟩⟩
    intro a b c d
    constructor
    · rintro ⟨x,y,z,w,h,hn,s,hs,ha,hb,hc,hd⟩
      dsimp [veronese] at ha hb hc hd
      subst a b c d
      have hxy := project h hn
      refine ⟨⟨hxy.elim (fun hx => Or.inl (mul_ne_zero hs (pow_ne_zero _ hx)))
        (fun hy => Or.inr (Or.inr (Or.inl (mul_ne_zero hs (pow_ne_zero _ hy))))), by ring⟩, ?_⟩
      exact (scaled_equation F x y w s hs).mpr ((cone hxy).mp h)
    · rintro ⟨h,he⟩
      have hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
        by_contra! hn
        obtain ⟨rfl,rfl,rfl⟩ := hn
        have hd : d = 0 := by simpa [quadricF4] using he
        simpa [hd] using h.1
      obtain ⟨x,y,w,hxy,s,hs,ha,hb,hc,hd⟩ := lift_quadric h hn
      dsimp [veronese] at ha hb hc hd
      exact ⟨x,y,0,w,(cone hxy).mpr ((scaled_equation F x y w s hs).mp
        (by simpa only [ha,hb,hc,hd] using he)),away hxy,s,hs,ha,hb,hc,hd⟩
