import OMAStatements.S_mo_431022

open OMA.S_mo_431022

namespace OMA.P_mo_431022

theorem periodic_pos {A : Type} [CStarAlgebra A] (b : A) (m : ℕ)
    (hm : 1 ≤ m) (h : (star b * b) ^ (2*m) = (star b * b)^m) :
    IsIdempotentElem (star b * b) := by
  have hs : IsSelfAdjoint (star b * b) := by simp
  have he : (spectrum ℝ (star b * b)).EqOn
      (fun r : ℝ => r ^ (2*m)) (fun r => r ^ m) := by
    apply eqOn_of_cfc_eq_cfc (ha := hs)
    rw [cfc_pow_id _ _ hs, cfc_pow_id _ _ hs]
    exact h
  apply (isIdempotentElem_iff_spectrum_subset ℝ _ hs).2
  intro r hr
  have hn := spectrum_star_mul_self_nonneg r hr
  have he' := he hr
  change r ^ (2*m) = r ^ m at he'
  rw [two_mul, pow_add] at he'
  have hm' : m ≠ 0 := by omega
  by_cases hz : r = 0
  · simp [hz]
  · have hp : r ^ m ≠ 0 := pow_ne_zero _ hz
    have ho : r ^ m = 1 := by
      apply (mul_left_cancel₀ hp)
      simpa using he'
    have hr' := (pow_eq_one_iff_of_nonneg hn hm').mp ho
    simp [hr']

theorem act {A : Type} [CStarAlgebra A] (x : A)
    (hp : (x * star x) * (x * star x) = x * star x) :
    x * star x * x = x := by
  let p := x * star x
  have hs : star p = p := by simp [p]
  have hpp : p * p = p := hp
  have hz : (p*x-x)*star (p*x-x) = 0 := by
    calc
      _ = p*(x*star x)*p - p*(x*star x) - (x*star x)*p + x*star x := by
        rw [star_sub, star_mul, hs]
        noncomm_ring
      _ = 0 := by change p*p*p - p*p - p*p + p = 0; simp [hpp]
  exact sub_eq_zero.mp ((CStarRing.mul_star_self_eq_zero_iff _).mp hz)

theorem comm {A : Type} [CStarAlgebra A] (p q : A)
    (hp : p*p=p) (hq : q*q=q) (hps : star p = p) (hqs : star q = q)
    (h : (p*q)*star (p*q)*(p*q) = p*q) : p*q=q*p := by
  have h' : p*q*p*q=p*q := by
    calc
      p*q*p*q = (p*q)*star (p*q)*(p*q) := by
        rw [star_mul, hps, hqs]
        calc
          p*q*p*q = p*(q*q)*(p*p)*q := by rw [hp,hq]
          _ = _ := by noncomm_ring
      _ = _ := h
  have h'' : p*q*p*q*p = p*q*p := congrArg (· * p) h'
  have hz : (p*q-p*q*p)*star (p*q-p*q*p)=0 := by
    calc
      _ = p*(q*q)*p - p*q*p*q*p - p*q*p*q*p + p*q*(p*p)*q*p := by
        simp only [star_sub, star_mul, hps, hqs]
        noncomm_ring
      _ = 0 := by rw [hp,hq,h'']; simp
  have he : p*q=p*q*p := sub_eq_zero.mp ((CStarRing.mul_star_self_eq_zero_iff _).mp hz)
  have he' := congrArg star he
  simp only [star_mul, hps, hqs] at he'
  exact he.trans (by simpa [mul_assoc] using he'.symm)

end OMA.P_mo_431022

open OMA.P_mo_431022

theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro A inst S hm hs hp
  have hid (x : A) (hx : x ∈ S) : (x*star x)*(x*star x)=x*star x := by
    obtain ⟨m, h₁, h₂⟩ := hp (x*star x) (hm x hx _ (hs x hx))
    have h := periodic_pos (star x) m h₁ (by simpa only [star_star] using h₂)
    simpa only [star_star] using h.eq
  have ha (x : A) (hx : x ∈ S) : x*star x*x=x := act x (hid x hx)
  refine ⟨ha, ?_⟩
  intro x hx y hy
  have hx' := hm x hx _ (hs x hx)
  have hy' := hm y hy _ (hs y hy)
  exact comm (x*star x) (y*star y) (hid x hx) (hid y hy)
    (by simp) (by simp) (ha _ (hm _ hx' _ hy'))
