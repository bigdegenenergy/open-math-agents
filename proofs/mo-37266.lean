import OMAStatements.S_mo_37266

open OMA.S_mo_37266

namespace OMA.P_mo_37266

lemma val_mix (p : Plane) (x y : Pt) (t : ℝ) :
    val p (mix x y t) = (1-t)*val p x+t*val p y := by
  unfold val mix
  dsimp
  ring

lemma transportY (f : Pt → ℝ) (p : Plane) (z : Pt) (k : ℝ)
    (hf : flatY f z k) (hp : touches f p (sy z k)) :
    val p z = f z ∧ val p (sy z (2*k)) = f (sy z (2*k)) := by
  have h₀ := hp.2 z
  have h₂ := hp.2 (sy z (2*k))
  have he : 2*val p (sy z k) = val p z + val p (sy z (2*k)) := by
    unfold val sy
    dsimp
    ring
  unfold flatY at hf
  rw [hp.1] at he
  constructor <;> linarith

lemma transportX (f : Pt → ℝ) (p : Plane) (z : Pt) (h : ℝ)
    (hf : flatX f z h) (hp : touches f p (sx z h)) :
    val p z = f z ∧ val p (sx z (2*h)) = f (sx z (2*h)) := by
  have h₀ := hp.2 z
  have h₂ := hp.2 (sx z (2*h))
  have he : 2*val p (sx z h) = val p z + val p (sx z (2*h)) := by
    unfold val sx
    dsimp
    ring
  unfold flatX at hf
  rw [hp.1] at he
  constructor <;> linarith

end OMA.P_mo_37266

open OMA.P_mo_37266

theorem OMA.solution : type_of% @OMA.S_mo_37266.main := by
  classical
  constructor
  · intro f s hs hsup hlo hsk x
    by_contra hn
    have nx : ¬ skeleton s x := fun hx => hn (hsk x hx)
    obtain ⟨p, hp, hep⟩ := Finset.exists_mem_eq_sup' hs (fun q => val q x)
    have hmax : ∀ q ∈ s, val q x ≤ val p x := by
      intro q hq
      rw [← hep]
      exact Finset.le_sup' (fun q => val q x) hq
    have hxlt : val p x < f x := lt_of_le_of_ne (hlo p hp x)
      (fun he => hn ⟨p, hp, he.symm⟩)
    obtain ⟨r, hr, hrlo⟩ := hsup x
    have hrx : val p x < val r x := hr ▸ hxlt
    let a : Pt := (2*x.1, 0)
    let b : Pt := (0, 2*x.2)
    have hab (u : Plane) : val u a + val u b = 2*val u x := by
      unfold val a b
      dsimp
      ring
    have hy : ∃ y : Pt, skeleton s y ∧ val p y < val r y := by
      by_cases ha : val p a < val r a
      · exact ⟨a, Or.inr (Or.inl rfl), ha⟩
      · refine ⟨b, Or.inl rfl, ?_⟩
        linarith [hab p, hab r]
    obtain ⟨y, hy, hry⟩ := hy
    obtain ⟨q, hq, heq⟩ := hsk y hy
    have hqy : val p y < val q y := by linarith [hrlo y]
    have hqp : q ≠ p := by
      rintro rfl
      exact (lt_irrefl _) hqy
    let u := s.erase p
    have hu : u.Nonempty := ⟨q, Finset.mem_erase.mpr ⟨hqp,hq⟩⟩
    let g : ℝ → ℝ := fun t => u.sup' hu (fun v => val v (mix x y t) - val p (mix x y t))
    have hg : Continuous g := by
      apply Continuous.finset_sup'_apply
      intro v hv
      simp only [val_mix]
      fun_prop
    have h0 : g 0 < 0 := by
      apply (Finset.sup'_lt_iff hu).2
      intro v hv
      have hv' := Finset.mem_erase.mp hv
      simp only [val_mix, sub_zero, one_mul, zero_mul, add_zero]
      apply sub_neg.mpr
      apply lt_of_le_of_ne (hmax v hv'.2)
      intro he
      exact nx (Or.inr (Or.inr ⟨v,hv'.2,p,hp,hv'.1,he⟩))
    have h1 : 0 < g 1 := by
      have leq : val q (mix x y 1) - val p (mix x y 1) ≤ g 1 :=
        Finset.le_sup' (fun v => val v (mix x y 1) - val p (mix x y 1)) (Finset.mem_erase.mpr ⟨hqp,hq⟩)
      simp only [val_mix, sub_self, zero_mul, one_mul, zero_add] at leq
      linarith
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      hg.continuousOn (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨h0.le,h1.le⟩)
    let z := mix x y t
    obtain ⟨v, hv, hev⟩ := Finset.exists_mem_eq_sup' hu (fun v => val v z - val p z)
    have hve : val v z = val p z := by
      change u.sup' hu (fun v => val v z - val p z) = 0 at hgt
      linarith
    have hv' := Finset.mem_erase.mp hv
    obtain ⟨w, hw, hew⟩ := hsk z (Or.inr (Or.inr ⟨v,hv'.2,p,hp,hv'.1,hve⟩))
    have hwle : val w z ≤ val p z := by
      by_cases hwp : w = p
      · simp [hwp]
      · have hh : val w z - val p z ≤ g t := Finset.le_sup' (fun v => val v z - val p z)
          (Finset.mem_erase.mpr ⟨hwp,hw⟩)
        linarith
    have pos₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hrx).le
    have pos₂ := mul_nonneg ht.1 (sub_pos.mpr hry).le
    have strict : val p z < val r z := by
      dsimp [z]
      rw [val_mix, val_mix]
      by_cases hz : t = 0
      · simp [hz, hrx]
      · have hh := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr hry)
        nlinarith
    linarith [hrlo z]
  · intro f x h k hh hk hfx hfy p hp
    have carry (q : Plane) (hq : touches f q (sy (sx x h) k)) :
        val q (sx x h) = f (sx x h) ∧ val q x = f x := by
      have h₁ := (transportY f q (sx x h) k hfy hq).1
      exact ⟨h₁,(transportX f q x h hfx ⟨h₁,hq.2⟩).1⟩
    have cp := carry p hp
    refine ⟨⟨cp.2,hp.2⟩, ?_⟩
    intro q hq
    have cq := carry q hq
    have e₀ : val p x = val q x := cp.2.trans cq.2.symm
    have e₁ : val p (sx x h) = val q (sx x h) := cp.1.trans cq.1.symm
    have e₂ : val p (sy (sx x h) k) = val q (sy (sx x h) k) := hp.1.trans hq.1.symm
    simp only [val, sx, sy] at e₀ e₁ e₂
    have ea : (p.a-q.a)*h = 0 := by nlinarith [e₁, e₀]
    have eb : (p.b-q.b)*k = 0 := by nlinarith [e₂, e₁]
    have epa : p.a = q.a := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_right hh.ne')
    have epb : p.b = q.b := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_right hk.ne')
    have epc : p.c = q.c := by simpa [epa, epb] using e₀
    cases p
    cases q
    simp_all
