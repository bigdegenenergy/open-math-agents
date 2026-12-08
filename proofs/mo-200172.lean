import OMAStatements.S_mo_200172

open OMA.S_mo_200172

theorem OMA.solution : type_of% @OMA.S_mo_200172.main := by
  intro s hs
  classical
  have ha : (a s)^2 + 3 * a s + 18 = 0 := by
    unfold a
    linear_combination (9 / 4 : ℂ) * hs
  have hm : a s ≠ 2 := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hp : a s ≠ -2 := by
    intro h
    rw [h] at ha
    norm_num at ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold F
    ring
  · rintro ⟨x,y,z,l,hn,hF,hx,hy,hz⟩
    have hz0 : z = 0 := by
      by_contra hz0
      have h : (l - 1) * z = 0 := by linear_combination -hz
      have hl : l = 1 := by
        have := (mul_eq_zero.mp h).resolve_right hz0
        exact sub_eq_zero.mp this
      subst l
      have hx0 : x = 0 := by linear_combination (-1/2 : ℂ) * hx - (1/2 : ℂ) * hy
      have hy0 : y = 0 := by linear_combination (1/2 : ℂ) * hx - (1/2 : ℂ) * hy
      subst x
      subst y
      simp [F] at hF
      exact hz0 hF
    subst z
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp at hx
      exact hn (by simp [hx])
    have hsq : y^2 + x^2 = 0 := by linear_combination y * hx - x * hy
    have h : (2 - a s) * x^4 = 0 := by
      unfold F at hF
      linear_combination hF - (y^2 - x^2 + a s*x^2) * hsq
    exact (mul_eq_zero.mp h).elim (fun h => hm (sub_eq_zero.mp h).symm)
      (fun h => (pow_ne_zero _ hx0) h)
  · intro x y z l hn hF hx hy hz
    have hz0 : z = 0 := by
      by_contra hz0
      have h : (l - 1) * z = 0 := by linear_combination -hz
      have hl : l = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz0)
      subst l
      have hx0 : x = 0 := by linear_combination (-1/2 : ℂ) * hx
      have hy0 : y = 0 := by linear_combination (-1/2 : ℂ) * hy
      subst x
      subst y
      simp [F] at hF
      exact hz0 hF
    subst z
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp [F] at hF
      exact hn (by simp [hF])
    refine ⟨rfl,hx0,?_⟩
    calc
      (y / x)^4 + a s * (y / x)^2 + 1 = F s x y 0 / x^4 := by
        unfold F
        field_simp
        <;> ring
      _ = 0 := by rw [hF, zero_div]
  · intro t ht
    unfold F
    linear_combination ht
  · obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq ((a s)^2 - 4) zero_lt_two
    have hd0 : d ≠ 0 := by
      intro h
      subst d
      have hh : (a s - 2) * (a s + 2) = 0 := by linear_combination -hd
      exact (mul_eq_zero.mp hh).elim (fun h => hm (sub_eq_zero.mp h))
        (fun h => hp (eq_neg_of_add_eq_zero_left h))
    let u := (-a s + d) / 2
    let v := (-a s - d) / 2
    have huv : u*v = 1 := by
      dsimp [u,v]
      linear_combination (-1/4 : ℂ) * hd
    have huvne : u ≠ v := by
      intro h
      dsimp [u,v] at h
      apply hd0
      linear_combination h
    have huvsum : u+v = -a s := by dsimp [u,v]; ring
    obtain ⟨p,hp'⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
    obtain ⟨q,hq'⟩ := IsAlgClosed.exists_pow_nat_eq v zero_lt_two
    have hp0 : p ≠ 0 := by
      intro h
      subst p
      rw [zero_pow (by norm_num)] at hp'
      rw [← hp', zero_mul] at huv
      norm_num at huv
    have hq0 : q ≠ 0 := by
      intro h
      subst q
      rw [zero_pow (by norm_num)] at hq'
      rw [← hq', mul_zero] at huv
      norm_num at huv
    have hset : {t : ℂ | t^4 + a s*t^2 + 1 = 0} = {p,-p,q,-q} := by
      ext t
      change (t^4 + a s*t^2 + 1 = 0) ↔ t ∈ ({p,-p,q,-q} : Set ℂ)
      have hf : t^4 + a s*t^2 + 1 = (t^2-u)*(t^2-v) := by
        linear_combination t^2 * huvsum - huv
      rw [hf, mul_eq_zero, ← hp', ← hq']
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have h1 : t^2-p^2 = (t-p)*(t+p) := by ring
      have h2 : t^2-q^2 = (t-q)*(t+q) := by ring
      rw [h1,h2,mul_eq_zero,mul_eq_zero]
      simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
      tauto
    have hne : ∀ (r w : ℂ), r^2 = u → w^2 = v → r ≠ w := by
      intro r w hr hw h
      subst w
      exact huvne (hr.symm.trans hw)
    have hpp : p ≠ -p := by
      intro h
      apply hp0
      linear_combination (1/2 : ℂ) * h
    have hqq : q ≠ -q := by
      intro h
      apply hq0
      linear_combination (1/2 : ℂ) * h
    have hpq : p ≠ q := hne p q hp' hq'
    have hpnq : p ≠ -q := hne p (-q) hp' (by simpa using hq')
    have hnpq : -p ≠ q := hne (-p) q (by simpa using hp') hq'
    have hnpnq : -p ≠ -q := hne (-p) (-q) (by simpa using hp') (by simpa using hq')
    rw [hset]
    rw [Set.ncard_insert_of_notMem (by simp [hpp,hpq,hpnq]),
      Set.ncard_insert_of_notMem (by simp [hnpq,hnpnq]), Set.ncard_pair hqq]
