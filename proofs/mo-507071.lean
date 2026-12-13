import OMAStatements.S_mo_507071

open OMA.S_mo_507071

namespace OMA.P_mo_507071

lemma coprime_power_injective {G : Type} [Group G] {u v : G} {b : ℕ}
    (hu : b.Coprime (orderOf u)) (hv : b.Coprime (orderOf v))
    (h : u ^ b = v ^ b) : u = v := by
  obtain ⟨i, hi⟩ := exists_pow_eq_self_of_coprime hu
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime hv
  rw [← h] at hj
  calc
    u = (u ^ b) ^ i := hi.symm
    _ = (v ^ b) ^ i := by rw [h]
    _ = ((((u ^ b) ^ j) ^ b) ^ i) := by rw [hj]
    _ = ((((u ^ b) ^ i) ^ b) ^ j) := by
      simp only [← pow_mul]
      congr 1
      ac_rfl
    _ = v := by rw [hi, hj]

lemma projection {G : Type} [Group G] {p : ℕ} (hp : p.Prime) {x u v : G}
    (h : IsPPartDecomp p x u v) :
    (orderOf x / p ^ (orderOf x).factorization p).Coprime (orderOf u) ∧
      x ^ (orderOf x / p ^ (orderOf x).factorization p) =
        u ^ (orderOf x / p ^ (orderOf x).factorization p) := by
  obtain ⟨he, hc, ⟨k, hk⟩, hv⟩ := h
  have ho : orderOf x = p ^ k * orderOf v := by
    rw [he, Commute.orderOf_mul_eq_mul_orderOf_of_coprime (show Commute u v from hc), hk]
    simpa [hk] using hv.symm.pow_left k
  have hb : orderOf x / p ^ (orderOf x).factorization p = orderOf v := by
    rw [ho]
    exact Nat.ordCompl_pow_mul_of_not_dvd k hp (hp.coprime_iff_not_dvd.mp hv.symm)
  rw [hb]
  refine ⟨by simpa [hk] using hv.pow_right k, ?_⟩
  rw [he, (show Commute u v from hc).mul_pow, pow_orderOf_eq_one, mul_one]

lemma decomposition {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime) (x : G) :
    ∃! pair : G × G, IsPPartDecomp p x pair.1 pair.2 := by
  let k := (orderOf x).factorization p
  let a := p ^ k
  let b := orderOf x / a
  have hab : a * b = orderOf x := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hb : b.Coprime p := (Nat.coprime_ordCompl hp (orderOf_pos x).ne').symm
  have hac : a.Coprime b := hb.symm.pow_left k
  have hsum : (b + a).Coprime (orderOf x) := by
    rw [← hab, Nat.coprime_mul_iff_right]
    exact ⟨Nat.coprime_add_self_left.mpr hac.symm, Nat.coprime_self_add_left.mpr hac⟩
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hsum
  let u := (x ^ b) ^ m
  let v := (x ^ a) ^ m
  have hu : orderOf u ∣ a := by
    apply orderOf_dvd_of_pow_eq_one
    change ((x ^ b) ^ m) ^ a = 1
    rw [pow_right_comm (x ^ b) m a, ← pow_mul x, Nat.mul_comm b a, hab,
      pow_orderOf_eq_one, one_pow]
  have hv : orderOf v ∣ b := by
    apply orderOf_dvd_of_pow_eq_one
    change ((x ^ a) ^ m) ^ b = 1
    rw [pow_right_comm (x ^ a) m b, ← pow_mul x, hab, pow_orderOf_eq_one, one_pow]
  have hc := Commute.pow_pow_self x b a
  have hd : IsPPartDecomp p x u v := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hu
    refine ⟨?_, (hc.pow_pow m m).eq, ⟨j, hj⟩, hb.of_dvd_left hv⟩
    change x = (x ^ b) ^ m * (x ^ a) ^ m
    rw [← hc.mul_pow, ← pow_add]
    exact hm.symm
  refine ⟨(u, v), hd, ?_⟩
  rintro ⟨u', v'⟩ hd'
  change IsPPartDecomp p x u' v' at hd'
  obtain ⟨hp₁, he₁⟩ := projection hp hd
  obtain ⟨hp₂, he₂⟩ := projection hp hd'
  have he : u' = u := coprime_power_injective hp₂ hp₁ (he₂.symm.trans he₁)
  have hv' : v' = v := mul_left_cancel (show u * v' = u * v from
    calc
      u * v' = u' * v' := by rw [he]
      _ = x := hd'.1.symm
      _ = u * v := hd.1)
  exact Prod.ext he hv'

end OMA.P_mo_507071

theorem OMA.solution : type_of% @OMA.S_mo_507071.main := by
  intro G _ _ p hp
  refine ⟨OMA.P_mo_507071.decomposition hp, ?_⟩
  intro g x u v h
  obtain ⟨he, hc, ho, hv⟩ := h
  let f := MulAut.conj g
  change IsPPartDecomp p (f x) (f u) (f v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_mul, he]
  · rw [← map_mul, ← map_mul, hc]
  · rwa [MulEquiv.orderOf_eq]
  · rwa [MulEquiv.orderOf_eq]
