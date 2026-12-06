import OMAStatements.S_oeis_a309161

open OMA.S_oeis_a309161

namespace OMA.P_oeis_a309161

lemma mutation {p q c : ℕ} (h : IsOrderedMarkoffTriple p q c) (hc : q < c) :
    ∃ d : ℕ, 0 < d ∧ d ≤ q ∧ c + d = 3*p*q ∧
      d^2 + p^2 + q^2 = 3*d*p*q := by
  obtain ⟨hp,hpq,hqc,he⟩ := h
  have hcp : c < 3*p*q := by
    by_contra! hn
    have hm := Nat.mul_le_mul_right c hn
    nlinarith
  let d := 3*p*q-c
  have hd : 0 < d := Nat.sub_pos_of_lt hcp
  have hs : c+d = 3*p*q := by dsimp [d]; omega
  have hm : c*d = p^2+q^2 := by nlinarith [congrArg (fun x : ℕ => x*c) hs]
  have hdq : d ≤ q := by
    by_contra! hn
    have hpp : p^2 ≤ q^2 := by gcongr
    have hprod : 3*q*q ≤ 3*p*q*q := by gcongr <;> omega
    have h1 : q*q+c*d > q*c+q*d := by
      have hh := Nat.mul_pos (Nat.sub_pos_of_lt hc) (Nat.sub_pos_of_lt hn)
      have hcs : c-q+q=c := Nat.sub_add_cancel hc.le
      have hds : d-q+q=d := Nat.sub_add_cancel hn.le
      nlinarith [congrArg (fun x : ℕ => x*(d-q)) hcs,
        congrArg (fun x : ℕ => x*c) hds,
        congrArg (fun x : ℕ => x*q) hds]
    nlinarith [congrArg (fun x : ℕ => x*q) hs]
  exact ⟨d,hd,hdq,hs,by nlinarith [congrArg (fun x : ℕ => x*d) hs]⟩

lemma equal_top {p q : ℕ} (h : IsOrderedMarkoffTriple p q q) : p = 1 ∧ q = 1 := by
  obtain ⟨hp,hpq,_,he⟩ := h
  have hpp : p^2 ≤ q^2 := by gcongr
  have hp1 : p = 1 := by
    by_contra! hn
    have hm : 6*q*q ≤ 3*p*q*q := by gcongr <;> omega
    nlinarith
  subst p
  norm_num at he
  constructor <;> nlinarith

lemma coprimes (c : ℕ) : ∀ p q, IsOrderedMarkoffTriple p q c →
    p.Coprime q ∧ p.Coprime c ∧ q.Coprime c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro p q h
    obtain ⟨hp,hpq,hqc,he⟩ := h
    rcases hqc.eq_or_lt with rfl | hlt
    · obtain ⟨rfl,rfl⟩ := equal_top ⟨hp,hpq,hqc,he⟩
      simp
    obtain ⟨d,hd,hdq,hs,hm⟩ := mutation ⟨hp,hpq,hqc,he⟩ hlt
    have H : p.Coprime q ∧ p.Coprime d ∧ q.Coprime d := by
      by_cases hdp : d ≤ p
      · obtain ⟨h1,h2,h3⟩ := ih q hlt d p ⟨hd,hdp,hpq,hm⟩
        exact ⟨h3,h1.symm,h2.symm⟩
      · obtain ⟨h1,h2,h3⟩ := ih q hlt p d ⟨hp,by omega,hdq,by linarith [hm]⟩
        exact ⟨h2,h1,h3.symm⟩
    refine ⟨H.1,?_,?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one] at *
      apply Nat.dvd_one.mp
      rw [← H.2.1]
      apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have hdiv : p.gcd c ∣ 3*p*q := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left p c) 3) q
      rw [← hs] at hdiv
      exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right p c)).mpr hdiv
    · rw [Nat.coprime_iff_gcd_eq_one] at *
      apply Nat.dvd_one.mp
      rw [← H.2.2]
      apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have hdiv : q.gcd c ∣ 3*p*q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left q c) _
      rw [← hs] at hdiv
      exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right q c)).mpr hdiv

lemma bounds {p q c : ℕ} (h : IsOrderedMarkoffTriple p q c) (hc : 1 < c) :
    p ≤ c/2 ∧ q ≤ c/2 := by
  have hlt : q < c := by
    rcases h.2.2.1.eq_or_lt with hq | hq
    · subst c
      have := equal_top h
      omega
    · exact hq
  obtain ⟨d,hd,hdq,hs,hm⟩ := mutation h hlt
  have hpq : 3*q ≤ 3*p*q := by gcongr; have := h.1; omega
  have hq : 2*q ≤ c := by omega
  exact ⟨by have := h.2.1; omega,by omega⟩

lemma cancel_zero {c : ℕ} {u : ℕ} (hu : u.Coprime c) {z : ZMod c}
    (h : z * (u : ZMod c) = 0) : z = 0 :=
  ((ZMod.isUnit_iff_coprime u c).2 hu).mul_left_eq_zero.mp h

lemma root {p q c : ℕ} (h : IsOrderedMarkoffTriple p q c) (hc : 1 < c) :
    ∃ t : ℕ, (1 ≤ t ∧ t ≤ c/2 ∧ c ∣ t^2+1) ∧
      ((t : ZMod c)*p = q ∨ (t : ZMod c)*q = p) := by
  haveI : NeZero c := ⟨by omega⟩
  haveI : Nontrivial (ZMod c) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨hpq,hpc,hqc⟩ := coprimes c p q h
  let r : ZMod c := (q : ZMod c) * (p : ZMod c)⁻¹
  have hr : r * p = q := by
    dsimp [r]
    rw [mul_assoc, mul_comm ((p : ZMod c)⁻¹), ZMod.coe_mul_inv_eq_one p hpc, mul_one]
  have he := congrArg (fun x : ℕ => (x : ZMod c)) h.2.2.2
  push_cast at he
  simp only [ZMod.natCast_self, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at he
  have hr2 : r^2+1 = 0 := by
    apply cancel_zero hpc
    apply cancel_zero hpc
    linear_combination he + (r*p+q)*hr
  have hneg : (-r)*q = p := by linear_combination r*hr - p*hr2
  have hr0 : r ≠ 0 := by intro hh; simp [hh] at hr2
  have rootval (s : ZMod c) (hs : s^2+1=0) (hs0 : s ≠ 0) (hb : s.val ≤ c/2) :
      1 ≤ s.val ∧ s.val ≤ c/2 ∧ c ∣ s.val^2+1 := by
    refine ⟨ZMod.val_pos.mpr hs0,hb, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    simpa using hs
  by_cases hb : r.val ≤ c/2
  · exact ⟨r.val,rootval r hr2 hr0 hb,Or.inl (by simpa using hr)⟩
  · haveI : NeZero r := ⟨hr0⟩
    have hv := ZMod.val_neg_of_ne_zero r
    have hlt := r.val_lt
    refine ⟨(-r).val,rootval (-r) (by simpa using hr2) (neg_ne_zero.mpr hr0) (by omega),
      Or.inr (by simpa using hneg)⟩

set_option maxHeartbeats 1000000 in
lemma inject {c p q P Q : ℕ} (hc : 1 < c)
    (hp : 0 < p) (hq : 0 < q) (hP : 0 < P) (hQ : 0 < Q)
    (hb : p ≤ c/2) (hb' : q ≤ c/2) (hB : P ≤ c/2) (hB' : Q ≤ c/2)
    (he : p^2+q^2+c^2=3*p*q*c) (hE : P^2+Q^2+c^2=3*P*Q*c)
    (hpq : p.Coprime q) (hPQ : P.Coprime Q)
    (hqc : q.Coprime c) (hPc : P.Coprime c)
    (t : ZMod c) (ht : t*p=q) (hT : t*P=Q) : p=P ∧ q=Q := by
  have hcross : (q : ZMod c)*P = Q*p := by linear_combination p*hT - P*ht
  let D : ℤ := (q : ℤ)*P-Q*p
  have hD : (c : ℤ) ∣ D := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd D c).mp
    push_cast [D]
    exact sub_eq_zero.mpr hcross
  obtain ⟨k,hk⟩ := hD
  have he' : (p : ℤ)^2+q^2+c^2=3*p*q*c := by exact_mod_cast he
  have hE' : (P : ℤ)^2+Q^2+c^2=3*P*Q*c := by exact_mod_cast hE
  let S : ℤ := (q : ℤ)*P+Q*p-3*c*p*P
  have hident : D*S = (c : ℤ)^2*((p : ℤ)^2-P^2) := by
    dsimp [D,S]
    linear_combination (P : ℤ)^2*he' - (p : ℤ)^2*hE'
  have hks : k*S = (c : ℤ)*((p : ℤ)^2-P^2) := by
    rw [hk] at hident
    apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by omega)
    linear_combination hident
  have hz := congrArg (fun z : ℤ => (z : ZMod c)) hks
  push_cast [S] at hz
  simp only [ZMod.natCast_self, mul_zero, zero_mul, sub_zero] at hz
  rw [← hcross, ← two_mul] at hz
  have hzk : (k : ZMod c)*2 = 0 := by
    apply cancel_zero hqc
    apply cancel_zero hPc
    linear_combination hz
  have hdiv : (c : ℤ) ∣ k*2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hzk)
  obtain ⟨j,hj⟩ := hdiv
  have hjD : 2*D = (c : ℤ)^2*j := by linear_combination 2*hk + (c : ℤ)*hj
  have hnn : (0 : ℤ) ≤ q*P := by positivity
  have hNN : (0 : ℤ) ≤ Q*p := by positivity
  have h1 : 4*((q : ℤ)*P) ≤ (c : ℤ)^2 := by
    have ha : (2 : ℤ)*q ≤ c := by omega
    have hb : (2 : ℤ)*P ≤ c := by omega
    nlinarith [mul_le_mul ha hb (by positivity) (by positivity)]
  have h2 : 4*((Q : ℤ)*p) ≤ (c : ℤ)^2 := by
    have ha : (2 : ℤ)*Q ≤ c := by omega
    have hb : (2 : ℤ)*p ≤ c := by omega
    nlinarith [mul_le_mul ha hb (by positivity) (by positivity)]
  have hj0 : j=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hmul := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (show 0 ≤ (c : ℤ)^2 by positivity)
      dsimp [D] at hjD
      nlinarith only [hjD,hmul,h1,h2,hnn,hNN,show (0 : ℤ) < c by omega]
    · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ (c : ℤ)^2 by positivity)
      dsimp [D] at hjD
      nlinarith only [hjD,hmul,h1,h2,hnn,hNN,show (0 : ℤ) < c by omega]
  have hdet : q*P=Q*p := by
    rw [hj0] at hjD
    dsimp [D] at hjD
    exact_mod_cast (show (q : ℤ)*P=Q*p by linarith)
  have hpd : p ∣ P := hpq.dvd_of_dvd_mul_left (show p ∣ q*P by rw [hdet]; exact dvd_mul_left p Q)
  have hPd : P ∣ p := hPQ.dvd_of_dvd_mul_left (show P ∣ Q*p by rw [← hdet]; exact dvd_mul_left P q)
  have hpp : p=P := Nat.dvd_antisymm hpd hPd
  subst P
  exact ⟨rfl,by nlinarith⟩

end OMA.P_oeis_a309161

open OMA.P_oeis_a309161

theorem OMA.solution : type_of% @OMA.S_oeis_a309161.main := by
  intro n hn hu p q P Q h h'
  obtain ⟨t,ht,huniq⟩ := hu
  have hc : 1 < m n := by omega
  obtain ⟨u,hu,hur⟩ := root h hc
  obtain ⟨v,hv,hvr⟩ := root h' hc
  obtain rfl := huniq u hu
  obtain rfl := huniq v hv
  obtain ⟨hpq,hpc,hqc⟩ := coprimes _ _ _ h
  obtain ⟨hPQ,hPc,hQc⟩ := coprimes _ _ _ h'
  obtain ⟨hp,hq⟩ := bounds h hc
  obtain ⟨hP,hQ⟩ := bounds h' hc
  have eq1 := h.2.2.2
  have eq2 := h'.2.2.2
  have eq1' : q^2+p^2+(m n)^2=3*q*p*(m n) := by linarith
  have eq2' : Q^2+P^2+(m n)^2=3*Q*P*(m n) := by linarith
  rcases hur with hr | hr <;> rcases hvr with hR | hR
  · exact inject hc h.1 (lt_of_lt_of_le h.1 h.2.1) h'.1 (lt_of_lt_of_le h'.1 h'.2.1)
      hp hq hP hQ eq1 eq2 hpq hPQ hqc hPc _ hr hR
  · obtain ⟨e1,e2⟩ := inject hc h.1 (lt_of_lt_of_le h.1 h.2.1) (lt_of_lt_of_le h'.1 h'.2.1) h'.1
      hp hq hQ hP eq1 eq2' hpq hPQ.symm hqc hQc _ hr hR
    have := h.2.1; have := h'.2.1; omega
  · obtain ⟨e1,e2⟩ := inject hc (lt_of_lt_of_le h.1 h.2.1) h.1 h'.1 (lt_of_lt_of_le h'.1 h'.2.1)
      hq hp hP hQ eq1' eq2 hpq.symm hPQ hpc hPc _ hr hR
    have := h.2.1; have := h'.2.1; omega
  · obtain ⟨e1,e2⟩ := inject hc (lt_of_lt_of_le h.1 h.2.1) h.1 (lt_of_lt_of_le h'.1 h'.2.1) h'.1
      hq hp hQ hP eq1' eq2' hpq.symm hPQ.symm hpc hQc _ hr hR
    exact ⟨e2,e1⟩
