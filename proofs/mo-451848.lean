import OMAStatements.S_mo_451848
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

open OMA.S_mo_451848

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_451848.main := by
  constructor
  · intro R z o add mul neg ha _ hz hn hm hc ho hd S F A p fo fa fn fm pf pz pa pn pm po pp T I O q s hs hi
    letI : Add R := ⟨add⟩
    letI : Mul R := ⟨mul⟩
    letI : Neg R := ⟨neg⟩
    letI : Zero R := ⟨z⟩
    letI : One R := ⟨o⟩
    letI : CommRing R := CommRing.ofMinimalAxioms ha hz hn hm hc ho hd
    have fz : A 0 := pf _ pz
    have iz : I s 0 := ⟨0, fun _ => 0, by simp, rfl⟩
    have os (a b : R) (h : A a) (k : I s b) : O s (a + b) := ⟨a, b, h, k, rfl⟩
    have qs (a b : R) (h : p a) (k : I s b) : q s (a + b) := ⟨a, b, h, k, rfl⟩
    have ofa (a : R) (h : A a) : O s a := by simpa using os a 0 h iz
    have oib (b : R) (h : I s b) : O s b := by simpa using os 0 b fz h
    have qpa (a : R) (h : p a) : q s a := by simpa using qs a 0 h iz
    have qib (b : R) (h : I s b) : q s b := by simpa using qs 0 b pz h
    have qo (a : R) (h : q s a) : O s a := by
      obtain ⟨a, b, h, k, rfl⟩ := h
      exact os a b (pf a h) k
    have congrS (n : ℕ) (f g : ℕ → R) (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change S n f + f n = S n g + g n
        rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    have append (x y : R) (hx : I s x) (hy : T s y) : I s (x + y) := by
      obtain ⟨n, t, ht, rfl⟩ := hx
      let u : ℕ → R := fun i => if i < n then t i else y
      refine ⟨n + 1, u, ?_, ?_⟩
      · intro i h
        by_cases hi : i < n
        · simpa [u, hi] using ht i hi
        · simpa [u, hi] using hy
      · change S n t + y = S n u + u n
        rw [congrS n t u (fun i hi => by simp [u, hi])]
        simp [u]
    have fold (B : R → Prop) (hadd : ∀ x y, B x → B y → B (x + y))
        (hb : B 0) (ht : ∀ x, T s x → B x) (x : R) (hx : I s x) : B x := by
      obtain ⟨n, t, h, rfl⟩ := hx
      induction n with
      | zero => exact hb
      | succ n ih => exact hadd (S n t) (t n) (ih (fun i hi => h i (by omega))) (ht _ (h n (by omega)))
    have ia (x y : R) (hx : I s x) (hy : I s y) : I s (x + y) := by
      obtain ⟨n, t, ht, rfl⟩ := hy
      induction n with
      | zero =>
        change I s (x + 0)
        simpa using hx
      | succ n ih =>
        change I s (x + (S n t + t n))
        rw [← add_assoc]
        exact append _ _ (ih (fun i hi => ht i (by omega))) (ht n (by omega))
    have im (x y : R) (hy : I s y) : I s (x * y) := by
      refine fold (fun y => I s (x * y)) (fun a b h k => ?_) (by simpa using iz) ?_ y hy
      · rw [mul_add]
        exact ia _ _ h k
      · rintro _ ⟨f, e, hf, rfl⟩
        change I s (x * (F s f * e))
        have h : T s (x * (F s f * e)) := by
          refine ⟨f, x * e, hf, ?_⟩
          change x * (F s f * e) = F s f * (x * e)
          ring
        simpa using append 0 _ iz h
    have ine (x : R) (h : I s x) : I s (-x) := by simpa using im (-1) x h
    have mix (a b c d : R) (hb : I s b) (hd : I s d) :
        I s ((a + b) * (c + d) - a * c) := by
      have h : (a + b) * (c + d) - a * c = a * d + (c + d) * b := by ring
      rw [h]
      exact ia _ _ (im _ _ hd) (im _ _ hb)
    have shift (a b : R) (ha : A a) (hb : I s b) : q s (a + b) ↔ p a := by
      refine ⟨?_, fun h => qs a b h hb⟩
      rintro ⟨c, d, hc, hd, he⟩
      change a + b = c + d at he
      have h : a + -c = d + -b := by linear_combination he
      have hd' : I s (a + -c) := h.symm ▸ ia _ _ hd (ine _ hb)
      have hh := hi _ (fa _ _ ha (fn _ (pf _ hc))) hd'
      have h' : p ((a + -c) + c) := pa _ _ hh hc
      simpa using h' 
    have contract (a : R) (h : A a) : q s a ↔ p a := by simpa using shift a 0 h iz
    have contraction (P : R → Prop)
        (PA : ∀ x y, P x → P y → P (x + y)) (PN : ∀ x, P x → P (-x))
        (PM : ∀ x y, P y → P (x * y)) (_ : ∀ x y, P (x * y) → P x ∨ P y)
        (PC : ∀ a, A a → (P a ↔ p a)) (x : R) : (P x ∧ O s x) ↔ q s x := by
      have PI (x : R) (h : I s x) : P x := by
        refine fold P PA ((PC _ fz).2 pz) ?_ x h
        rintro _ ⟨f,e,hf,rfl⟩
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        have hp := hf n (by omega)
        have h := PM (e * F n f) _ ((PC _ (pf _ hp)).2 hp)
        convert h using 1
        change (F n f * f n) * e = _
        ring
      constructor
      · rintro ⟨h,⟨a,b,ha,hb,rfl⟩⟩
        have h' : P ((a + b) + -b) := PA _ _ h (PN _ (PI _ hb))
        exact qs _ _ ((PC _ ha).1 (by simpa using h')) hb
      · rintro ⟨a,b,ha,hb,rfl⟩
        exact ⟨PA _ _ ((PC _ (pf _ ha)).2 ha) (PI _ hb), os _ _ (pf _ ha) hb⟩
    refine ⟨⟨⟨ofa _ fo, ?_, ?_, ?_, ofa, oib⟩, ⟨qo, qpa _ pz, ?_, ?_, ?_, contract, ?_, ?_⟩, ?_⟩, ⟨?_, contraction⟩, ?_⟩
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      change O s ((a + b) + (c + d))
      rw [show (a+b)+(c+d) = (a+c)+(b+d) by abel]
      exact os _ _ (fa _ _ ha hc) (ia _ _ hb hd)
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      change O s (-(a + b))
      rw [neg_add]
      exact os _ _ (fn _ ha) (ine _ hb)
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      refine ⟨a*c, (a+b)*(c+d)-a*c, fm _ _ ha hc, mix a b c d hb hd, ?_⟩
      change (a+b)*(c+d) = a*c + ((a+b)*(c+d)-a*c)
      abel
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      change q s ((a + b) + (c + d))
      rw [show (a+b)+(c+d) = (a+c)+(b+d) by abel]
      exact qs _ _ (pa _ _ ha hc) (ia _ _ hb hd)
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      change q s (-(a + b))
      rw [neg_add]
      exact qs _ _ (pn _ ha) (ine _ hb)
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      refine ⟨a*c, (a+b)*(c+d)-a*c, pm _ _ ha hc, mix a b c d hb hd, ?_⟩
      change (a+b)*(c+d) = a*c + ((a+b)*(c+d)-a*c)
      abel
    · exact fun h => po ((contract _ fo).1 h)
    · rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩ h
      have e : (a+b)*(c+d) = a*c + ((a+b)*(c+d)-a*c) := by abel
      change q s ((a + b) * (c + d)) at h
      rw [e] at h
      exact (pp _ _ ha hc ((shift _ _ (fm _ _ ha hc) (mix a b c d hb hd)).1 h)).imp
        (fun k => qs _ _ k hb) (fun k => qs _ _ k hd)
    · rintro H _ ⟨a,b,ha,hb,rfl⟩ h
      obtain ⟨c,d,hc,hd,he⟩ := H a ha (fun k => h (qs _ _ k hb))
      refine ⟨c, d + -(b*c), ofa _ hc, qs _ _ hd (ine _ (by rw [mul_comm]; exact im _ _ hb)), ?_⟩
      change a * c + d = 1 at he
      change (a + b) * c + (d + -(b*c)) = 1
      linear_combination he
    · intro Q QO QA QN QM QP QC
      have QI (x : R) (h : I s x) : Q x := by
        refine fold Q QA ((QC _ fz).2 pz) ?_ x h
        rintro t ⟨f,e,hf,rfl⟩
        have hT : T s (F s f * e) := ⟨f, e, hf, rfl⟩
        have ht : I s (F s f * e) := by simpa using append 0 _ iz hT
        have htO := oib _ ht
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        let t := F n.succ f * e
        have hp := hf n (by omega)
        have hQ := (QC _ (pf _ hp)).2 hp
        have hk : Q ((F n f * e * t) * f n) := QM _ _ (oib _ (im (F n f * e) _ ht)) hQ
        have he : (F n f * e * t) * f n = t * t := by
          change (F n f * e * ((F n f * f n) * e)) * f n =
            ((F n f * f n) * e) * ((F n f * f n) * e)
          ring
        rw [he] at hk
        exact (QP t t htO htO hk).elim id id
      intro x
      constructor
      · intro h
        obtain ⟨a,b,ha,hb,rfl⟩ := QO _ h
        have h' : Q ((a + b) + -b) := QA _ _ h (QN _ (QI _ hb))
        exact qs _ _ ((QC _ ha).1 (by simpa using h')) hb
      · rintro ⟨a,b,ha,hb,rfl⟩
        exact QA _ _ ((QC _ (pf _ ha)).2 ha) (QI _ hb)
    · intro M mz ma sm hzz hz ha hadd hmul tors
      refine ⟨?_, fun r hr => hz r (qo _ hr), ?_, ?_, ?_⟩
      · intro m
        refine ⟨fun h => ⟨fun r hr => h _ (qpa _ hr), fun r hr => h _ (qib _ hr)⟩, ?_⟩
        rintro ⟨h,k⟩ _ ⟨a,b,ha,hb,rfl⟩
        rw [hadd _ _ _ (ofa _ (pf _ ha)) (oib _ hb), h _ ha, k _ hb, hzz]
      · intro m n hm hn r hr
        rw [ha _ _ _ (qo _ hr), hm _ hr, hn _ hr, hzz]
      · intro r m hr hm a ha
        rw [← hmul _ _ _ (qo _ ha) hr, hc a r, hmul _ _ _ hr (qo _ ha), hm _ ha, hz _ hr]
      · intro P1 P2 h1 n1 m1 p1 c1 h2 n2 m2 p2 c2 m
        have h (r : R) := (contraction P1 h1 n1 m1 p1 c1 r).trans
          (contraction P2 h2 n2 m2 p2 c2 r).symm
        exact ⟨fun hm r hr => hm r ((h r).2 hr), fun hm r hr => hm r ((h r).1 hr)⟩
  · intro p hp P1 P2 O q I
    have hnp : ¬ (p : ℤ) ∣ 1 := by
      intro h
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h))
    have hne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨⟨(0,1), dvd_zero _, hnp⟩, ⟨(1,0), ?_, ?_⟩, ?_⟩
    · intro r h
      simpa using And.intro h (dvd_zero (p : ℤ))
    · intro h
      exact hnp (by simpa using (h (1,0) (dvd_zero _)).1)
    · intro s hs
      let d : ℤ := ↑(p ^ s : ℕ)
      have hdn : d ≠ 0 := by
        simpa only [d, Nat.cast_pow] using pow_ne_zero s hne
      have hpd : (p : ℤ) ∣ d := by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        change (p : ℤ) ∣ ↑(p ^ (n+1) : ℕ)
        rw [Nat.cast_pow, pow_succ']
        exact dvd_mul_right _ _
      have hd : O s (d,0) := by change d ∣ d - 0; simp
      have hnd : ¬ I s (d,0) := by
        rintro ⟨⟨a,b⟩, ho, he⟩
        change d ∣ a - b at ho
        change (d, (0 : ℤ)) = ((p : ℤ) * a, (p : ℤ) * b) at he
        have hb : b = 0 := ((mul_eq_zero.mp (congrArg Prod.snd he).symm).resolve_left hne)
        subst b
        obtain ⟨k,hk⟩ := ho
        change a - 0 = d * k at hk
        rw [sub_zero] at hk
        have h : d = d * ((p : ℤ) * k) := by
          calc
            d = (p : ℤ) * a := congrArg Prod.fst he
            _ = _ := by rw [hk]; ring
        exact hnp ⟨k, mul_left_cancel₀ hdn ((mul_one d).trans h)⟩
      refine ⟨?_, ?_, hd, hnd, ?_, ?_, ?_⟩
      · intro r
        exact ⟨fun ⟨h,k⟩ => ⟨k,h,(dvd_sub_right h).mp (hpd.trans k)⟩, fun ⟨k,h,_⟩ => ⟨h,k⟩⟩
      · intro r
        exact ⟨fun ⟨h,k⟩ => ⟨k,(dvd_sub_left h).mp (hpd.trans k),h⟩, fun ⟨k,_,h⟩ => ⟨h,k⟩⟩
      · rintro ⟨a,b⟩ ⟨_,⟨k,hk⟩,_⟩
        change a = (p : ℤ) * k at hk
        refine ⟨(k*d,0), ?_, ?_⟩
        · change d ∣ k*d - 0
          simpa [mul_comm] using dvd_mul_right d k
        · change (a*d, b*0) = ((p : ℤ)*(k*d), (p : ℤ)*0)
          rw [hk, mul_assoc, mul_zero, mul_zero]
      · change d ∣ (1 : ℤ) - 1
        simp
      · intro h
        have he := h (d,0) ⟨hd,hpd,dvd_zero _⟩
        exact hnd (by simpa using he)
