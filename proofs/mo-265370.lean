import OMAStatements.S_mo_265370

open OMA.S_mo_265370

namespace OMA.P_mo_265370

lemma allowed_iff (n r mask : ℕ) :
    allowed n r mask = true ↔ (board n mask).rank ≤ r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold allowed
  simp only [decide_eq_true_eq]
  have hcard :
      (Finset.univ.image (board n mask).mulVec).card = 2 ^ (board n mask).rank := by
    have hset :
        ((Finset.univ.image (board n mask).mulVec : Finset (Fin n → ZMod 2)) :
          Set (Fin n → ZMod 2)) =
        (LinearMap.range (board n mask).mulVecLin : Set (Fin n → ZMod 2)) := by
      ext v
      simp
    have h1 : (Finset.univ.image (board n mask).mulVec).card =
        Nat.card (LinearMap.range (board n mask).mulVecLin) := by
      rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]
      rfl
    rw [h1, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card,
      ZMod.card, Matrix.rank]
  rw [hcard]
  exact Nat.pow_le_pow_iff_right (by norm_num)

lemma labels_length (n r k : ℕ) : (labels n r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [labels, ih]

lemma mex_not_mem (s : Finset ℕ) : mex s ∉ s :=
  Nat.find_spec (Infinite.exists_notMem_finset s)

lemma mem_of_lt_mex {s : Finset ℕ} {v : ℕ} (hv : v < mex s) : v ∈ s := by
  by_contra h
  exact Nat.find_min (Infinite.exists_notMem_finset s) hv h

lemma two_pow_add_eq_xor {k x : ℕ} (hx : x < 2 ^ k) : 2 ^ k + x = 2 ^ k ^^^ x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i k with hik | rfl | hki
  · have hdiv : (2 ^ k + x) / 2 ^ i = 2 ^ (k - i) + x / 2 ^ i := by
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hik)]
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := heven
    have hne : k ≠ i := Nat.ne_of_gt hik
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hm, hne, decide_false,
      Bool.false_xor, Nat.one_and_eq_mod_two]
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  · have hdiv : (2 ^ i + x) / 2 ^ i = 1 := by
      rw [show 2 ^ i + x = 2 ^ i * 1 + x by omega, Nat.mul_add_div (Nat.two_pow_pos i),
        Nat.div_eq_of_lt hx]
    have h1 : (2 ^ i + x).testBit i = true := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [h1, Nat.testBit_eq_false_of_lt hx]
    simp
  · have hlt : 2 ^ k + x < 2 ^ i := by
      have hle : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hki
      rw [Nat.pow_succ] at hle
      omega
    have hlt' : x < 2 ^ i := by omega
    rw [Nat.testBit_eq_false_of_lt hlt, Nat.testBit_eq_false_of_lt hlt']
    simp [Nat.ne_of_lt hki]

lemma xor_lt_xor_or {a b v : ℕ} (h : v < a ^^^ b) : v ^^^ b < a ∨ v ^^^ a < b := by
  have hne : (a ^^^ b) ^^^ v ≠ 0 := by
    intro h0
    have : a ^^^ b = v := by
      have := congrArg (· ^^^ v) h0
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
    omega
  obtain ⟨i, hi, hhi⟩ := Nat.exists_most_significant_bit hne
  have hv_ab : v.testBit i = false ∧ (a ^^^ b).testBit i = true := by
    have hhi' : ∀ j, i < j → v.testBit j = (a ^^^ b).testBit j := by
      intro j hj
      have := hhi j hj
      rw [Nat.testBit_xor] at this
      cases hvj : v.testBit j <;> cases habj : (a ^^^ b).testBit j <;> simp_all
    rw [Nat.testBit_xor] at hi
    cases hv : v.testBit i <;> cases hab : (a ^^^ b).testBit i
    · simp [hv, hab] at hi
    · exact ⟨rfl, rfl⟩
    · exfalso
      have := Nat.lt_of_testBit i hab hv (fun j hj => (hhi' j hj).symm)
      omega
    · simp [hv, hab] at hi
  have hab := hv_ab.2
  rw [Nat.testBit_xor] at hab
  cases ha : a.testBit i <;> cases hb : b.testBit i
  · simp [ha, hb] at hab
  · right
    apply Nat.lt_of_testBit i
    · simp [Nat.testBit_xor, hv_ab.1, ha]
    · exact hb
    · intro j hj
      have := hhi j hj
      simp only [Nat.testBit_xor] at this ⊢
      cases hvj : v.testBit j <;> cases haj : a.testBit j <;> cases hbj : b.testBit j <;> simp_all
  · left
    apply Nat.lt_of_testBit i
    · simp [Nat.testBit_xor, hv_ab.1, hb]
    · exact ha
    · intro j hj
      have := hhi j hj
      simp only [Nat.testBit_xor] at this ⊢
      cases hvj : v.testBit j <;> cases haj : a.testBit j <;> cases hbj : b.testBit j <;> simp_all
  · simp [ha, hb] at hab

lemma xorValue_xor (l : List ℕ) {x y : ℕ} (hx : x < 2 ^ l.length) (hy : y < 2 ^ l.length) :
    xorValue l (x ^^^ y) = xorValue l x ^^^ xorValue l y := by
  induction l generalizing x y with
  | nil =>
    simp only [List.length_nil, pow_zero] at hx hy
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    simp [xorValue]
  | cons a tail ih =>
    simp only [List.length_cons, pow_succ] at hx hy
    by_cases hxm : x < 2 ^ tail.length <;> by_cases hym : y < 2 ^ tail.length
    · have hxy : x ^^^ y < 2 ^ tail.length := Nat.xor_lt_two_pow hxm hym
      simp only [xorValue, hxm, hym, hxy, ↓reduceIte]
      exact ih hxm hym
    · set y' := y - 2 ^ tail.length
      have hy' : y' < 2 ^ tail.length := by omega
      have hy_eq : y = 2 ^ tail.length ^^^ y' := by
        rw [← two_pow_add_eq_xor hy']; omega
      have hxy_lt : x ^^^ y' < 2 ^ tail.length := Nat.xor_lt_two_pow hxm hy'
      have hxy_eq : x ^^^ y = 2 ^ tail.length + (x ^^^ y') := by
        rw [two_pow_add_eq_xor hxy_lt, hy_eq]
        rw [Nat.xor_comm x (2 ^ tail.length ^^^ y'), Nat.xor_assoc, Nat.xor_comm y' x]
      have hxy_ge : ¬ (x ^^^ y < 2 ^ tail.length) := by omega
      simp only [xorValue, hxm, hym, hxy_ge, ↓reduceIte]
      rw [hxy_eq, Nat.add_sub_cancel_left]
      change a ^^^ xorValue tail (x ^^^ y') = xorValue tail x ^^^ (a ^^^ xorValue tail y')
      rw [ih hxm hy']
      rw [Nat.xor_comm (xorValue tail x) (a ^^^ xorValue tail y'), Nat.xor_assoc,
        Nat.xor_comm (xorValue tail y') (xorValue tail x)]
    · set x' := x - 2 ^ tail.length
      have hx' : x' < 2 ^ tail.length := by omega
      have hx_eq : x = 2 ^ tail.length ^^^ x' := by
        rw [← two_pow_add_eq_xor hx']; omega
      have hxy_lt : x' ^^^ y < 2 ^ tail.length := Nat.xor_lt_two_pow hx' hym
      have hxy_eq : x ^^^ y = 2 ^ tail.length + (x' ^^^ y) := by
        rw [two_pow_add_eq_xor hxy_lt, hx_eq, Nat.xor_assoc]
      have hxy_ge : ¬ (x ^^^ y < 2 ^ tail.length) := by omega
      simp only [xorValue, hxm, hym, hxy_ge, ↓reduceIte]
      rw [hxy_eq, Nat.add_sub_cancel_left]
      change a ^^^ xorValue tail (x' ^^^ y) = (a ^^^ xorValue tail x') ^^^ xorValue tail y
      rw [ih hx' hym, Nat.xor_assoc]
    · set x' := x - 2 ^ tail.length
      set y' := y - 2 ^ tail.length
      have hx' : x' < 2 ^ tail.length := by omega
      have hy' : y' < 2 ^ tail.length := by omega
      have hx_eq : x = 2 ^ tail.length ^^^ x' := by
        rw [← two_pow_add_eq_xor hx']; omega
      have hy_eq : y = 2 ^ tail.length ^^^ y' := by
        rw [← two_pow_add_eq_xor hy']; omega
      have hxy_eq : x ^^^ y = x' ^^^ y' := by
        rw [hx_eq, hy_eq, Nat.xor_assoc, ← Nat.xor_assoc x' (2 ^ tail.length) y',
          Nat.xor_comm x' (2 ^ tail.length), Nat.xor_assoc,
          ← Nat.xor_assoc (2 ^ tail.length) (2 ^ tail.length),
          Nat.xor_self, Nat.zero_xor]
      have hxy_lt : x ^^^ y < 2 ^ tail.length := by
        rw [hxy_eq]; exact Nat.xor_lt_two_pow hx' hy'
      simp only [xorValue, hxm, hym, hxy_lt, ↓reduceIte]
      rw [hxy_eq]
      change xorValue tail (x' ^^^ y') = (a ^^^ xorValue tail x') ^^^ (a ^^^ xorValue tail y')
      rw [ih hx' hy']
      rw [Nat.xor_assoc, ← Nat.xor_assoc (xorValue tail x') a (xorValue tail y'),
        Nat.xor_comm (xorValue tail x') a, Nat.xor_assoc, ← Nat.xor_assoc a a,
        Nat.xor_self, Nat.zero_xor]

lemma isGrundy_labels (n r k : ℕ) :
    ∀ x < 2 ^ k,
      (∀ y < x, allowed n r (x ^^^ y) = true →
        xorValue (labels n r k) y ≠ xorValue (labels n r k) x) ∧
      (∀ v < xorValue (labels n r k) x,
        ∃ y < x, allowed n r (x ^^^ y) = true ∧ xorValue (labels n r k) y = v) := by
  induction k with
  | zero =>
    intro x hx
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [labels, xorValue]
  | succ k ih =>
    intro x hx
    set prev := labels n r k
    set targets := (Finset.range (2 ^ k)).filter (fun y => allowed n r (2 ^ k ^^^ y))
    set a := mex (targets.image (xorValue prev))
    have hlen : prev.length = k := labels_length n r k
    have hlab : labels n r (k + 1) = a :: prev := rfl
    rw [hlab]
    by_cases hxk : x < 2 ^ k
    · constructor
      · intro y hy hall
        have hyk : y < 2 ^ k := by omega
        simp only [xorValue, hlen, hxk, hyk, ↓reduceIte]
        exact (ih x hxk).1 y hy hall
      · intro v hv
        simp only [xorValue, hlen, hxk, ↓reduceIte] at hv
        obtain ⟨y, hyx, hall, hval⟩ := (ih x hxk).2 v hv
        have hyk : y < 2 ^ k := by omega
        refine ⟨y, hyx, hall, ?_⟩
        simp only [xorValue, hlen, hyk, ↓reduceIte]
        exact hval
    · set x' := x - 2 ^ k
      have hx' : x' < 2 ^ k := by rw [pow_succ] at hx; omega
      have hx_eq : x = 2 ^ k ^^^ x' := by rw [← two_pow_add_eq_xor hx']; omega
      have hgx : xorValue (a :: prev) x = a ^^^ xorValue prev x' := by
        simp only [xorValue, hlen, hxk, ↓reduceIte]
        rfl
      constructor
      · intro y hy hall
        rw [hgx]
        by_cases hyk : y < 2 ^ k
        · simp only [xorValue, hlen, hyk, ↓reduceIte]
          intro heq
          have hz_lt : x' ^^^ y < 2 ^ k := Nat.xor_lt_two_pow hx' hyk
          have hxy : x ^^^ y = 2 ^ k ^^^ (x' ^^^ y) := by
            rw [hx_eq, Nat.xor_assoc]
          have hz_mem : x' ^^^ y ∈ targets := by
            simp only [targets, Finset.mem_filter, Finset.mem_range]
            exact ⟨hz_lt, hxy ▸ hall⟩
          have hval : xorValue prev (x' ^^^ y) = a := by
            rw [xorValue_xor prev (by rwa [hlen]) (by rwa [hlen]), heq]
            rw [Nat.xor_comm (xorValue prev x') (a ^^^ xorValue prev x'),
              Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          have ha_mem : a ∈ targets.image (xorValue prev) :=
            Finset.mem_image.mpr ⟨x' ^^^ y, hz_mem, hval⟩
          exact mex_not_mem _ ha_mem
        · set y' := y - 2 ^ k
          have hy' : y' < x' := by omega
          have hy'_lt : y' < 2 ^ k := by omega
          have hy_eq : y = 2 ^ k ^^^ y' := by rw [← two_pow_add_eq_xor hy'_lt]; omega
          have hxy : x ^^^ y = x' ^^^ y' := by
            rw [hx_eq, hy_eq, Nat.xor_assoc, ← Nat.xor_assoc x' (2 ^ k) y',
              Nat.xor_comm x' (2 ^ k), Nat.xor_assoc, ← Nat.xor_assoc (2 ^ k) (2 ^ k),
              Nat.xor_self, Nat.zero_xor]
          simp only [xorValue, hlen, hyk, ↓reduceIte]
          intro heq
          change a ^^^ xorValue prev y' = a ^^^ xorValue prev x' at heq
          have heq' : xorValue prev y' = xorValue prev x' := by
            have := congrArg (a ^^^ ·) heq
            simpa [Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
          exact (ih x' hx').1 y' hy' (hxy ▸ hall) heq'
      · intro v hv
        rw [hgx] at hv
        rcases xor_lt_xor_or hv with hva | hvb
        · have hmem : v ^^^ xorValue prev x' ∈ targets.image (xorValue prev) :=
            mem_of_lt_mex hva
          obtain ⟨z, hz_mem, hz_val⟩ := Finset.mem_image.mp hmem
          simp only [targets, Finset.mem_filter, Finset.mem_range] at hz_mem
          obtain ⟨hz_lt, hz_all⟩ := hz_mem
          refine ⟨x' ^^^ z, ?_, ?_, ?_⟩
          · have : x' ^^^ z < 2 ^ k := Nat.xor_lt_two_pow hx' hz_lt
            omega
          · have hxy : x ^^^ (x' ^^^ z) = 2 ^ k ^^^ z := by
              rw [hx_eq, Nat.xor_assoc, ← Nat.xor_assoc x' x' z, Nat.xor_self, Nat.zero_xor]
            rw [hxy]
            exact hz_all
          · have hyk : x' ^^^ z < 2 ^ k := Nat.xor_lt_two_pow hx' hz_lt
            simp only [xorValue, hlen, hyk, ↓reduceIte]
            rw [xorValue_xor prev (by rwa [hlen]) (by rwa [hlen]), hz_val]
            rw [Nat.xor_comm (xorValue prev x') (v ^^^ xorValue prev x'),
              Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        · obtain ⟨y', hy'x', hy'_all, hy'_val⟩ := (ih x' hx').2 (v ^^^ a) hvb
          have hy'_lt : y' < 2 ^ k := by omega
          refine ⟨2 ^ k + y', ?_, ?_, ?_⟩
          · omega
          · have hxy : x ^^^ (2 ^ k + y') = x' ^^^ y' := by
              rw [hx_eq, two_pow_add_eq_xor hy'_lt, Nat.xor_assoc,
                ← Nat.xor_assoc x' (2 ^ k) y', Nat.xor_comm x' (2 ^ k), Nat.xor_assoc,
                ← Nat.xor_assoc (2 ^ k) (2 ^ k), Nat.xor_self, Nat.zero_xor]
            rw [hxy]
            exact hy'_all
          · have hge : ¬ (2 ^ k + y' < 2 ^ k) := by omega
            simp only [xorValue, hlen, hge, ↓reduceIte, Nat.add_sub_cancel_left, hy'_val]
            rw [Nat.xor_comm a (v ^^^ a), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end OMA.P_mo_265370

theorem OMA.solution : type_of% @OMA.S_mo_265370.main := by
  intro n r _ x hx
  have h := OMA.P_mo_265370.isGrundy_labels n r (n * n) x hx
  constructor
  · intro y hy hr
    exact h.1 y hy ((OMA.P_mo_265370.allowed_iff n r (x ^^^ y)).mpr hr)
  · intro v hv
    obtain ⟨y, hy, hall, hval⟩ := h.2 v hv
    exact ⟨y, hy, (OMA.P_mo_265370.allowed_iff n r (x ^^^ y)).mp hall, hval⟩
