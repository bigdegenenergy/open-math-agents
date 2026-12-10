import OMAStatements.S_mo_200843

open OMA.S_mo_200843

namespace OMA.P_mo_200843

variable (k : Type) [Field k]

noncomputable def testPoly (i : ℕ) : MvPolynomial ℕ k →+* DualNumber k :=
  MvPolynomial.eval₂Hom (algebraMap k (DualNumber k))
    (fun j => if j = i then DualNumber.eps else 0)

lemma testPoly_X (i j : ℕ) :
    testPoly k i (MvPolynomial.X j) = if j = i then DualNumber.eps else 0 := by
  simp [testPoly]

noncomputable def testQuot (i : ℕ) :
    (MvPolynomial ℕ k ⧸ Iid k (1,i+1)) →+* DualNumber k :=
  Ideal.Quotient.lift _ (testPoly k i) (by
    have h : Iid k (1,i+1) ≤ RingHom.ker (testPoly k i) := by
      apply Ideal.span_le.mpr
      rintro f (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
      · change testPoly k i (MvPolynomial.X j ^ 2) = 0
        rw [map_pow, testPoly_X]
        split <;> simp
      · change testPoly k i (MvPolynomial.X j) = 0
        rw [testPoly_X, if_neg (by omega)]
    exact fun _ ha => h ha)

noncomputable def test (i : ℕ) : Ahat k →+* DualNumber k :=
  (testQuot k i).comp ((Pi.evalRingHom _ (1,i+1)).comp (Ahat k).subtype)

lemma test_iota (i j : ℕ) :
    test k i (iota k (MvPolynomial.X j)) = if j = i then DualNumber.eps else 0 := by
  change testQuot k i (Ideal.Quotient.mk _ (MvPolynomial.X j)) = _
  exact testPoly_X k i j

lemma trans_mk (p q : ℕ × ℕ) (h : p ≤ q) (x : MvPolynomial ℕ k) :
    trans k p q h (Ideal.Quotient.mk (Iid k q) x) = Ideal.Quotient.mk (Iid k p) x := by
  apply Ideal.Quotient.factor_mk

lemma testQuot_X (i j : ℕ) :
    testQuot k i (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      if j = i then DualNumber.eps else 0 := by
  exact testPoly_X k i j

noncomputable def family (n : ℕ) : Ahat k :=
  ⟨fun p => ∑ j ∈ Finset.range p.2,
      if (Nat.unpair j).1 = n then Ideal.Quotient.mk (Iid k p) (MvPolynomial.X j) else 0,
    by
      apply Subring.mem_iInf.mpr
      rintro ⟨⟨p,q⟩,hpq⟩
      change trans k p q hpq (∑ j ∈ Finset.range q.2,
        if (Nat.unpair j).1 = n then Ideal.Quotient.mk (Iid k q) (MvPolynomial.X j) else 0) =
        ∑ j ∈ Finset.range p.2,
        if (Nat.unpair j).1 = n then Ideal.Quotient.mk (Iid k p) (MvPolynomial.X j) else 0
      rw [map_sum]
      calc
        _ = ∑ j ∈ Finset.range q.2,
          if (Nat.unpair j).1 = n then Ideal.Quotient.mk (Iid k p) (MvPolynomial.X j) else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases h : (Nat.unpair j).1 = n <;> simp [h, trans_mk]
        _ = _ := by
          symm
          apply Finset.sum_subset (Finset.range_mono hpq.2)
          intro j hj hj'
          have h : p.2 ≤ j := by simpa using hj'
          have hx : Ideal.Quotient.mk (Iid k p) (MvPolynomial.X j) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨j,h,rfl⟩))
          simp [hx]⟩

lemma family_mem (n : ℕ) : family k n ∈ mhat k := by
  change (∑ j ∈ Finset.range 0,
    if (Nat.unpair j).1 = n then Ideal.Quotient.mk (Iid k (0,0)) (MvPolynomial.X j) else 0) = 0
  simp

lemma test_family (i n : ℕ) :
    test k i (family k n) = if (Nat.unpair i).1 = n then DualNumber.eps else 0 := by
  change testQuot k i (∑ j ∈ Finset.range (i+1),
    if (Nat.unpair j).1 = n then Ideal.Quotient.mk (Iid k (1,i+1)) (MvPolynomial.X j) else 0) = _
  rw [map_sum]
  rw [Finset.sum_eq_single_of_mem i (by simp)]
  · by_cases h : (Nat.unpair i).1 = n <;> simp [h, testQuot_X]
  · intro j hj hji
    by_cases h : (Nat.unpair j).1 = n <;> simp [h, hji, testQuot_X]

noncomputable def K (n : ℕ) : Ideal (Ahat k) where
  carrier := {x | ∃ B : ℕ, ∀ i ≥ B, (Nat.unpair i).1 < n → test k i x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨B,hB⟩ ⟨C,hC⟩
    exact ⟨max B C, fun i hi hn => by
      rw [map_add, hB i (by omega) hn, hC i (by omega) hn, add_zero]⟩
  smul_mem' := by
    rintro a x ⟨B,hB⟩
    exact ⟨B, fun i hi hn => by
      change test k i (a*x) = 0
      rw [map_mul, hB i hi hn, mul_zero]⟩

lemma mAhat_le_K (n : ℕ) : mAhat k ≤ K k n := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨j+1, fun i hi hn => by rw [test_iota, if_neg (by omega)]⟩

lemma K_step (n : ℕ) : K k (n+1) ≤ K k n := by
  rintro x ⟨B,hB⟩
  exact ⟨B, fun i hi hn => hB i hi (by omega)⟩

lemma family_in_K (n : ℕ) : family k n ∈ K k n := by
  exact ⟨0, fun i hi hn => by rw [test_family, if_neg (by omega)]⟩

lemma family_not_K (n : ℕ) : family k n ∉ K k (n+1) := by
  rintro ⟨B,hB⟩
  have h := hB (Nat.pair n B) (Nat.right_le_pair n B) (by simp [Nat.unpair_pair])
  rw [test_family, Nat.unpair_pair, if_pos rfl] at h
  have hz := congrArg TrivSqZeroExt.snd h
  simpa using hz

end OMA.P_mo_200843

open OMA.P_mo_200843 in
theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k _ h
  let P := Submodule.comap (mhat k).subtype (mAhat k)
  let Q := fun n => Submodule.comap (mhat k).subtype (K k n)
  let F := fun n => Submodule.map P.mkQ (Q n)
  have hPQ (n : ℕ) : P ≤ Q n := Submodule.comap_mono (mAhat_le_K k n)
  obtain ⟨n,hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) F
  apply hn
  refine lt_of_le_not_ge (Submodule.map_mono (Submodule.comap_mono (K_step k n))) ?_
  intro hge
  have hh := Submodule.comap_mono (f := P.mkQ) hge
  change Submodule.comap P.mkQ (Submodule.map P.mkQ (Q n)) ≤
    Submodule.comap P.mkQ (Submodule.map P.mkQ (Q (n+1))) at hh
  rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
    sup_eq_right.mpr (hPQ n), sup_eq_right.mpr (hPQ (n+1))] at hh
  exact family_not_K k n (hh (show (⟨family k n, family_mem k n⟩ : mhat k) ∈ Q n from family_in_K k n))
