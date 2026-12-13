import OMAStatements.S_mo_489485

open OMA.S_mo_489485

namespace OMA.P_mo_489485

theorem orbitIndex {G X : Type} [Group G] [MulAction G X] [Fintype X]
    [MulAction.IsPretransitive G X] (x : X) :
    (MulAction.stabilizer G x).index = Fintype.card X := by
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card]

theorem conj_apply {G K : Type} [Group G] {N : Subgroup G} [N.Normal]
    (g : G) (f : N → K) (n : N) :
    conjFn N g f n = f ((MulAut.conjNormal g : MulAut N).symm n) :=
  congrArg f (Subtype.ext (MulAut.conjNormal_symm_apply g n).symm)

theorem inner_left {G K X : Type} [Group G] [Field K] (N : Subgroup G)
    [Fintype N] (s : Finset X) (m : X → K) (f : X → N → K) (b : N → K) :
    charInner N (fun n => ∑ i ∈ s, m i * f i n) b =
      ∑ i ∈ s, m i * charInner N (f i) b := by
  simp only [charInner, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]

theorem inner_swap {G K : Type} [Group G] [Field K] (N : Subgroup G)
    [Fintype N] (a b : N → K) : charInner N a b = charInner N b a := by
  unfold charInner
  congr 1
  apply Fintype.sum_equiv (Equiv.inv N)
  intro n
  simp [mul_comm]

end OMA.P_mo_489485

open OMA.P_mo_489485

theorem OMA.solution : type_of% @OMA.S_mo_489485.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ _ _ _ x
    letI : Nonempty X := ⟨x⟩
    refine ⟨?_, (orbitIndex x).symm, ?_⟩
    · intro y
      apply mul_right_cancel₀ (show Fintype.card X ≠ 0 from Fintype.card_ne_zero)
      simpa only [orbitIndex] using ((MulAction.stabilizer G y).card_mul_index.trans
        (MulAction.stabilizer G x).card_mul_index.symm)
    · intro m d hm hd
      have h (f : X → ℕ) (hf : ∀ (g : G) y, f (g • y) = f y) (y : X) :
          f y = f x := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
        exact hf g x
      exact ⟨h m hm, h d hd, by simp [h m hm, h d hd, orbitIndex, mul_comm]⟩
  · intro G X _ _ _ _ _ I hI x
    letI : Nonempty X := ⟨x⟩
    have hmap (g : G) :
        (I x).map (MulAut.conj g) = I (g • x) := by
      ext y
      change (∃ z ∈ I x, g * z * g⁻¹ = y) ↔ y ∈ I (g • x)
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        exact (hI.2 g x z).mp hz
      · intro hy
        have he : g * (g⁻¹ * y * g) * g⁻¹ = y := by simp [mul_assoc]
        exact ⟨g⁻¹ * y * g, (hI.2 g x _).mpr (he.symm ▸ hy), he⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
      rw [← hmap g]
      exact (Nat.card_congr ((MulAut.conj g).subgroupMap (I x)).toEquiv).symm
    · intro y
      apply mul_right_cancel₀ (show Fintype.card X ≠ 0 from Fintype.card_ne_zero)
      rw [← orbitIndex (G := G) y, Subgroup.relIndex_mul_index (hI.1 y),
        orbitIndex, ← orbitIndex (G := G) x, Subgroup.relIndex_mul_index (hI.1 x)]
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
      rw [← hmap g, Subgroup.index_map_equiv]
    · rw [← orbitIndex (G := G) x, mul_assoc, Subgroup.relIndex_mul_index (hI.1 x),
        Subgroup.card_mul_index, Nat.card_eq_fintype_card]
  · intro G K _ _ _ N _ _
    have hinv (g : G) (a b : N → K) :
        charInner N (conjFn N g a) (conjFn N g b) = charInner N a b := by
      simp only [charInner, conj_apply, map_inv]
      congr 1
      exact Equiv.sum_comp (MulAut.conjNormal g : MulAut N).symm.toEquiv
        (fun n => a n * b n⁻¹)
    have hone (g : G) (a : N → K) : conjFn N g a 1 = a 1 := by
      rw [conj_apply, map_one]
    refine ⟨hinv, hone, ?_⟩
    intro _ χ θ₀ O m hχ hθ hO hort hdec
    letI : MulAction G (N → K) :=
      { smul := conjFn N
        one_smul := fun f => funext fun n => by
          change conjFn N 1 f n = f n
          simp [conjFn]
        mul_smul := fun g h f => funext fun n => by
          change conjFn N (g * h) f n = conjFn N g (conjFn N h f) n
          simp [conjFn, mul_inv_rev, mul_assoc] }
    have hcard : O.card = (inertiaSubgroup N θ₀).index := by
      change O.card = (MulAction.stabilizer G θ₀).index
      rw [MulAction.index_stabilizer, ← Set.ncard_coe_finset]
      congr 1
      ext f
      exact (hO f).trans (MulAction.mem_orbit_iff.trans
        (exists_congr fun _ => eq_comm)).symm
    have hle : N ≤ inertiaSubgroup N θ₀ := by
      intro g hg
      change conjFn N g θ₀ = θ₀
      exact funext (hθ ⟨g, hg⟩)
    let c : N → K := fun n => χ n.1
    have hc (g : G) : conjFn N g c = c := funext fun n => hχ g n.1
    have hcoeff (f : N → K) (hf : f ∈ O) : charInner N c f = m f := by
      have he : c = fun n => ∑ i ∈ O, m i * i n := funext hdec
      rw [he, inner_left, Finset.sum_eq_single f]
      · simp [hort f hf f hf]
      · intro i hi hne
        simp [hort i hi f hf, hne]
      · exact fun hn => (hn hf).elim
    have hm (f : N → K) (hf : f ∈ O) : m f = charInner N c θ₀ := by
      obtain ⟨g, rfl⟩ := (hO f).mp hf
      rw [← hcoeff _ hf, ← hinv g c θ₀, hc g]
    refine ⟨hle, hm, hcard, ?_, ?_, ?_⟩
    · change c 1 = _
      rw [show c 1 = _ from hdec 1]
      calc
        _ = ∑ _ ∈ O, charInner N c θ₀ * θ₀ 1 := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [hm f hf]
          obtain ⟨g, rfl⟩ := (hO f).mp hf
          rw [hone]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]
    · change charInner N c c = _
      have he : c = fun n => ∑ i ∈ O, m i * i n := funext hdec
      conv_lhs => arg 2; rw [he]
      rw [inner_left]
      calc
        _ = ∑ _ ∈ O, (charInner N c θ₀) ^ 2 := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [inner_swap N f c, hcoeff f hf, hm f hf, pow_two]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    · rw [hcard, Subgroup.relIndex_mul_index hle]
