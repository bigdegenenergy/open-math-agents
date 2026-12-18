import OMAStatements.S_mo_38130

open OMA.S_mo_38130

namespace OMA.P_mo_38130

variable {R : Type*} [CommRing R] {n : ℕ}

theorem presentation {M : Type*} [AddCommGroup M] [Module R M]
    (h : Module.length R M = n) :
    ∃ f : Space R n →ₗ[R] M, Function.Surjective f := by
  classical
  have hf : IsFiniteLength R M := Module.length_ne_top_iff.mp (by rw [h]; simp)
  obtain ⟨s, hs₀, hs₁⟩ := isFiniteLength_iff_exists_compositionSeries.mp hf
  have hn : s.length = n := ENat.natCast_inj.mp ((Module.length_compositionSeries s hs₀ hs₁).trans h)
  choose x hx₁ hx₀ using fun i : Fin s.length => SetLike.exists_of_lt (s.step i).1
  let b := Pi.basisFun R (Fin s.length)
  let f : Space R s.length →ₗ[R] M := b.constr R x
  have hx (i : Fin s.length) : x i ∈ LinearMap.range f :=
    ⟨b i, b.constr_basis R x i⟩
  have hall (i : Fin (s.length + 1)) : s i ≤ LinearMap.range f := by
    induction i using Fin.induction with
    | zero =>
      change s.head ≤ LinearMap.range f
      rw [hs₀]
      exact bot_le
    | succ i ih =>
      let T := s i.castSucc ⊔ Submodule.span R ({x i} : Set M)
      have hle : T ≤ s i.succ :=
        sup_le (s.step i).1.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hx₁ i)))
      have hlt : s i.castSucc < T := by
        apply lt_of_le_not_ge le_sup_left
        intro hh
        have hmem : x i ∈ Submodule.span R ({x i} : Set M) :=
          Submodule.subset_span (Set.mem_singleton _)
        exact hx₀ i (hh ((show Submodule.span R ({x i} : Set M) ≤ T from le_sup_right) hmem))
      have heq : T = s i.succ := (lt_or_eq_of_le hle).resolve_left ((s.step i).2 hlt)
      rw [← heq]
      exact sup_le ih (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hx i)))
  have ht := hall (Fin.last s.length)
  change s.last ≤ LinearMap.range f at ht
  rw [hs₁] at ht
  have hex : ∃ f : Space R s.length →ₗ[R] M, Function.Surjective f :=
    ⟨f, LinearMap.range_eq_top.mp (top_unique ht)⟩
  rwa [hn] at hex

theorem stableQuot (P : Submodule R (Space R n)) :
    Nonempty (((Space R n × Space R n) ⧸ stable P) ≃ₗ[R] (Space R n ⧸ P)) := by
  let f := P.mkQ.comp (LinearMap.fst R (Space R n) (Space R n))
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := P.mkQ_surjective a
    exact ⟨(x, 0), hx⟩
  have hk : stable P = LinearMap.ker f := by
    ext z
    simp [stable, f, Submodule.mem_prod, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)⟩

theorem orbitLift (P Q : Submodule R (Space R n))
    (e : (Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) :
    ∃ (A B : Space R n →ₗ[R] Space R n)
      (g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n)),
      (stable P).map g.toLinearMap = stable Q ∧
      ∀ x y, g (x,y) = (A (x - B y) + y, x - B y) ∧
        Q.mkQ (g (x,y)).1 = e (P.mkQ x) := by
  obtain ⟨A, hA⟩ := Module.projective_lifting_property Q.mkQ (e.toLinearMap.comp P.mkQ)
    Q.mkQ_surjective
  obtain ⟨B, hB⟩ := Module.projective_lifting_property P.mkQ (e.symm.toLinearMap.comp Q.mkQ)
    P.mkQ_surjective
  have a (x) : Q.mkQ (A x) = e (P.mkQ x) := LinearMap.congr_fun hA x
  have b (y) : P.mkQ (B y) = e.symm (Q.mkQ y) := LinearMap.congr_fun hB y
  let g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n) :=
    { toFun := fun z => (A (z.1 - B z.2) + z.2, z.1 - B z.2)
      invFun := fun z => (z.2 + B (z.1 - A z.2), z.1 - A z.2)
      left_inv := by
        rintro ⟨x, y⟩
        simp
      right_inv := by
        rintro ⟨x, y⟩
        simp
      map_add' := by
        rintro ⟨x, y⟩ ⟨u, v⟩
        simp only [Prod.mk_add_mk, map_add, add_sub_add_comm]
        exact Prod.ext (by simp only [map_add]; abel) rfl
      map_smul' := by
        rintro r ⟨x, y⟩
        simp [smul_sub, smul_add] }
  have hg (z : Space R n × Space R n) : Q.mkQ (g z).1 = e (P.mkQ z.1) := by
    change Q.mkQ (A (z.1 - B z.2) + z.2) = _
    simp only [map_add, map_sub, a, b, LinearEquiv.apply_symm_apply, sub_add_cancel]
  refine ⟨A, B, g, ?_, fun x y => ⟨rfl, hg (x,y)⟩⟩
  have hm (z : Space R n × Space R n) : g z ∈ stable Q ↔ z ∈ stable P := by
    simpa only [stable, Submodule.mem_prod, Submodule.mem_top, and_true,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
      (show Q.mkQ (g z).1 = 0 ↔ P.mkQ z.1 = 0 by rw [hg, e.map_eq_zero_iff])
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hm w).mpr hw
  · intro hz
    obtain ⟨w, rfl⟩ := g.surjective z
    exact ⟨w, (hm w).mp hz, rfl⟩

end OMA.P_mo_38130

open OMA.P_mo_38130

theorem OMA.solution : type_of% @OMA.S_mo_38130.main := by
  intro R _ n
  refine ⟨?_, ?_, orbitLift⟩
  · intro M _ _
    constructor
    · intro h
      obtain ⟨f, hf⟩ := presentation h
      let e := f.quotKerEquivOfSurjective hf
      exact ⟨LinearMap.ker f, e.length_eq.trans h, ⟨e⟩⟩
    · rintro ⟨P, h, ⟨e⟩⟩
      exact e.length_eq.symm.trans h
  · intro P Q
    constructor
    · rintro ⟨e⟩
      obtain ⟨_, _, g, hg, _⟩ := orbitLift P Q e
      exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      obtain ⟨p⟩ := stableQuot P
      obtain ⟨q⟩ := stableQuot Q
      exact ⟨p.symm.trans ((Submodule.Quotient.equiv _ _ g hg).trans q)⟩
