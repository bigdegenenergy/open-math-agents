import OMAStatements.S_mo_205998
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

open OMA.S_mo_205998

namespace OMA.P_mo_205998

theorem oneBrick (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module K M] [Module A M] [IsScalarTower K A M] (h : Module.finrank K M = 1) :
    IsBrick K A M := by
  refine ⟨Module.nontrivial_of_finrank_pos (R := K) (by rw [h]; decide), ?_⟩
  intro f
  obtain ⟨c, hc, _⟩ := (f.restrictScalars K).existsUnique_eq_smul_id_of_finrank_eq_one h
  exact ⟨c, fun x => DFunLike.congr_fun hc x⟩

abbrev SQ (K : Type) := TrivSqZeroExt K (K × K)

def act {K : Type} [Field K] (t : K) (a : SQ K) (x : K × K) : K × K :=
  (a.fst * x.1 + (a.snd.1 + t * a.snd.2) * x.2, a.fst * x.2)

def rep {K : Type} [Field K] (t : K) : Module (SQ K) (K × K) where
  smul := act t
  one_smul x := by
    change act t 1 x = x
    simp [act, Prod.ext_iff]
  mul_smul a b x := by
    change act t (a * b) x = act t a (act t b x)
    ext <;> simp [act, smul_eq_mul] <;> ring
  smul_zero a := by
    change act t a 0 = 0
    simp [act, Prod.ext_iff]
  smul_add a x y := by
    change act t a (x + y) = act t a x + act t a y
    ext <;> simp [act] <;> ring
  add_smul a b x := by
    change act t (a + b) x = act t a x + act t b x
    ext <;> simp [act] <;> ring
  zero_smul x := by
    change act t 0 x = 0
    simp [act, Prod.ext_iff]

theorem repTower {K : Type} [Field K] (t : K) :
    letI := rep t
    IsScalarTower K (SQ K) (K × K) := by
  letI := rep t
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change act t (TrivSqZeroExt.inl c) x = c • x
  simp [act, Prod.ext_iff, smul_eq_mul]

theorem axis_mem {K : Type} [Field K] (t : K) :
    letI := rep t
    ∀ U : Submodule (SQ K) (K × K), U ≠ ⊥ → (1, 0) ∈ U := by
  letI := rep t
  intro U hU
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  by_cases h : x.2 = 0
  · have h1 : x.1 ≠ 0 := fun hz => hx0 (Prod.ext hz h)
    have hm := U.smul_mem (TrivSqZeroExt.inl x.1⁻¹ : SQ K) hx
    change act t (TrivSqZeroExt.inl x.1⁻¹) x ∈ U at hm
    simpa [act, h, h1] using hm
  · have hm := U.smul_mem (TrivSqZeroExt.inr (x.2⁻¹, 0) : SQ K) hx
    change act t (TrivSqZeroExt.inr (x.2⁻¹, 0)) x ∈ U at hm
    simpa [act, h] using hm

end OMA.P_mo_205998

open OMA.P_mo_205998

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_205998.main := by
  classical
  refine ⟨?_, oneBrick, ?_, ?_⟩
  · intro K A M _ _ _ _ _ hb
    refine ⟨hb.1, ?_⟩
    intro U V h
    by_cases hv : V = ⊥
    · exact Or.inr hv
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
    obtain ⟨c, hc⟩ := hb.2 (U.projection V h)
    have hc0 : c = 0 := (smul_eq_zero.mp ((hc v).symm.trans
      (U.projection_apply_of_mem_right h hvV))).resolve_right hv0
    refine Or.inl (eq_bot_iff.mpr fun x hx => ?_)
    change x = 0
    simpa [hc0, U.projection_apply_of_mem_left h hx] using hc x
  · intro K A _ _ _ m hm hs hn
    letI : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm
    have hq : Module.finrank K (A ⧸ m) = 1 := by
      apply Module.finrank_of_bijective_algebraMap
      refine ⟨(algebraMap K (A ⧸ m)).injective, ?_⟩
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, hc⟩ := hs a
      exact ⟨c, (Ideal.Quotient.mk_algebraMap K m c).symm.trans
        ((Ideal.Quotient.mk_eq_mk_iff_sub_mem a _).mpr hc).symm⟩
    refine ⟨oneBrick K A _ hq, ?_⟩
    intro M _ _ _ _ _
    have aux (hb : IsBrick K A M) :
        Module.finrank K M = 1 ∧ Nonempty (M ≃ₗ[A] A ⧸ m) := by
      letI := hb.1
      obtain ⟨v, hv⟩ := exists_ne (0 : M)
      obtain ⟨r, hr⟩ := hn
      have kill : ∀ a ∈ m, ∀ x : M, a • x = 0 := by
        intro a ha
        let f : M →ₗ[A] M :=
          { toFun := (a • ·), map_add' := smul_add a
            map_smul' := fun b x => by simp [← mul_smul, mul_comm a b] }
        obtain ⟨c, hc⟩ := hb.2 f
        change ∀ x : M, a • x = c • x at hc
        have hp : ∀ n : ℕ, ∀ x : M, a ^ n • x = c ^ n • x := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => intro x; rw [pow_succ, mul_smul, ih, hc, ← mul_smul, ← pow_succ]
        have ha0 : a ^ r = 0 := Ideal.mem_bot.mp (hr ▸ Ideal.pow_mem_pow ha r)
        have hc0 : c = 0 := eq_zero_of_pow_eq_zero
          ((smul_eq_zero.mp (by simpa [ha0] using (hp r v).symm)).resolve_right hv)
        intro x
        simp [hc, hc0]
      have scalar (a : A) : ∃ c : K, ∀ x : M, a • x = c • x := by
        obtain ⟨c, hc⟩ := hs a
        exact ⟨c, fun x => sub_eq_zero.mp (by
          simpa only [sub_smul, IsScalarTower.algebraMap_smul] using kill _ hc x)⟩
      obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one K hv
      have spanv (w : M) : ∃ c : K, c • v = w := by
        let g := d.smulRight w
        let f : M →ₗ[A] M :=
          { toFun := g, map_add' := g.map_add
            map_smul' := fun a x => by
              change g (a • x) = a • g x
              obtain ⟨c, hc⟩ := scalar a
              simpa only [hc] using g.map_smul c x }
        obtain ⟨c, hc⟩ := hb.2 f
        exact ⟨c, by simpa [f, g, hd] using (hc v).symm⟩
      refine ⟨(finrank_eq_one_iff_of_nonzero' v hv).mpr spanv, ?_⟩
      let f := LinearMap.toSpanSingleton A M v
      have hker : m ≤ LinearMap.ker f := fun a ha => LinearMap.mem_ker.mpr (kill a ha v)
      let q := m.liftQ f hker
      refine ⟨(LinearEquiv.ofBijective q ⟨?_, ?_⟩).symm⟩
      · apply (injective_iff_map_eq_zero q.toAddMonoidHom).mpr
        intro x hx
        obtain ⟨a, rfl⟩ := m.mkQ_surjective x
        change a • v = 0 at hx
        obtain ⟨c, hc⟩ := hs a
        have hc0 : c = 0 := (smul_eq_zero.mp (by
          simpa [sub_smul, IsScalarTower.algebraMap_smul, hx] using kill _ hc v)).resolve_right hv
        exact (Submodule.Quotient.mk_eq_zero m).mpr (by simpa [hc0] using hc)
      · intro w
        obtain ⟨c, hc⟩ := spanv w
        exact ⟨m.mkQ (algebraMap K A c), (IsScalarTower.algebraMap_smul A c v).trans hc⟩
    exact ⟨⟨fun hb => (aux hb).1, oneBrick K A M⟩, fun hb => (aux hb).2⟩
  · intro K _
    let m := RingHom.ker (TrivSqZeroExt.fstHom K K (K × K)).toRingHom
    refine ⟨?_, ⟨m, ?_, ?_, ?_⟩, fun _ => K × K, inferInstance, inferInstance, rep,
      repTower, ?_, ?_, ?_⟩
    · change Module.finrank K (K × (K × K)) = 3
      simp [Module.finrank_prod]
    · intro h
      have hm : (1 : SQ K) ∈ m := h ▸ Submodule.mem_top
      simpa [m] using hm
    · rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      change a.fst = 0 at ha
      change b.fst = 0 at hb
      exact Ideal.mem_bot.mpr (TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb]))
    · intro a
      refine ⟨a.fst, ?_⟩
      change (a - TrivSqZeroExt.inl a.fst).fst = 0
      simp
    · intro t
      simp [Module.finrank_prod]
    · intro t
      letI := rep t
      refine ⟨inferInstance, ?_⟩
      intro U V h
      by_contra! hn
      have hz := Submodule.disjoint_def.mp h.disjoint (1, 0)
        (axis_mem t U hn.1) (axis_mem t V hn.2)
      exact one_ne_zero (congrArg Prod.fst hz)
    · rintro t u h ⟨e⟩
      let a : SQ K := TrivSqZeroExt.inr (-t, 1)
      obtain ⟨x, hx⟩ := e.surjective (0, 1)
      have hz : act t a x = 0 := by simp [a, act, Prod.ext_iff]
      have he := e.map_smul a x
      change e (act t a x) = act u a (e x) at he
      rw [hz, map_zero, hx] at he
      exact h (neg_add_eq_zero.mp (by simpa [a, act] using (congrArg Prod.fst he).symm))
