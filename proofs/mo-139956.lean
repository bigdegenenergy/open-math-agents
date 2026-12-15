import OMAStatements.S_mo_139956

open OMA.S_mo_139956

namespace OMA.P_mo_139956

open Polynomial TrivSqZeroExt

variable (k : Type) [Field k]

lemma root_sq :
    AdjoinRoot.root (defPoly k) ^ 2 =
      algebraMap (DualNumber k) (DefRing k) DualNumber.eps := by
  have h := AdjoinRoot.eval₂_root (defPoly k)
  change (X ^ 2 - C (DualNumber.eps : DualNumber k)).eval₂
    (AdjoinRoot.of (defPoly k)) (AdjoinRoot.root (defPoly k)) = 0 at h
  rwa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
    ← AdjoinRoot.algebraMap_eq] at h

noncomputable abbrev fiberIdeal : Ideal (DefRing k) :=
  Ideal.span {algebraMap (DualNumber k) (DefRing k) DualNumber.eps}

noncomputable def fiberEquiv : (DefRing k ⧸ fiberIdeal k) ≃+* DualNumber k := by
  let p := defPoly k
  let I := fiberIdeal k
  let q := Ideal.Quotient.mk I
  let t := AdjoinRoot.root p
  let c := (algebraMap k (DualNumber k)).comp (fstHom k k k).toRingHom
  have hc : ∀ x : DualNumber k, c x = inl x.fst := fun _ => rfl
  have hp : p.eval₂ c DualNumber.eps = 0 := by
    simp [p, defPoly, hc]
  let f := AdjoinRoot.lift c DualNumber.eps hp
  have hf : I ≤ RingHom.ker f := by
    apply Ideal.span_le.2
    intro x hx
    obtain rfl := Set.mem_singleton_iff.1 hx
    change f (AdjoinRoot.of p DualNumber.eps) = 0
    rw [AdjoinRoot.lift_of, hc]
    rfl
  let F := Ideal.Quotient.lift I f (fun _ hx => RingHom.mem_ker.1 (hf hx))
  have hFq (y : DefRing k) : F (q y) = f y := rfl
  have hFof (x : DualNumber k) : F (q (AdjoinRoot.of p x)) = inl x.fst := by
    rw [hFq]
    exact (AdjoinRoot.lift_of hp).trans (hc x)
  have hq : q (algebraMap (DualNumber k) (DefRing k) DualNumber.eps) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  have ht : q t * q t = 0 := by
    rw [← map_mul, ← pow_two, root_sq, hq]
  let G := DualNumber.lift ⟨(Algebra.ofId k _, q t), ht, fun _ => mul_comm _ _⟩
  have hG : G DualNumber.eps = q t := DualNumber.lift_apply_eps _
  have hF : F (q t) = DualNumber.eps := by
    exact (hFq t).trans (AdjoinRoot.lift_root hp)
  have hFG : F.comp G.toRingHom = RingHom.id _ := by
    apply DualNumber.ringHom_ext
    · apply RingHom.ext
      intro x
      change F (G (algebraMap k (DualNumber k) x)) = _
      rw [AlgHom.commutes]
      change F (q (AdjoinRoot.of p (inl x))) = _
      exact hFof (inl x)
    · exact (congrArg F hG).trans hF
  have hGF : G.toRingHom.comp (F.comp q) = q := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      change G (F (q (AdjoinRoot.of p x))) = q (AdjoinRoot.of p x)
      rw [hFof]
      change G (algebraMap k (DualNumber k) x.fst) = _
      rw [AlgHom.commutes]
      change q (AdjoinRoot.of p (inl x.fst)) = q (AdjoinRoot.of p x)
      have hx : x = inl x.fst + inl x.snd * DualNumber.eps := by
        rw [show inl x.snd * (DualNumber.eps : DualNumber k) = inr x.snd by
          simp only [DualNumber.eps, inl_mul_inr, smul_eq_mul, mul_one]]
        exact (inl_fst_add_inr_snd_eq x).symm
      have hzero : q (AdjoinRoot.of p DualNumber.eps) = 0 := hq
      conv_rhs => rw [hx]
      rw [map_add, map_mul, map_add, map_mul, hzero, mul_zero, add_zero]
    · change G (F (q t)) = q t
      rw [hF, hG]
  exact
    { F with
      invFun := G
      left_inv := fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact DFunLike.congr_fun hGF y
      right_inv := DFunLike.congr_fun hFG }

lemma noEquiv : IsEmpty (DefRing k ≃ₐ[DualNumber k] DualNumber (DualNumber k)) := by
  refine ⟨fun e => ?_⟩
  let x := (e (AdjoinRoot.root (defPoly k))).fst
  have hx : x * x = DualNumber.eps := by
    have h := congrArg (fun y : DefRing k => (e y).fst) (root_sq k)
    change (e (AdjoinRoot.root (defPoly k) ^ 2)).fst = _
      at h
    rw [map_pow, pow_two, fst_mul, e.commutes] at h
    exact h
  have hz : x.fst = 0 := by
    simpa [fst_mul] using congrArg (fun y : DualNumber k => y.fst) hx
  have h := congrArg (fun y : DualNumber k => y.snd) hx
  simpa [DualNumber.snd_mul, hz] using h

end OMA.P_mo_139956

open OMA.P_mo_139956

theorem OMA.solution : type_of% @OMA.S_mo_139956.main := by
  intro k _
  have hp : (defPoly k).Monic := by
    apply (Polynomial.monic_X_pow 2).sub_of_left
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  letI := hp.free_adjoinRoot
  exact ⟨inferInstance, inferInstance, hp.finite_adjoinRoot, ⟨fiberEquiv k⟩, noEquiv k⟩
