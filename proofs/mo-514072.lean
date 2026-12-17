import OMAStatements.S_mo_514072

open OMA.S_mo_514072

namespace OMA.P_mo_514072

lemma trace_bij {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : Function.Bijective (algebraMap K L)) (x : K) :
    Algebra.trace K L (algebraMap K L x) = x :=
  (Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId K L) h) x).trans
    (Algebra.trace_self_apply x)

lemma diff_top (p : ℕ) [Fact p.Prime] : differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
  letI : Algebra (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) :=
    FractionRing.liftAlgebra ℤ_[p] (FractionRing ℤ_[p])
  have hc : (algebraMap (FractionRing ℤ_[p]) (FractionRing ℤ_[p])) =
      RingHom.id (FractionRing ℤ_[p]) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      FractionRing.algebraMap_liftAlgebra]
    exact IsFractionRing.lift_algebraMap
      (FaithfulSMul.algebraMap_injective ℤ_[p] (FractionRing ℤ_[p])) a
  have hid : ∀ z : FractionRing ℤ_[p],
      algebraMap (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) z = z := by
    intro z
    rw [hc]; rfl
  have hbij : Function.Bijective (algebraMap (FractionRing ℤ_[p]) (FractionRing ℤ_[p])) := by
    rw [hc]; exact Function.bijective_id
  rw [Ideal.eq_top_iff_one]
  unfold differentIdeal
  rw [Submodule.mem_comap, Algebra.linearMap_apply, map_one, Submodule.mem_div_iff_forall_mul_mem]
  intro y hy
  rw [one_mul]
  rw [Submodule.mem_traceDual] at hy
  have h1 := hy 1 (Submodule.one_le.mp le_rfl)
  rw [Algebra.traceForm_apply, mul_one] at h1
  have h2 := trace_bij hbij y
  rw [hid] at h2
  rw [h2] at h1
  obtain ⟨a, ha⟩ := h1
  rw [Submodule.mem_one]
  exact ⟨a, ha⟩

lemma ff_one (s : ℂ) (p : Nat.Primes) : finiteFactor s p = 1 := by
  have : Fact (Nat.Prime p.val) := ⟨p.property⟩
  unfold finiteFactor
  simp only [diff_top p.val]
  simp [Submodule.cardQuot_top]

end OMA.P_mo_514072

theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  refine ⟨fun p _ => OMA.P_mo_514072.diff_top p, fun s => ?_, fun s hs hs' => ?_⟩
  · have : finiteFactor s = fun _ => 1 := funext (OMA.P_mo_514072.ff_one s)
    rw [this]
    exact hasProd_one
  · have hf : finiteFactor s = fun _ => 1 := funext (OMA.P_mo_514072.ff_one s)
    have h2 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    have h3 : (2 * (Real.pi : ℂ)) ^ (-s) = 2 ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
        Real.pi_pos.le (-s)
      simpa using this
    have key : riemannZeta (1 - s) = (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
        Complex.cos (Real.pi * s / 2) * Complex.Gamma s * riemannZeta s := by
      rw [riemannZeta_one_sub hs hs', h2, h3]; ring
    intro arch
    refine ⟨?_, key⟩
    rw [hf, tprod_one, mul_one]
    exact key
