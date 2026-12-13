import OMAStatements.S_mo_155491
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.BigOperators

open OMA.S_mo_155491
open scoped BigOperators

namespace OMA.P_mo_155491

lemma normalize {k G M : Type} [Field k] [Fintype G] [AddCommGroup M] [Module k M]
    (hc : (Fintype.card G : k) ≠ 0) (x : M) :
    (Fintype.card G : k)⁻¹ • (∑ _g : G, x) = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {k G M N : Type} [Field k] [Group G] [Fintype G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [AddCommGroup N] [Module k N] [DistribMulAction G N] [SMulCommClass G k N]

def average (x : M) : M :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, g • x

lemma average_inv (x : M) : average (k := k) (G := G) x ∈ invSub k G M := by
  intro h
  unfold average
  rw [smul_comm h, Finset.smul_sum]
  simp_rw [← mul_smul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • x)

lemma average_fixed (hc : (Fintype.card G : k) ≠ 0) (x : invSub k G M) :
    average (k := k) (G := G) x.val = x.val := by
  unfold average
  have hx (g : G) : g • x.val = x.val := x.property g
  simp_rw [hx]
  exact normalize hc x.val

lemma map_average (f : M →ₗ[k] N) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x)
    (x : M) : f (average (k := k) (G := G) x) = average (k := k) (G := G) (f x) := by
  simp only [average, map_smul, map_sum, hf]

end OMA.P_mo_155491

open OMA.P_mo_155491

theorem OMA.solution : type_of% @OMA.S_mo_155491.main := by
  classical
  intro k G _ _ _ hc C _ _ _ _ d hd_sq hd_eq
  constructor
  · refine ⟨{
      toFun := fun x => ⟨⟨x.val.val, congrArg Subtype.val (LinearMap.mem_ker.mp x.property)⟩,
        x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩,
        LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  intro n
  let I := fun m => invSub k G (C m)
  let δ := dInv C d hd_eq
  let Z := LinearMap.ker (d (n + 1))
  let ZI := LinearMap.ker (δ (n + 1))
  let B : Submodule k Z := (LinearMap.range (d n)).comap Z.subtype
  let BI : Submodule k ZI := (LinearMap.range (δ n)).comap ZI.subtype
  let inc : ZI →ₗ[k] Z :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val (LinearMap.mem_ker.mp x.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinc : BI ≤ B.comap inc := by
    intro x hx
    change ∃ y : I n, δ n y = x.val at hx
    change ∃ y : C n, d n y = x.val.val
    obtain ⟨y, hy⟩ := hx
    exact ⟨y.val, congrArg Subtype.val hy⟩
  let F := BI.mapQ B inc hinc
  have hF (x : ZI) : F (BI.mkQ x) = B.mkQ (inc x) := rfl
  have hfixed (q : ZI ⧸ BI) : F q ∈ cohomInvSub C d hd_eq n := by
    obtain ⟨x, rfl⟩ := BI.mkQ_surjective q
    intro g
    rw [hF]
    change B.mkQ (⟨g • x.val.val, _⟩ : Z) = B.mkQ (inc x)
    exact congrArg B.mkQ (Subtype.ext (x.val.property g))
  refine ⟨LinearEquiv.ofBijective (F.codRestrict _ hfixed) ⟨?_, ?_⟩⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨x, rfl⟩ := BI.mkQ_surjective q
    have hx : F (BI.mkQ x) = 0 := congrArg Subtype.val hq
    rw [hF, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    change ∃ y : C n, d n y = x.val.val at hx
    obtain ⟨y, hy⟩ := hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change ∃ y : I n, δ n y = x.val
    refine ⟨⟨average (k := k) (G := G) y, average_inv y⟩, Subtype.ext ?_⟩
    change d n (average (k := k) (G := G) y) = x.val.val
    rw [map_average (d n) (hd_eq n), hy]
    exact average_fixed hc x.val
  · intro q
    obtain ⟨x, hx⟩ := B.mkQ_surjective q.val
    let orbit (g : G) : Z :=
      ⟨g • x.val, LinearMap.mem_ker.mpr (by
        rw [hd_eq, LinearMap.mem_ker.mp x.property, smul_zero])⟩
    let z : Z := (Fintype.card G : k)⁻¹ • ∑ g : G, orbit g
    have hz : z.val = average (k := k) (G := G) x.val := by
      change Z.subtype z = _
      simp only [z, map_smul, map_sum]
      rfl
    let y : ZI := ⟨⟨z.val, hz.symm ▸ average_inv x.val⟩,
      LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp z.property))⟩
    refine ⟨BI.mkQ y, Subtype.ext ?_⟩
    change F (BI.mkQ y) = q.val
    rw [hF]
    have hy : inc y = z := Subtype.ext rfl
    rw [hy]
    have horbit (g : G) : B.mkQ (orbit g) = q.val := by
      have hg := q.property g
      rw [← hx] at hg
      change B.mkQ (orbit g) = B.mkQ x at hg
      exact hg.trans hx
    simp only [z, map_smul, map_sum, horbit]
    exact normalize hc q.val
