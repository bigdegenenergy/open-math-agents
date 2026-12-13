import OMAStatements.S_mo_269826
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic

open OMA.S_mo_269826

namespace OMA.P_mo_269826

open Polynomial in
theorem closed {k : Type*} [Field k] (hk : OMA.S_mo_269826.IsAlgClosed k) :
    _root_.IsAlgClosed k := by
  apply _root_.IsAlgClosed.of_exists_root
  intro p hm hp
  obtain ⟨x, hx⟩ := hk p.natDegree
    (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp))
    (fun i => p.coeff i.val) (by simpa only [hm.coeff_natDegree] using (one_ne_zero : (1 : k) ≠ 0))
  exact ⟨x, by rw [eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]; exact hx⟩

theorem chars {k : Type*} [Field k] [_root_.IsAlgClosed k] {r l : ℕ}
    (α : Fin l → Fin r → ℤ)
    (hi : ∀ c : Fin l → ℤ, (∀ s, (Finset.univ.sum fun i => c i * α i s) = 0) → ∀ i, c i = 0)
    (y : Fin l → kˣ) : ∃ t, ∀ i, evalChar (α i) t = y i := by
  classical
  have hr (a : Additive kˣ) (n : ℕ) (hn : n ≠ 0) : ∃ b : Additive kˣ, n • b = a := by
    obtain ⟨x, hx⟩ := _root_.IsAlgClosed.exists_pow_nat_eq (a.toMul : k) (Nat.pos_of_ne_zero hn)
    have hx₀ : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hx
      exact Units.ne_zero a.toMul hx.symm
    refine ⟨Additive.ofMul (Units.mk0 x hx₀), ?_⟩
    change (Units.mk0 x hx₀)^n = a.toMul
    exact Units.ext (by simpa using hx)
  letI : DivisibleBy (Additive kˣ) ℕ :=
    ⟨fun a n => if hn : n = 0 then 0 else (hr a n hn).choose,
      by simp, fun a hn => by simpa [hn] using (hr a _ hn).choose_spec⟩
  letI := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  let f : (Fin l → ℤ) →+ (Fin r → ℤ) := {
    toFun c s := ∑ i, c i * α i s
    map_zero' := by ext s; simp
    map_add' a b := by ext s; simp [add_mul, Finset.sum_add_distrib] }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro c hc
    exact funext (hi c fun s => congrFun hc s)
  let g : (Fin l → ℤ) →+ Additive kˣ := {
    toFun c := Additive.ofMul (∏ i, y i ^ c i)
    map_zero' := by change (∏ i, y i ^ (0 : ℤ)) = 1; simp
    map_add' a b := by
      change (∏ i, y i ^ (a i + b i)) = (∏ i, y i ^ a i) * (∏ i, y i ^ b i)
      simp [zpow_add, Finset.prod_mul_distrib] }
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom f hf g
  let e {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1
  refine ⟨fun s => (F (e s)).toMul, fun i => ?_⟩
  have h := DFunLike.congr_fun hF (e i)
  have hfi : f (e i) = α i := by
    funext s
    change (∑ j, e i j * α j s) = α i s
    rw [Finset.sum_eq_single i] <;> simp_all [e, Pi.single_apply]
  have hgi : g (e i) = Additive.ofMul (y i) := by
    change (∏ j, y j ^ (e i j)) = y i
    rw [Finset.prod_eq_single i] <;> simp_all [e, Pi.single_apply]
  change F (f (e i)) = g (e i) at h
  rw [hfi, hgi] at h
  have expand : (∑ s, α i s • e s) = α i := by
    simpa [e, ← Pi.single_smul] using Finset.univ_sum_single (α i)
  have H := congrArg (fun b : Additive kˣ => b.toMul) h
  rw [← expand, map_sum] at H
  simpa only [evalChar, map_zsmul, toMul_sum, toMul_zsmul, toMul_ofMul] using H

universe u

variable {k G H : Type u} [Field k] [Group G] [Group H] {r s l : ℕ}
variable {D : ReductiveGroupData k G r l} {E : ReductiveGroupData k H s l}

theorem atZero {M : Type*} [Group M] (x : k → M)
    (h : x 0 = x 0 * x 0) : x 0 = 1 :=
  mul_left_cancel (show x 0 * x 0 = x 0 * 1 by rw [mul_one, ← h])

theorem scalars [Infinite k] {f : G →* H} (I : CentralIsogeny D E f)
    (T : ∀ y : Fin l → kˣ, ∃ t, ∀ i, evalChar (D.alpha i) t = y i) (i : Fin l) :
    ∃ a b : k, (∀ u, f (D.xPos i u) = E.xPos i (a * u)) ∧
      (∀ v, f (D.xNeg i v) = E.xNeg i (b * v)) ∧ a * b = 1 := by
  classical
  obtain ⟨a, ha⟩ := I.maps_xPos i 1
  obtain ⟨b, hb⟩ := I.maps_xNeg i 1
  have hp (u : k) : f (D.xPos i u) = E.xPos i (a * u) := by
    by_cases hu : u = 0
    · subst u
      rw [mul_zero, atZero (D.xPos i) (by simpa using D.xPos_add i 0 0),
        map_one, atZero (E.xPos i) (by simpa using E.xPos_add i 0 0)]
    obtain ⟨t, ht⟩ := T (fun _ => Units.mk0 u hu)
    have h := congrArg f (D.torus_conj_xPos i t 1)
    simp only [map_mul, map_inv, I.map_torus, ha, E.torus_conj_xPos, I.root_compat,
      ht, Units.val_mk0, mul_one] at h
    simpa only [mul_comm u a] using h.symm
  have hn (v : k) : f (D.xNeg i v) = E.xNeg i (b * v) := by
    by_cases hv : v = 0
    · subst v
      rw [mul_zero, atZero (D.xNeg i) (by simpa using D.xNeg_add i 0 0),
        map_one, atZero (E.xNeg i) (by simpa using E.xNeg_add i 0 0)]
    obtain ⟨t, ht⟩ := T (fun _ => (Units.mk0 v hv)⁻¹)
    have h := congrArg f (D.torus_conj_xNeg i t 1)
    simp only [map_mul, map_inv, I.map_torus, hb, E.torus_conj_xNeg, I.root_compat,
      ht, inv_inv, Units.val_mk0, mul_one] at h
    simpa only [mul_comm v b] using h.symm
  have ha₀ : a ≠ 0 := by
    intro ha₀
    exact zero_ne_one (I.inj_xPos i 0 1 (by rw [hp, hp, ha₀, zero_mul, zero_mul]))
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, -1, -(a * b)⁻¹} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  have hd : 1 + u * 1 ≠ 0 := by
    intro h
    apply hu.2.1
    linear_combination h
  have hd' : 1 + (a * u) * (b * 1) ≠ 0 := by
    intro h
    have he : (a * b) * u = -1 := by linear_combination h
    have hab := left_ne_zero_of_mul_eq_one (show (a * b) * (-u) = 1 by linear_combination -he)
    apply hu.2.2
    rw [← inv_mul_cancel_left₀ hab u, he, mul_neg_one]
  have eq₁ := congrArg f (D.sl2_gauss i u 1 hd)
  simp only [map_mul, hp, hn, I.map_torus] at eq₁
  have eq₂ := E.sl2_gauss i (a * u) (b * 1) hd'
  have he := E.bigCell_pos_inj i _ _ _ _ _ _ (eq₁.symm.trans eq₂)
  have he' : (1 + u * 1)⁻¹ = (1 + (a * u) * (b * 1))⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero ha₀ hu.1)
    simpa only [mul_assoc] using he
  have he'' := inv_injective he'
  refine ⟨a, b, hp, hn, mul_right_cancel₀ hu.1 ?_⟩
  linear_combination -he''

theorem agree {D : ReductiveGroupData k G r l} (f g : G →* H) (ht : ∀ t, f (D.torus t) = g (D.torus t))
    (hp : ∀ i u, f (D.xPos i u) = g (D.xPos i u))
    (hn : ∀ i u, f (D.xNeg i u) = g (D.xNeg i u)) (x : G) : f x = g x := by
  induction D.generated x with
  | of h =>
    rcases h with ⟨t, rfl⟩ | ⟨i, u, rfl⟩ | ⟨i, u, rfl⟩
    exacts [ht t, hp i u, hn i u]
  | one => simp
  | mul _ _ h₁ h₂ => simp [h₁, h₂]
  | inv _ h => simp [h]

end OMA.P_mo_269826

open OMA.P_mo_269826

theorem OMA.solution : type_of% @OMA.S_mo_269826.main := by
  classical
  intro k _ hk G H _ _ r s l D E f g I J ht
  letI := closed hk
  have T : ∀ y : Fin l → kˣ, ∃ t, ∀ i, evalChar (D.alpha i) t = y i :=
    chars D.alpha D.alpha_linIndep
  choose a b hp hn hab using scalars I T
  choose c d hq hm hcd using scalars J T
  have ha i : a i ≠ 0 := left_ne_zero_of_mul_eq_one (hab i)
  have hc i : c i ≠ 0 := left_ne_zero_of_mul_eq_one (hcd i)
  have hneg (i : Fin l) : d i = (c i / a i)⁻¹ * b i := by
    rw [eq_inv_mul_iff_mul_eq₀ (div_ne_zero (hc i) (ha i))]
    apply mul_left_cancel₀ (ha i)
    calc
      _ = c i * d i := by field_simp [ha i]
      _ = 1 := hcd i
      _ = _ := (hab i).symm
  constructor
  · obtain ⟨t, h⟩ := T (fun i => Units.mk0 (c i / a i) (div_ne_zero (hc i) (ha i)))
    let F : G →* H := f.comp (MulAut.conj (D.torus t)).toMonoidHom
    apply Exists.intro t
    change ∀ x, g x = F x
    apply agree (D := D) g F
    · intro v
      change g (D.torus v) = f (D.torus t * D.torus v * (D.torus t)⁻¹)
      rw [← D.torus_mul, show (fun i => t i * v i) = (fun i => v i * t i) from funext (fun i => mul_comm ..),
        D.torus_mul, mul_assoc, mul_inv_cancel, mul_one, ht]
    · intro i u
      change g (D.xPos i u) = f (D.torus t * D.xPos i u * (D.torus t)⁻¹)
      rw [D.torus_conj_xPos, hp, hq, h, Units.val_mk0]
      congr 1
      field_simp [ha i]
    · intro i u
      change g (D.xNeg i u) = f (D.torus t * D.xNeg i u * (D.torus t)⁻¹)
      rw [D.torus_conj_xNeg, hn, hm, h, Units.val_inv_eq_inv_val, Units.val_mk0, hneg]
      ring
  · intro h
    have hac i : a i = c i := E.xPos_inj i _ _ (by simpa only [hp, hq, mul_one] using h i 1)
    have he i v : f (D.xNeg i v) = g (D.xNeg i v) := by
      rw [hn, hm, hneg, ← hac i, div_self (ha i), inv_one, one_mul]
    exact ⟨he, agree (D := D) g f (fun t => (ht t).symm) (fun i u => (h i u).symm)
      (fun i u => (he i u).symm)⟩
