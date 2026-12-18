import OMAStatements.S_mo_504608
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

open OMA.S_mo_504608

namespace OMA.P_mo_504608

abbrev V (K : Type) (g : ℕ) := (Fin g → K) × (Fin g → K)

def a {K : Type} [Zero K] [One K] {g : ℕ} (i : Fin g) : V K g :=
  (fun j => if j = i then 1 else 0, 0)

def b {K : Type} [Zero K] [One K] {g : ℕ} (i : Fin g) : V K g :=
  (0, fun j => if j = i then 1 else 0)

def pairing {K : Type} [CommRing K] {g : ℕ} (x y : V K g) : K :=
  ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i)

theorem pairing_a {K : Type} [CommRing K] {g : ℕ} (x : V K g) (i : Fin g) :
    pairing x (a i) = -x.2 i := by
  simp [pairing, a, mul_ite, Finset.sum_neg_distrib]

theorem pairing_b {K : Type} [CommRing K] {g : ℕ} (x : V K g) (i : Fin g) :
    pairing x (b i) = x.1 i := by
  simp [pairing, b, mul_ite]

theorem basis_ext {K : Type} [CommRing K] {g : ℕ} {f h : V K g →ₗ[K] K}
    (ha : ∀ i, f (a i) = h (a i)) (hb : ∀ i, f (b i) = h (b i)) : f = h := by
  ext x
  have hx : (∑ i : Fin g, (x.1 i • a i + x.2 i • b i)) = x := by
    apply Prod.ext <;> funext j <;>
      simp [a, b, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, mul_ite]
  rw [← hx]
  simp [ha, hb]

theorem pairing_bijective {K : Type} [CommRing K] {g : ℕ}
    (F : V K g → V K g →ₗ[K] K) (hF : ∀ x y, F x y = pairing x y) :
    Function.Bijective F := by
  constructor
  · intro x y h
    apply Prod.ext <;> funext i
    · simpa [hF, pairing_b] using DFunLike.congr_fun h (b i)
    · simpa [hF, pairing_a] using DFunLike.congr_fun h (a i)
  · intro f
    refine ⟨(fun i => f (b i), fun i => -f (a i)), basis_ext ?_ ?_⟩
    · intro i
      simp [hF, pairing_a]
    · intro i
      simp [hF, pairing_b]

theorem embed_a {g : ℕ} (i : Fin g) : embedLattice g (a i) = a i := by
  apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [embedLattice, a, h]

theorem embed_b {g : ℕ} (i : Fin g) : embedLattice g (b i) = b i := by
  apply Prod.ext <;> funext j <;> by_cases h : j = i <;> simp [embedLattice, b, h]

theorem real_a {g : ℕ} (x : RealH1 g) (i : Fin g) : sympDualR g x (a i) = -x.2 i :=
  pairing_a x i

theorem real_b {g : ℕ} (x : RealH1 g) (i : Fin g) : sympDualR g x (b i) = x.1 i :=
  pairing_b x i

theorem integral_iff (g : ℕ) (f : RealH1Cohom g) :
    f ∈ integralDualSubgroup g ↔ ∃ x : Lattice g, sympDualR g (embedLattice g x) = f := by
  classical
  constructor
  · intro hf
    change ∀ x : Lattice g, ∃ n : ℤ, f (embedLattice g x) = n at hf
    choose m hm using fun i : Fin g => hf (b i)
    choose n hn using fun i : Fin g => hf (a i)
    refine ⟨(m, fun i => -n i), basis_ext ?_ ?_⟩
    · intro i
      have hi := hn i
      rw [embed_a] at hi
      simpa [real_a, embedLattice] using hi.symm
    · intro i
      have hi := hm i
      rw [embed_b] at hi
      simpa [real_b, embedLattice] using hi.symm
  · rintro ⟨x, rfl⟩ y
    refine ⟨sympFormZ g x y, ?_⟩
    change sympFormR g (embedLattice g x) (embedLattice g y) = _
    simp [sympFormR, sympFormZ, embedLattice]

theorem half_not_int (n : ℤ) (h : (n : ℝ) = 1 / 2) : False := by
  have hh : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [h]; norm_num
  have hi : 2 * n = 1 := by exact_mod_cast hh
  omega

end OMA.P_mo_504608

open OMA.P_mo_504608

theorem OMA.solution : type_of% @OMA.S_mo_504608.main := by
  classical
  refine ⟨?_, ?_, integral_iff, ?_, ?_, ?_, ?_, ?_⟩
  · intro g x y
    constructor
    · simp [sympFormZ, mul_comm]
    · rw [sympFormZ, sympFormZ, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  · intro g
    have h := pairing_bijective (fun x => (poincareMu g x).toIntLinearMap) (fun _ _ => rfl)
    exact ⟨fun _ _ he => h.1 (congrArg AddMonoidHom.toIntLinearMap he), fun f => by
      obtain ⟨x, hx⟩ := h.2 f.toIntLinearMap
      exact ⟨x, AddMonoidHom.toIntLinearMap_injective hx⟩⟩
  · intro g
    let e : RealH1 g ≃+ RealH1Cohom g :=
      AddEquiv.ofBijective (sympDualR g).toAddMonoidHom
        (pairing_bijective (sympDualR g) (fun _ _ => rfl))
    have he : (latticeSubgroup g).map e.toAddMonoidHom = integralDualSubgroup g := by
      ext f
      rw [integral_iff]
      constructor
      · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨embedLattice g x, ⟨x, rfl⟩, rfl⟩
    exact ⟨QuotientAddGroup.congr _ _ e he, fun _ => rfl⟩
  · intro X g u c D hD
    have h : abelJacobiExt (fun p => u p + c) D = abelJacobiExt u D + divDeg D • c := by
      change (∑ p ∈ D.support, D p • (u p + c)) =
        (∑ p ∈ D.support, D p • u p) + (∑ p ∈ D.support, D p) • c
      have hc : (∑ p ∈ D.support, D p) • c = ∑ p ∈ D.support, D p • c :=
        map_sum (zmultiplesHom (JacTorus g) c) (fun p => D p) D.support
      rw [hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => zsmul_add (u p) c (D p)
    simpa [hD] using h
  · intro X g u p d hp
    let S := Finsupp.single p d
    have hd : divDeg S = d := by simp [S, divDeg, Finsupp.liftAddHom_apply_single]
    refine ⟨{
      toFun := fun D => ⟨D.val + S, by rw [map_add, D.property, hd, zero_add]⟩
      invFun := fun D => ⟨D.val - S, by rw [map_sub, D.property, hd, sub_self]⟩
      left_inv := fun D => Subtype.ext (add_sub_cancel_right D.val S)
      right_inv := fun D => Subtype.ext (sub_add_cancel D.val S) }, ?_⟩
    intro D
    change abelJacobiExt u (D.val + S) = _
    rw [map_add]
    simp [S, abelJacobiExt, Finsupp.liftAddHom_apply_single, hp]
  · let v : RealH1 1 := (fun _ => 1 / 2, 0)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff v).mp h
      exact half_not_int (x.1 0) (congrArg (fun t : RealH1 1 => t.1 0) hx)
    · change QuotientAddGroup.mk (s := latticeSubgroup 1) v + QuotientAddGroup.mk v = 0
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
      refine ⟨(fun _ => 1, 0), Prod.ext ?_ ?_⟩ <;> funext i <;>
        norm_num [v, embedLattice]
    · intro h
      have hm := (QuotientAddGroup.eq_zero_iff (sympDualR 1 v)).mp h
      obtain ⟨n, hn⟩ := hm (b (0 : Fin 1))
      rw [embed_b, real_b] at hn
      exact half_not_int n hn.symm
  · change pairing (K := ℤ) (g := 1) _ _ = 1 ∧ pairing (K := ℤ) (g := 2) _ _ = 1
    norm_num [pairing, Fin.sum_univ_one, Fin.sum_univ_two]
