import OMAStatements.S_mo_315892
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open OMA.S_mo_315892
open scoped BigOperators

namespace OMA.P_mo_315892

variable {g ℓ : ℕ}

def evenIdx (k : Fin g) : Fin (2 * g) := ⟨2 * k.val, by omega⟩
def oddIdx (k : Fin g) : Fin (2 * g) := ⟨2 * k.val + 1, by omega⟩

theorem even_odd (i j : Fin g) : evenIdx i ≠ oddIdx j := by
  simp only [ne_eq, Fin.ext_iff, evenIdx, oddIdx]
  omega

theorem standard (u : Fin (2 * g) → ZMod ℓ) :
    stdWeil g ℓ u = fun v => ∑ k : Fin g,
      (u (evenIdx k) * v (oddIdx k) - u (oddIdx k) * v (evenIdx k)) := rfl

theorem on_odd (u : Fin (2 * g) → ZMod ℓ) (k : Fin g) :
    stdWeil g ℓ u (Pi.single (oddIdx k) 1) = u (evenIdx k) := by
  simp only [standard]
  rw [Fintype.sum_eq_single k]
  · simp [Pi.single_apply, even_odd]
  · intro j hj
    have h : oddIdx j ≠ oddIdx k := by
      simp only [ne_eq, Fin.ext_iff, oddIdx] at hj ⊢
      omega
    simp [Pi.single_apply, h, Ne.symm h, even_odd, Ne.symm (even_odd j k)]

theorem on_even (u : Fin (2 * g) → ZMod ℓ) (k : Fin g) :
    stdWeil g ℓ u (Pi.single (evenIdx k) 1) = -u (oddIdx k) := by
  simp only [standard]
  rw [Fintype.sum_eq_single k]
  · simp [Pi.single_apply, even_odd, Ne.symm (even_odd k k)]
  · intro j hj
    have h : evenIdx j ≠ evenIdx k := by
      simp only [ne_eq, Fin.ext_iff, evenIdx] at hj ⊢
      omega
    simp [Pi.single_apply, h, Ne.symm h, even_odd, Ne.symm (even_odd k j)]

theorem std_add_left (u w v : Fin (2 * g) → ZMod ℓ) :
    stdWeil g ℓ (vAdd u w) v = stdWeil g ℓ u v + stdWeil g ℓ w v := by
  simp only [standard, vAdd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem std_smul_left (c : ZMod ℓ) (u v : Fin (2 * g) → ZMod ℓ) :
    stdWeil g ℓ (vSmul c u) v = c * stdWeil g ℓ u v := by
  simp only [standard, vSmul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem std_add_right (u v w : Fin (2 * g) → ZMod ℓ) :
    stdWeil g ℓ u (vAdd v w) = stdWeil g ℓ u v + stdWeil g ℓ u w := by
  simp only [standard, vAdd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem std_smul_right (c : ZMod ℓ) (u v : Fin (2 * g) → ZMod ℓ) :
    stdWeil g ℓ u (vSmul c v) = c * stdWeil g ℓ u v := by
  simp only [standard, vSmul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem std_one [Fact (Nat.Prime ℓ)] (u : Fin (2 * g) → ZMod ℓ) (hu : u ≠ 0) :
    ∃ v, stdWeil g ℓ u v = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let k : Fin g := ⟨i.val / 2, by have := i.isLt; omega⟩
  by_cases he : i.val % 2 = 0
  · have h : evenIdx k = i := Fin.ext (by dsimp [evenIdx, k]; omega)
    refine ⟨vSmul (u i)⁻¹ (Pi.single (oddIdx k) 1), ?_⟩
    rw [std_smul_right, on_odd, h, inv_mul_cancel₀ hi]
  · have h : oddIdx k = i := Fin.ext (by dsimp [oddIdx, k]; omega)
    refine ⟨vSmul (-u i)⁻¹ (Pi.single (evenIdx k) 1), ?_⟩
    rw [std_smul_right, on_even, h, inv_mul_cancel₀ (neg_ne_zero.mpr hi)]

theorem std_is [Fact (Nat.Prime ℓ)] : IsWeilPairing g ℓ (stdWeil g ℓ) :=
  ⟨std_add_left, std_smul_left, std_add_right, std_smul_right,
    fun u => by simp [standard, mul_comm], fun u hu => by
      obtain ⟨v, hv⟩ := std_one u hu
      exact ⟨v, hv ▸ one_ne_zero⟩⟩

variable {ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ}

theorem skew_zero (h : IsWeilPairing g ℓ ω) {P Q} (hpq : ω P Q = 0) : ω Q P = 0 := by
  rcases h with ⟨ha, _, hb, _, hd, _⟩
  simpa only [ha, hb, hd, hpq, zero_add, add_zero] using hd (vAdd P Q)

theorem span_zero (h : IsWeilPairing g ℓ ω) {P Q} (hpq : ω P Q = 0)
    {u v} (hu : u ∈ span2 P Q) (hv : v ∈ span2 P Q) : ω u v = 0 := by
  obtain ⟨a, b, rfl⟩ := hu
  obtain ⟨c, d, rfl⟩ := hv
  have hqp := skew_zero h hpq
  rcases h with ⟨ha, hc, hb, he, hd, _⟩
  simp only [ha, hc, hb, he, hd, hpq, hqp, mul_zero, add_zero]

theorem span_first {n : ℕ} (P Q : Fin n → ZMod ℓ) : P ∈ span2 P Q :=
  ⟨1, 0, by funext i; simp [vAdd, vSmul]⟩

theorem span_second {n : ℕ} (P Q : Fin n → ZMod ℓ) : Q ∈ span2 P Q :=
  ⟨0, 1, by funext i; simp [vAdd, vSmul]⟩

theorem inject_pair {n : ℕ} {P Q : Fin n → ZMod ℓ} (h : LinIndep2 P Q)
    (a b c d : ZMod ℓ)
    (he : vAdd (vSmul a P) (vSmul b Q) = vAdd (vSmul c P) (vSmul d Q)) :
    a = c ∧ b = d := by
  have hz : vAdd (vSmul (a - c) P) (vSmul (b - d) Q) = 0 := by
    funext i
    have hi := congrFun he i
    change a * P i + b * Q i = c * P i + d * Q i at hi
    change (a - c) * P i + (b - d) * Q i = 0
    linear_combination hi
  exact ⟨sub_eq_zero.mp (h _ _ hz).1, sub_eq_zero.mp (h _ _ hz).2⟩

theorem independent {n : ℕ} {P Q : Fin n → ZMod ℓ} (h : LinIndep2 P Q) :
    LinearIndependent (ZMod ℓ) (![P, Q] : Fin 2 → Fin n → ZMod ℓ) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  rw [Fin.sum_univ_two] at hf
  obtain ⟨h0, h1⟩ := h (f 0) (f 1) hf
  fin_cases i <;> assumption

theorem singles_independent {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    LinIndep2 (Pi.single i (1 : ZMod ℓ)) (Pi.single j 1) := by
  intro a b h
  constructor
  · simpa [vAdd, vSmul, Pi.single_apply, hij, Ne.symm hij] using congrFun h i
  · simpa [vAdd, vSmul, Pi.single_apply, hij, Ne.symm hij] using congrFun h j

theorem elliptic [Fact (Nat.Prime ℓ)] {ω : (Fin 2 → ZMod ℓ) → (Fin 2 → ZMod ℓ) → ZMod ℓ}
    (h : IsWeilPairing 1 ℓ ω) {P Q} (hi : LinIndep2 P Q) : ω P Q ≠ 0 := by
  intro hpq
  let b := basisOfLinearIndependentOfCardEqFinrank (independent hi)
    (by rw [Module.finrank_fintype_fun_eq_card])
  have hmem (v : Fin 2 → ZMod ℓ) : v ∈ span2 P Q := by
    refine ⟨b.repr v 0, b.repr v 1, ?_⟩
    have hv := b.sum_repr v
    rw [Fin.sum_univ_two] at hv
    change v = b.repr v 0 • P + b.repr v 1 • Q
    simpa [b] using hv.symm
  have hp : P ≠ 0 := by
    intro hp
    have hz : vAdd (vSmul 1 P) (vSmul 0 Q) = 0 := by
      funext i
      simp [hp, vAdd, vSmul]
    exact one_ne_zero (hi 1 0 hz).1
  obtain ⟨v, hv⟩ := h.2.2.2.2.2 P hp
  exact hv (span_zero h hpq (span_first P Q) (hmem v))

end OMA.P_mo_315892

open OMA.P_mo_315892

theorem OMA.solution : type_of% @OMA.S_mo_315892.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ _ g
    exact ⟨std_is, std_one⟩
  · intro ℓ _ g ω h P Q hi
    refine ⟨inject_pair hi, ?_⟩
    constructor
    · rintro ⟨u, hu, v, hv, hne⟩ he
      exact hne (span_zero h he hu hv)
    · exact fun he => ⟨P, span_first P Q, Q, span_second P Q, he⟩
  · intro ℓ _ ω h P Q hi
    exact elliptic h hi
  · intro ℓ _ g hg
    let i : Fin g := ⟨0, by omega⟩
    let j : Fin g := ⟨1, by omega⟩
    let P : Fin (2 * g) → ZMod ℓ := Pi.single (evenIdx i) 1
    let Q : Fin (2 * g) → ZMod ℓ := Pi.single (evenIdx j) 1
    refine ⟨P, Q, singles_independent (by simp [i, j, evenIdx, Fin.ext_iff]), ?_⟩
    have hpq : stdWeil g ℓ P Q = 0 := by
      rw [show Q = Pi.single (evenIdx j) 1 from rfl, on_even]
      simp [P, Pi.single_apply, even_odd, Ne.symm (even_odd i j)]
    intro m u hu v hv
    rw [span_zero std_is hpq hu hv, mul_zero]
  · intro ℓ _ g hg P Q hi
    classical
    let i : Fin g := ⟨0, by omega⟩
    let U : Fin (2 * g) → ZMod ℓ := Pi.single (evenIdx i) 1
    let V : Fin (2 * g) → ZMod ℓ := Pi.single (oddIdx i) 1
    let hP := independent hi
    let hU := independent (singles_independent (ℓ := ℓ) (even_odd i i))
    let bP := Module.Basis.sumExtend hP
    let bU := Module.Basis.sumExtend hU
    letI := Fintype.ofFinite (Module.Basis.sumExtendIndex hP)
    letI := Fintype.ofFinite (Module.Basis.sumExtendIndex hU)
    have hc : Fintype.card (Module.Basis.sumExtendIndex hP) =
        Fintype.card (Module.Basis.sumExtendIndex hU) := by
      have h := (Module.finrank_eq_card_basis bP).symm.trans (Module.finrank_eq_card_basis bU)
      simpa only [Fintype.card_sum, Nat.add_left_cancel_iff] using h
    let e := bP.equiv bU (Equiv.sumCongr (Equiv.refl (Fin 2)) (Fintype.equivOfCardEq hc))
    have he (k : Fin 2) : e (![P, Q] k) = ![U, V] k := by
      have extend_inl {w : Fin 2 → Fin (2 * g) → ZMod ℓ}
          (hw : LinearIndependent (ZMod ℓ) w) :
          Module.Basis.sumExtend hw (Sum.inl k) = w k := by
        rw [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
        rfl
      have hP' : bP (Sum.inl k) = ![P, Q] k := extend_inl hP
      have hU' : bU (Sum.inl k) = ![U, V] k := extend_inl hU
      rw [← hP', ← hU']
      exact Module.Basis.equiv_apply _ _ _ _
    have h0 : e P = U := he 0
    have h1 : e Q = V := he 1
    have ha (x y) : e (vAdd x y) = vAdd (e x) (e y) := map_add e x y
    have hs (c : ZMod ℓ) (x) : e (vSmul c x) = vSmul c (e x) := map_smul e c x
    refine ⟨fun x y => stdWeil g ℓ (e x) (e y), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, fun x => (std_is (g := g) (ℓ := ℓ)).2.2.2.2.1 (e x), ?_⟩
      · intro x y z
        simp only [ha, std_add_left]
      · intro c x y
        simp only [hs, std_smul_left]
      · intro x y z
        simp only [ha, std_add_right]
      · intro c x y
        simp only [hs, std_smul_right]
      · intro x hx
        have hn : e x ≠ 0 := fun hh => hx (e.injective (hh.trans (map_zero e).symm))
        obtain ⟨y, hy⟩ := (std_is (g := g) (ℓ := ℓ)).2.2.2.2.2 (e x) hn
        exact ⟨e.symm y, by simpa using hy⟩
    · change stdWeil g ℓ (e P) (e Q) = 1
      rw [h0, h1, show V = Pi.single (oddIdx i) 1 from rfl, on_odd]
      simp [U]
