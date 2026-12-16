import OMAStatements.S_mo_281761
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_281761
open scoped BigOperators

namespace OMA.P_mo_281761

theorem sum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih]
    rfl

def ev {n : Nat} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩

def od {n : Nat} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩

theorem form_eq {n : Nat} (u v : Fin (2 * n) → Int) :
    sympForm n u v = ∑ i : Fin n, (u (ev i) * v (od i) - u (od i) * v (ev i)) :=
  sum_eq _

theorem skew (n : Nat) (u v : Fin (2 * n) → Int) :
    sympForm n u v = -sympForm n v u := by
  rw [form_eq, form_eq, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def basis {n : Nat} (k j : Fin (2 * n)) : Int := if j = k then 1 else 0

theorem basis_same {n : Nat} (i : Fin (2 * n)) : basis i i = 1 :=
  if_pos rfl

theorem basis_od {n : Nat} (i k : Fin n) : basis (ev k) (od i) = 0 := by
  simp only [basis, Fin.ext_iff, ev, od]
  exact if_neg (by omega)

theorem basis_ev {n : Nat} (i k : Fin n) : basis (od k) (ev i) = 0 := by
  simp only [basis, Fin.ext_iff, ev, od]
  exact if_neg (by omega)

theorem nondegenerate (n : Nat) (u : Fin (2 * n) → Int)
    (h : ∀ v, sympForm n u v = 0) (j : Fin (2 * n)) : u j = 0 := by
  let k : Fin n := ⟨j.val / 2, by omega⟩
  by_cases hj : j.val % 2 = 0
  · have hj' : j = ev k := Fin.ext (by change j.val = 2 * (j.val / 2); omega)
    have hz := h (basis (od k))
    rw [form_eq, Fintype.sum_eq_single k] at hz
    · simpa [hj', basis_ev, basis_same] using hz
    · intro i hik
      have hne : od i ≠ od k := by
        intro he
        have hv : 2 * i.val + 1 = 2 * k.val + 1 := congrArg Fin.val he
        exact hik (Fin.ext (by omega))
      have hb : basis (od k) (od i) = 0 := if_neg hne
      simp [basis_ev, hb]
  · have hj' : j = od k := Fin.ext (by change j.val = 2 * (j.val / 2) + 1; omega)
    have hz := h (basis (ev k))
    rw [form_eq, Fintype.sum_eq_single k] at hz
    · simpa [hj', basis_od, basis_same] using hz
    · intro i hik
      have hne : ev i ≠ ev k := by
        intro he
        have hv : 2 * i.val = 2 * k.val := congrArg Fin.val he
        exact hik (Fin.ext (by omega))
      have hb : basis (ev k) (ev i) = 0 := if_neg hne
      simp [basis_od, hb]

theorem lag_frame (n : Nat) : IsLagFrame n (stdLagFrame n) := by
  intro a b
  have hz (x i : Fin n) : stdLagFrame n x (od i) = 0 := by
    exact if_neg (show 2 * i.val + 1 ≠ 2 * x.val by omega)
  simp [form_eq, hz]

theorem cup_zero {R S : Type} (CR : CohomRing R) (CS : CohomRing S)
    (ι : PullbackHom CR CS) (ω β : R) (p : Nat) (h : ι.pull ω = CS.zero) :
    ι.pull (CR.mul (ringPowSucc CR ω p) β) = CS.zero := by
  have hp : ι.pull (ringPowSucc CR ω p) = CS.zero := by
    cases p with
    | zero => exact h
    | succ p => rw [ringPowSucc, ι.map_mul, h, CS.zero_mul]
  rw [ι.map_mul, hp, CS.zero_mul]

theorem lag_pair (β : Fin 6 → Int) : pairingT6 β lagTorusT6 = 0 := by
  norm_num [pairingT6, finSum, pairSymp1On3, lagTorusT6]

theorem omega_test (T : Torus4) (P : TorusPullback T) (u v : Fin 8) :
    P.test u v (pullOmega P) = pairingOmega2FormT8 u v T := by
  simp only [pullOmega, P.test_add, P.on_basis, pairingOmega2FormT8, finSum, zero_add]
  rfl

theorem omega_pair :
    pairingOmega2FormT8 ⟨2, by decide⟩ ⟨4, by decide⟩ counterexampleTorusT8 = 1 := by
  decide

theorem omega_ne_zero (P : TorusPullback counterexampleTorusT8) : pullOmega P ≠ P.zero := by
  intro h
  have ht := omega_test counterexampleTorusT8 P ⟨2, by decide⟩ ⟨4, by decide⟩
  rw [h, P.test_zero, omega_pair] at ht
  exact (by decide : (0 : Int) ≠ 1) ht

end OMA.P_mo_281761

open OMA.P_mo_281761

theorem OMA.solution : type_of% @OMA.S_mo_281761.main :=
  ⟨skew, nondegenerate, lag_frame, cup_zero, lag_pair,
    by decide, ⟨by decide, omega_pair⟩, omega_test, omega_ne_zero⟩
