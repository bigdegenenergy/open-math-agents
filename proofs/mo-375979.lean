import OMAStatements.S_mo_375979
import Mathlib

open OMA.S_mo_375979

namespace OMA.P_mo_375979

theorem squareMod (p : Nat) : p * p % 2 = p % 2 := by
  rw [Nat.mul_mod]
  have h : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem skewMod (p : Nat) : (p * p + 1) % 2 = (p % 2 + 1) % 2 := by
  rw [Nat.add_mod (p * p), squareMod]

theorem identities (L : Type) (G : GradedLie L) (p : Nat) (x : L)
    (hx : G.homog p x) :
    (p % 2 = 0 → G.bracket x x = G.zero) ∧
    (p % 2 = 1 → G.bracket x (G.bracket x x) = G.zero ∧
      G.bracket (G.bracket x x) x = G.zero ∧
      G.bracket (G.bracket x x) (G.bracket x x) = G.zero) := by
  have even (q : Nat) (y : L) (hy : G.homog q y) (hq : q % 2 = 0) :
      G.bracket y y = G.zero := by
    have hs := G.skew_symm q q y y hy hy
    simp [signAct, skewMod, hq] at hs
    apply G.two_torsion_free
    exact (congrArg (fun z => G.add z (G.bracket y y)) hs).trans (G.add_left_neg _)
  refine ⟨even p x hx, ?_⟩
  intro hp
  have hb := G.homog_bracket p p x x hx hx
  have hj := G.jacobi p p p x x x hx hx hx
  simp [signAct, squareMod, hp] at hj
  have hz := G.three_torsion_free _ hj
  have hz' := G.add_left_neg (G.bracket x (G.bracket x x))
  rw [hz, G.zero_add] at hz'
  have hs := G.skew_symm (p + p) p (G.bracket x x) x hb hx
  rw [hz'] at hs
  exact ⟨hz', hs.trans (by simp [signAct, G.neg_zero]), even _ _ hb (by omega)⟩

theorem sumNat_append (a b : List Nat) : sumNat (a ++ b) = sumNat a + sumNat b := by
  induction a with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumPred_append (a b : List Nat) : sumPred (a ++ b) = sumPred a + sumPred b := by
  induction a with
  | nil => simp [sumPred]
  | cons x xs ih => simp [sumPred, ih, Nat.add_assoc]

theorem bettiBelow (b : Nat → Nat) (n : Nat) (h : isHomologySphere b n)
    (m : Nat) (hm : m < n) : altBetti b (m + 1) = 1 := by
  induction m with
  | zero => simp [altBetti, h.2.1]
  | succ m ih =>
    rw [altBetti, ih (by omega), h.2.2.2 (m + 1) (by omega) (by omega)]
    split <;> simp

theorem bettiAbove (b : Nat → Nat) (n d : Nat) (h : isHomologySphere b n)
    (hd : n ≤ d) : altBetti b (d + 1) = if n % 2 = 0 then 2 else 0 := by
  induction d with
  | zero => have := h.1; omega
  | succ d ih =>
    rw [altBetti]
    by_cases hnd : n ≤ d
    · rw [ih hnd, h.2.2.2 (d + 1) (by omega) (by omega)]
      split <;> simp
    · have he : n = d + 1 := by omega
      have hbn := bettiBelow b n h d (by omega)
      rw [hbn, ← he, h.2.2.1]
      split <;> decide

theorem homogCases (d p : Nat) (v : Vec3) (h : vec3Homog d p v) :
    p = d ∨ (v.1 = 0 ∧ v.2.1 = 0) := by
  rcases h with rfl | h | h
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl h.1
  · exact Or.inr h.2

def centralLie (d : Nat) : GradedLie Vec3 where
  zero := (0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2)
  bracket := heisenbergBracket d
  homog := vec3Homog d
  add_assoc := by intros; simp [Int.add_assoc]
  add_comm := by intros; simp [Int.add_comm]
  zero_add := by intro x; cases x with | mk a bc => cases bc; simp
  add_left_neg := by intros; simp
  neg_zero := by simp
  neg_add := by intros; simp [neg_add, Int.add_comm]
  bracket_zero_left := by intros; simp [heisenbergBracket]
  bracket_zero_right := by intros; simp [heisenbergBracket]
  homog_zero := by intro p; exact Or.inl rfl
  homog_bracket := by
    intro p q x y hx hy
    rcases homogCases d p x hx with hp | ⟨hx1, hx2⟩ <;>
      rcases homogCases d q y hy with hq | ⟨hy1, hy2⟩
    · exact Or.inr (Or.inr ⟨by omega, by unfold heisenbergBracket; split <;> exact ⟨rfl, rfl⟩⟩)
    all_goals
      apply Or.inl
      unfold heisenbergBracket
      split <;> simp_all
  skew_symm := by
    intro p q x y hx hy
    rcases homogCases d p x hx with hp | ⟨hx1, hx2⟩ <;>
      rcases homogCases d q y hy with hq | ⟨hy1, hy2⟩
    · subst p
      subst q
      unfold signAct
      rw [skewMod]
      by_cases hd : d % 2 = 0
      · simp [heisenbergBracket, hd] <;> ring
      · have ho : d % 2 = 1 := by omega
        simp [heisenbergBracket, hd, ho] <;> ring
    all_goals
      unfold heisenbergBracket
      split <;> simp_all [signAct] <;> split <;> simp
  jacobi := by
    intros
    unfold heisenbergBracket
    split <;> simp_all [signAct]
  two_torsion_free := by
    intro x hx
    rcases x with ⟨a, b, c⟩
    simp at hx ⊢
    omega
  three_torsion_free := by
    intro x hx
    rcases x with ⟨a, b, c⟩
    simp at hx ⊢
    omega

def zeroLie (d : Nat) : GradedLie Vec3 :=
  { centralLie d with
    bracket := abelianBracket
    bracket_zero_left := fun _ => rfl
    bracket_zero_right := fun _ => rfl
    homog_bracket := fun _ _ _ _ _ _ => Or.inl rfl
    skew_symm := by intros; simp [abelianBracket, signAct, centralLie]
    jacobi := by intros; simp [abelianBracket, signAct, centralLie] }

end OMA.P_mo_375979

open OMA.P_mo_375979

theorem OMA.solution : type_of% @OMA.S_mo_375979.main := by
  refine ⟨identities, ⟨?_, ?_, ?_⟩, ⟨bettiAbove, ?_⟩, ?_⟩
  · intros
    simp [homotopyEuler, formalDim, sumNat_append, sumPred_append]
    constructor <;> ring
  · intro k hk
    simp [homotopyEuler, formalDim, sumNat, sumPred]
    omega
  · intro e o he h
    simp [formalDim, sumNat, sumPred] at h
    omega
  · intro p q b c n m hn hm hp hb hc
    have he : n = m := by
      rcases lt_trichotomy n m with h | h | h
      · exact (hn.2.1 ((hp n).trans (hm.2.2 n hn.1 h))).elim
      · exact h
      · exact (hm.2.1 ((hp m).symm.trans (hn.2.2 m hm.1 h))).elim
    subst m
    refine ⟨rfl, fun k => ?_⟩
    by_cases h0 : k = 0
    · subst k; exact hb.2.1.trans hc.2.1.symm
    by_cases hn : k = n
    · subst k; exact hb.2.2.1.trans hc.2.2.1.symm
    rw [hb.2.2.2 k h0 hn, hc.2.2.2 k h0 hn]
  · intro d
    refine ⟨⟨zeroLie d, centralLie d, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨f, hf, hzero, hbr⟩
    obtain ⟨x, hx⟩ := hf (1, 0, 0)
    obtain ⟨y, hy⟩ := hf (0, 1, 0)
    have h := hbr x y
    rw [abelianBracket, hzero, hx, hy] at h
    unfold heisenbergBracket at h
    split at h <;> norm_num at h
