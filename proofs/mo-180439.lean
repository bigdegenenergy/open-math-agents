import OMAStatements.S_mo_180439
import Mathlib.Tactic.Ring

open OMA.S_mo_180439

namespace OMA.P_mo_180439

theorem add_zero' (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm]; exact A.zero_add x

theorem idem_zero (A : AbGroup) (x : A.Carrier) (h : A.add x x = x) : x = A.zero := by
  calc x = A.add (A.neg x) (A.add x x) := by rw [← A.add_assoc, A.add_left_neg, A.zero_add]
    _ = A.zero := by rw [h, A.add_left_neg]

theorem eq_neg_of_add (A : AbGroup) (a b : A.Carrier) (h : A.add a b = A.zero) :
    b = A.neg a := by
  calc b = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg, A.zero_add]
    _ = A.neg a := by rw [A.add_assoc, h, add_zero']

theorem neg_zero' (A : AbGroup) : A.neg A.zero = A.zero :=
  (eq_neg_of_add A A.zero A.zero (A.zero_add _)).symm

theorem br_zero_left (L : DGLA) {a b : Nat} (y : (L.L b).Carrier) :
    L.br (L.L a).zero y = (L.L (a + b)).zero := by
  apply idem_zero
  rw [← L.br_add_left, (L.L a).zero_add]

theorem br_zero_right (L : DGLA) {a b : Nat} (x : (L.L a).Carrier) :
    L.br x (L.L b).zero = (L.L (a + b)).zero := by
  apply idem_zero
  rw [← L.br_add_right, (L.L b).zero_add]

theorem d_zero (L : DGLA) (k : Nat) : L.d k (L.L k).zero = (L.L (k + 1)).zero := by
  apply idem_zero
  rw [← L.d_add, (L.L k).zero_add]

theorem d_neg (L : DGLA) (k : Nat) (x : (L.L k).Carrier) :
    L.d k ((L.L k).neg x) = (L.L (k + 1)).neg (L.d k x) := by
  apply eq_neg_of_add
  rw [(L.L (k + 1)).add_comm, ← L.d_add, (L.L k).add_left_neg, d_zero]

theorem sum_zero (A : AbGroup) : ∀ (n : Nat) (f : Fin n → A.Carrier),
    (∀ i, f i = A.zero) → sumAb A n f = A.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    rw [sumAb, sum_zero A n _ (fun i => h _), h, A.zero_add]

theorem part1a (L : DGLA) (s : FormalMCSeries L) :
    IsCocycle1 L (s.α 1) ∧ IsCoboundary2 L (L.br (s.α 1) (s.α 1)) := by
  refine ⟨s.mc_one, ?_⟩
  have h := s.mc_higher 2 (Nat.le_refl 2)
  have hs : sumAb (L.L 2) (2 - 1)
      (fun i => L.br (s.α (i.val + 1)) (s.α (2 - (i.val + 1)))) = L.br (s.α 1) (s.α 1) :=
    (L.L 2).zero_add _
  rw [hs, ← L.d_add] at h
  refine ⟨(L.L 1).neg ((L.L 1).add (s.α 2) (s.α 2)), ?_⟩
  rw [d_neg]
  exact (eq_neg_of_add _ _ _ h).symm

theorem part2 (L : DGLA) (hf : IsFormalDGLA L) (u : (L.L 1).Carrier) :
    IntegratesToMC L u ↔ L.br u u = (L.L 2).zero := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨v, hv⟩ := (part1a L s).2
    rw [← hv]; exact hf 1 v
  · intro h
    refine ⟨⟨fun k => if k = 1 then u else (L.L 1).zero, rfl, hf 1 _, ?_⟩, rfl⟩
    intro k _
    rw [hf 1, (L.L 2).zero_add, (L.L 2).zero_add]
    apply sum_zero
    intro i
    by_cases h1 : i.val + 1 = 1
    · by_cases h2 : k - (i.val + 1) = 1
      · rw [if_pos h1, if_pos h2]; exact h
      · rw [if_neg h2]; exact br_zero_right L _
    · rw [if_neg h1]; exact br_zero_left L _

theorem part3 (L : DGLA) (ht : IsTwoTorsionFree (L.L 2)) :
    ((∀ u : (L.L 1).Carrier, L.br u u = (L.L 2).zero) ↔
     (∀ u v : (L.L 1).Carrier, L.br u v = (L.L 2).zero)) := by
  constructor
  · intro h u v
    apply ht
    have e := h ((L.L 1).add u v)
    rw [L.br_add_left, L.br_add_right, L.br_add_right, h u, h v, L.br_symm_11 u v] at e
    simp only [AbGroup.zero_add, add_zero'] at e
    exact e
  · intro h u; exact h u u

end OMA.P_mo_180439

open OMA.P_mo_180439 in
theorem OMA.solution : type_of% @OMA.S_mo_180439.main := by
  have formal : IsFormalDGLA kahlerSl2DGLA := fun _ _ => rfl
  have p1b : ∀ (L : DGLA) (u : (L.L 1).Carrier),
      IsPrimaryObstructed L u → ¬ IntegratesToMC L u := by
    rintro L u ⟨_, hn⟩ ⟨s, rfl⟩
    exact hn (part1a L s).2
  have obs : IsPrimaryObstructed kahlerSl2DGLA obstructedDef := by
    refine ⟨rfl, ?_⟩
    rintro ⟨v, hv⟩
    have hv' : (⟨0, 0, 0⟩ : Sl2Int) = ⟨0, 4, 0⟩ := hv
    exact absurd (congrArg Sl2Int.e hv') (by decide)
  refine ⟨⟨part1a, p1b, ?_, ?_⟩, part2, part3, ⟨formal, ?_, ?_⟩,
    ⟨rfl, obs, p1b _ _ obs, rfl, (part2 _ formal _).2 rfl⟩⟩
  · intro L u v hu hv
    rw [L.leibniz_11]
    unfold IsCocycle1 at hu hv
    rw [hu, hv, br_zero_left, br_zero_right]
    show (L.L 3).add (L.L 3).zero ((L.L 3).neg (L.L 3).zero) = (L.L 3).zero
    rw [neg_zero', AbGroup.zero_add]
  · intro L z u hu
    refine ⟨L.br z u, ?_⟩
    rw [L.leibniz_01, hu, br_zero_right]
    exact add_zero' _ _
  · intro x hx
    rcases x with ⟨a, b, c⟩
    change (⟨a + a, b + b, c + c⟩ : Sl2Int) = ⟨0, 0, 0⟩ at hx
    change (⟨a, b, c⟩ : Sl2Int) = ⟨0, 0, 0⟩
    simp only [Sl2Int.mk.injEq] at hx ⊢
    omega
  · intro x y z
    rcases x with ⟨a, b, c⟩
    rcases y with ⟨d, e, f⟩
    rcases z with ⟨g, h, i⟩
    simp only [sl2Add, sl2Bracket, sl2Zero, Sl2Int.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
