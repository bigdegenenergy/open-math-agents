import OMAReductions.R_Erdos60_erdos_60_R2
import Mathlib

-- Credit: @bigdegenenergy

open SimpleGraph

/-- Keep just the four cycle edges, even if the ambient graph has diagonals. -/
private lemma h1_four_cycle {V : Type*} (G : SimpleGraph V) {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hx : x ∈ G.commonNeighbors a b)
    (hy : y ∈ G.commonNeighbors a b) :
    ∃ C : G.Subgraph, Nonempty (C.coe ≃g cycleGraph 4) ∧
      ∀ z, z ∈ C.verts ↔ z = a ∨ z = x ∨ z = b ∨ z = y := by
  obtain ⟨hax, hbx⟩ : G.Adj a x ∧ G.Adj b x := hx
  obtain ⟨hay, hby⟩ : G.Adj a y ∧ G.Adj b y := hy
  let v : Fin 4 → V := ![a, x, b, y]
  have he : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hv : Function.Injective v := by
    intro i j hij
    rcases he i with rfl | rfl | rfl | rfl <;>
      rcases he j with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (hab hij).elim | exact (hab.symm hij).elim
            | exact (hax.ne hij).elim | exact (hax.ne.symm hij).elim
            | exact (hbx.ne hij).elim | exact (hbx.ne.symm hij).elim
            | exact (hay.ne hij).elim | exact (hay.ne.symm hij).elim
            | exact (hby.ne hij).elim | exact (hby.ne.symm hij).elim
            | exact (hxy hij).elim | exact (hxy.symm hij).elim
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      ((i = 0 ∨ i = 2) ∧ (j = 1 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 2) ∧ (i = 1 ∨ i = 3)) := by decide
  let f : (cycleGraph 4).Copy G := ⟨⟨v, by
    intro i j hij
    rcases hadj i j hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
    · exact hax
    · exact hay
    · exact hbx
    · exact hby
    · exact hax.symm
    · exact hay.symm
    · exact hbx.symm
    · exact hby.symm⟩, hv⟩
  refine ⟨f.toSubgraph, ⟨f.isoToSubgraph.symm⟩, ?_⟩
  intro z
  change z ∈ (f.toHom '' (⊤ : (cycleGraph 4).Subgraph).verts) ↔ _
  rw [Subgraph.verts_top, Set.image_univ]
  change (∃ i, v i = z) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    rcases he i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R2.H1 := by
  classical
  intro n hn G h
  obtain ⟨a, b, hab, hd⟩ := h
  have hpos : 0 < (G.commonNeighbors a b).ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite (G.commonNeighbors a b))).mp hpos
  -- The varying fourth vertex is recovered from the vertex set of its cycle.
  let S : Set (Fin n) := G.commonNeighbors a b \ {x}
  let T : Set G.Subgraph := { C | Nonempty (C.coe ≃g cycleGraph 4) }
  have hexists (y : S) := h1_four_cycle G hab
    (fun h => y.property.2 (Set.mem_singleton_iff.mpr h.symm)) hx y.property.1
  choose C hC hverts using hexists
  let F : S → T := fun y => ⟨C y, hC y⟩
  have hF : Function.Injective F := by
    intro y z hyz
    have hEq : C y = C z := congrArg Subtype.val hyz
    have hy : (y : Fin n) ∈ (C y).verts :=
      (hverts y y).mpr (Or.inr (Or.inr (Or.inr rfl)))
    rw [hEq] at hy
    apply Subtype.ext
    rcases (hverts z y).mp hy with ha | hx' | hb | hz
    · exact (G.notMem_commonNeighbors_left a b (ha ▸ y.property.1)).elim
    · exact (y.property.2 (Set.mem_singleton_iff.mpr hx')).elim
    · exact (G.notMem_commonNeighbors_right a b (hb ▸ y.property.1)).elim
    · exact hz
  have hcard : S.ncard ≤ T.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective F hF
  have hsplit : S.ncard + 1 = (G.commonNeighbors a b).ncard :=
    Set.ncard_sdiff_singleton_add_one hx
  have hquarter : n ≤ 4 * T.ncard := by omega
  have hquarterR : (n : ℝ) ≤ 4 * (T.ncard : ℝ) := by exact_mod_cast hquarter
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ n :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  change (1 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ (T.ncard : ℝ)
  linarith
