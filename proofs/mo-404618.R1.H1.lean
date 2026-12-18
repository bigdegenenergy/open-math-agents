import OMAReductions.R_mo_404618_R1
import Mathlib

namespace MO404618Glue

open OMA.S_mo_404618

/-- Translate an ant by `c`; the direction is unchanged. -/
def shiftAnt (c : Cell) (a : Ant) : Ant := ⟨a.position + c, a.direction⟩

/-- Translation by `c` as an embedding of cells. -/
def shiftE (c : Cell) : Cell ↪ Cell := ⟨fun x => x + c, add_left_injective c⟩

/-- Translate a whole configuration by `c`. -/
def shiftCfg (c : Cell) (s : Configuration) : Configuration :=
  ⟨s.black.map (shiftE c), shiftAnt c s.first, shiftAnt c s.second⟩

lemma mem_shift (c p : Cell) (b : Finset Cell) : p + c ∈ b.map (shiftE c) ↔ p ∈ b := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = p := add_right_cancel (h : a + c = p + c)
    exact this ▸ ha
  · intro h
    exact ⟨p, h, rfl⟩

lemma toggle_shift (c p : Cell) (b : Finset Cell) :
    toggle (b.map (shiftE c)) (p + c) = (toggle b p).map (shiftE c) := by
  unfold toggle
  by_cases h : p ∈ b
  · rw [if_pos ((mem_shift c p b).2 h), if_pos h, Finset.map_erase]
    rfl
  · rw [if_neg (fun h' => h ((mem_shift c p b).1 h')), if_neg h, Finset.map_insert]
    rfl

lemma moveAnt_shift (c : Cell) (b : Finset Cell) (a : Ant) :
    moveAnt (b.map (shiftE c)) (shiftAnt c a) = shiftAnt c (moveAnt b a) := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  obtain ⟨cx, cy⟩ := c
  have hm : ((x + cx, y + cy) : Cell) ∈ b.map (shiftE (cx, cy)) ↔ ((x, y) : Cell) ∈ b :=
    mem_shift (cx, cy) (x, y) b
  by_cases h : ((x, y) : Cell) ∈ b
  · have h' := hm.2 h
    simp only [moveAnt, shiftAnt, Prod.mk_add_mk, h, h', if_true, Ant.mk.injEq, Prod.mk.injEq]
    repeat' first | trivial | omega | constructor
  · have h' : ¬ ((x + cx, y + cy) : Cell) ∈ b.map (shiftE (cx, cy)) := fun e => h (hm.1 e)
    simp only [moveAnt, shiftAnt, Prod.mk_add_mk, h, h', if_false, Ant.mk.injEq, Prod.mk.injEq]
    repeat' first | trivial | omega | constructor

lemma step_shift (c : Cell) (s : Configuration) : step (shiftCfg c s) = shiftCfg c (step s) := by
  obtain ⟨b, a1, a2⟩ := s
  show Configuration.mk (toggle (toggle (b.map (shiftE c)) (a1.position + c)) (a2.position + c))
      (moveAnt (b.map (shiftE c)) (shiftAnt c a1)) (moveAnt (b.map (shiftE c)) (shiftAnt c a2)) =
    Configuration.mk ((toggle (toggle b a1.position) a2.position).map (shiftE c))
      (shiftAnt c (moveAnt b a1)) (shiftAnt c (moveAnt b a2))
  rw [toggle_shift, toggle_shift, moveAnt_shift, moveAnt_shift]

lemma iter_shift (c : Cell) (n : ℕ) (s : Configuration) :
    step^[n] (shiftCfg c s) = shiftCfg c (step^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_shift]

lemma initial_shift (p q : Cell) : initial p q = shiftCfg p (initial 0 (q - p)) := by
  simp [initial, shiftCfg, shiftAnt]

lemma shiftAnt_inj (c : Cell) (a b : Ant) : shiftAnt c a = shiftAnt c b ↔ a = b := by
  obtain ⟨pa, da⟩ := a
  obtain ⟨pb, db⟩ := b
  simp [shiftAnt]

lemma returns_shift (p q : Cell) (t : ℕ) : Returns p q t ↔ Returns 0 (q - p) t := by
  unfold Returns
  dsimp only
  rw [initial_shift p q, iter_shift]
  simp only [shiftCfg, Finset.map_inj, shiftAnt_inj]

lemma pos_one : Returns 0 (1, 0) 28 := by
  dsimp only [Returns]
  decide +kernel

lemma pos_one_min : ∀ t : ℕ, t < 28 → 0 < t → ¬ Returns 0 (1, 0) t := by
  dsimp only [Returns]
  decide +kernel

lemma neg_one : Returns 0 (-1, 0) 28 := by
  dsimp only [Returns]
  decide +kernel

lemma neg_one_min : ∀ t : ℕ, t < 28 → 0 < t → ¬ Returns 0 (-1, 0) t := by
  dsimp only [Returns]
  decide +kernel

lemma diff_cases (p q : Cell) (h1 : (p.1 - q.1).natAbs = 1) (h2 : p.2 = q.2) :
    q - p = (1, 0) ∨ q - p = (-1, 0) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at h1 h2
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]
  rcases Int.natAbs_eq_iff.mp h1 with h | h
  · right
    push_cast at h
    constructor <;> omega
  · left
    push_cast at h
    constructor <;> omega

lemma key (d : Cell) (hd : d = (1, 0) ∨ d = (-1, 0)) :
    Returns 0 d 28 ∧ ∀ t : ℕ, t < 28 → 0 < t → ¬ Returns 0 d t := by
  rcases hd with rfl | rfl
  · exact ⟨pos_one, pos_one_min⟩
  · exact ⟨neg_one, neg_one_min⟩

end MO404618Glue

/-- Two horizontally adjacent north-facing ants first return at time 28.
The dynamics commute with translation, so it suffices to check the two
normalized starts `(0,0),(±1,0)` by kernel computation. -/
theorem OMA.solution : OMA.R_mo_404618_R1.H1 := by
  intro p q h1 h2
  obtain ⟨hr, hn⟩ := MO404618Glue.key (q - p) (MO404618Glue.diff_cases p q h1 h2)
  refine ⟨Set.mem_ofPred.mpr ⟨by norm_num, (MO404618Glue.returns_shift p q 28).2 hr⟩, ?_⟩
  intro t ht
  obtain ⟨ht0, ht⟩ := Set.mem_ofPred.mp ht
  by_contra hlt
  push Not at hlt
  exact hn t hlt ht0 ((MO404618Glue.returns_shift p q t).1 ht)
