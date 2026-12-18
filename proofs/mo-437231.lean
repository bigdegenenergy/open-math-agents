import OMAStatements.S_mo_437231
import Mathlib

open OMA.S_mo_437231

namespace OMA.P_mo_437231

lemma sum_sub {n} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih]; ring

lemma sum_mul {n} (f : Fin n → Int) (c : Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih]; ring

lemma pair_right {n} (x y z : Fin n → Int) (c : Int) :
    pair x (vecSub y (vecSmul c z)) = pair x y - c * pair x z := by
  unfold pair
  convert sum_sub (fun i => x i * y i) (fun i => x i * (c * z i)) using 1
  · congr 1; funext i; simp [vecSub, vecSmul]; ring
  · rw [← sum_mul]; congr 2; funext i; ring

lemma pair_left {n} (x y z : Fin n → Int) (c : Int) :
    pair (vecSub x (vecSmul c y)) z = pair x z - c * pair y z := by
  unfold pair
  convert sum_sub (fun i => x i * z i) (fun i => (c * y i) * z i) using 1
  · congr 1; funext i; simp [vecSub, vecSmul]; ring
  · rw [← sum_mul]; congr 2; funext i; ring

lemma pairing_refl {r l} (D : RootDatum r l) (i) (b x : Fin r → Int) :
    pair b (weylRefl D i x) = pair (weylDualRefl D i b) x := by
  simp only [weylRefl, weylDualRefl, pair_right, pair_left]; ring

lemma refl_twice {r l} (D : RootDatum r l) (i) (x : Fin r → Int) :
    weylRefl D i (weylRefl D i x) = x := by
  funext k
  simp only [weylRefl, pair_right, D.pair_diag, vecSub, vecSmul]; ring

def rootRefl {r l} {D : RootDatum r l} (R : FiniteRootSystem D) (b x : Fin r → Int) :=
  vecSub x (vecSmul (pair b x) (R.coroot b))

lemma push_refl {r l} {D : RootDatum r l} (R : FiniteRootSystem D)
    (i) (b x : Fin r → Int) (hb : R.isPos b = true) :
    rootRefl R b (weylRefl D i x) =
      weylRefl D i (rootRefl R (weylDualRefl D i b) x) := by
  have hc := R.coroot_refl i b (Or.inl hb)
  unfold rootRefl
  rw [hc, ← pairing_refl]
  funext k
  simp only [rootRefl, weylRefl, pair_right, D.pair_diag, vecSub, vecSmul]
  ring

lemma shorten {r l} {D : RootDatum r l} (R : FiniteRootSystem D)
    (x : Fin r → Int) (hx : IsDom D x) (w : List (Fin l)) (b : Fin r → Int)
    (hb : R.isPos b = true) (hn : pair b (weylAct D w x) < 0) :
    ∃ v : List (Fin l), v.length < w.length ∧ weylAct D v x = rootRefl R b (weylAct D w x) := by
  induction w generalizing b with
  | nil => exact False.elim (not_lt_of_ge (R.pos_nonneg_dom b x hb hx) hn)
  | cons i w ih =>
    simp only [weylAct] at hn ⊢
    by_cases he : b = D.alpha i
    · subst b
      exact ⟨w, by simp, by rw [rootRefl, R.coroot_simple, ← weylRefl, refl_twice]⟩
    · obtain ⟨v, hv, hv'⟩ := ih _ (R.refl_pos_other i b hb he) (by rwa [← pairing_refl])
      exact ⟨i :: v, by simpa, by rw [push_refl R i b _ hb, ← hv', weylAct]⟩

lemma unique_dom {r l} {D : RootDatum r l} (R : FiniteRootSystem D)
    (x : Fin r → Int) (hx : IsDom D x) (w : List (Fin l))
    (hy : IsDom D (weylAct D w x)) : weylAct D w x = x := by
  induction w using (measure (List.length : List (Fin l) → Nat)).wf.induction with
  | h w ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      by_cases hn : pair (D.alpha i) (weylAct D w x) < 0
      · obtain ⟨v, hv, hv'⟩ := shorten R x hx w _ (R.alpha_pos i) hn
        rw [rootRefl, R.coroot_simple, ← weylRefl, ← weylAct] at hv'
        exact hv'.symm.trans (ih v (by simp_wf; omega) (hv'.symm ▸ hy))
      · have hp := hy i
        simp only [weylAct, weylRefl, pair_right, D.pair_diag] at hp
        have hz : pair (D.alpha i) (weylAct D w x) = 0 := by omega
        have he : weylAct D (i :: w) x = weylAct D w x := by
          funext k; simp [weylAct, weylRefl, hz, vecSub, vecSmul]
        exact he.trans (ih w (by simp_wf) (he ▸ hy))

lemma labels {r l} (D : RootDatum r l) (x y : Fin r → Int) :
    dynkinLabel D x = dynkinLabel D y ↔ IsCentral D (vecSub x y) := by
  have h (i : Fin l) : pair (D.alpha i) (vecSub x y) = pair (D.alpha i) x - pair (D.alpha i) y := by
    have e : vecSmul 1 y = y := by funext k; simp [vecSmul]
    simpa only [Int.one_mul, e] using pair_right (D.alpha i) x y 1
  exact ⟨fun e i => by rw [h, show pair (D.alpha i) x = pair (D.alpha i) y from congrFun e i]; simp,
    fun e => funext fun i => sub_eq_zero.mp ((h i).symm.trans (e i))⟩

abbrev Z2 := Int × Int
abbrev Table := List (Z2 × Z2)

def key (x : Fin 2 → Int) : Z2 := (x 0, x 1)
def vector (p : Z2) := vec2 p.1 p.2
def opp (p : Z2) : Z2 := (-p.1, -p.2)
def signed (T : Table) := T ++ T.map (fun p => (opp p.1, opp p.2))
def cor (T : Table) (p : Z2) : Z2 := ((signed T).lookup p).getD (0, 0)
def pos (T : Table) (p : Z2) : Bool := decide (p ∈ T.map Prod.fst)

lemma key_inj {x y : Fin 2 → Int} (h : key x = key y) : x = y := by
  funext i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

@[simp] lemma key_vector (p : Z2) : key (vector p) = p := by cases p; rfl

lemma vector_key (x : Fin 2 → Int) : vector (key x) = x :=
  key_inj (key_vector _)

lemma pair2 (x y : Fin 2 → Int) : pair x y = x 0 * y 0 + x 1 * y 1 := by
  change 0 + x 0 * y 0 + x 1 * y 1 = _
  rw [zero_add]

def tableSystem {l : Nat} (D : RootDatum 2 l) (T : Table)
    (simple : ∀ i, pos T (key (D.alpha i)) = true ∧ cor T (key (D.alpha i)) = key (D.alphaVee i))
    (positive : ∀ p ∈ T, ∀ x, IsDom D x → 0 ≤ pair (vector p.1) x)
    (disjoint : T.all (fun p => !(pos T (opp p.1))) = true)
    (stable : ∀ i, (signed T).all (fun p => decide
      (cor T (key (weylDualRefl D i (vector p.1))) =
        key (weylRefl D i (vector (cor T p.1))))) = true)
    (perm : ∀ i, T.all (fun p => key (D.alpha i) == p.1 ||
      pos T (key (weylDualRefl D i (vector p.1)))) = true) : FiniteRootSystem D where
  isPos b := pos T (key b)
  coroot b := vector (cor T (key b))
  coroot_simple i := by rw [(simple i).2, vector_key]
  coroot_refl i b hb := by
    have hm : key b ∈ (signed T).map Prod.fst := by
      rcases hb with hb | hb
      · rw [signed, List.map_append]
        exact List.mem_append_left _ (of_decide_eq_true hb)
      · have hm : opp (key b) ∈ T.map Prod.fst := of_decide_eq_true hb
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        apply List.mem_map.mpr
        refine ⟨(opp p.1, opp p.2), List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), ?_⟩
        rw [he]; simp [opp]
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have e := of_decide_eq_true (List.all_eq_true.mp (stable i) p hp)
    rw [he, vector_key] at e
    exact key_inj ((key_vector _).trans e)
  alpha_pos i := (simple i).1
  pos_nonneg_dom b x hb hx := by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (of_decide_eq_true hb : key b ∈ T.map Prod.fst)
    simpa only [he, vector_key] using positive p hp x hx
  pos_neg_disjoint b hb := by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (of_decide_eq_true hb : key b ∈ T.map Prod.fst)
    change pos T (opp (key b)) = false
    have hd := List.all_eq_true.mp disjoint p hp
    simpa [he] using hd
  refl_pos_other i b hb hne := by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (of_decide_eq_true hb : key b ∈ T.map Prod.fst)
    have hh := List.all_eq_true.mp (perm i) p hp
    rw [he, vector_key] at hh
    have h : (key (D.alpha i) == key b) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun e => hne (key_inj e.symm)
    simpa [h] using hh

def glTable : Table := [((1,-1),(1,-1))]
def slTable : Table := [((2,-1),(1,0)),((-1,2),(0,1)),((1,1),(1,1))]
def gTable : Table :=
  [((2,-3),(1,0)),((-1,2),(0,1)),((1,-1),(3,1)),((0,1),(3,2)),((-1,3),(1,1)),((1,0),(2,1))]

def glSystem : FiniteRootSystem gl2Datum := by
  refine tableSystem gl2Datum glTable ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  intro p hp x hx
  have h0 := hx 0
  simp [glTable] at hp
  subst p
  simpa [vector, gl2Datum] using h0

def slSystem : FiniteRootSystem sl3Datum := by
  refine tableSystem sl3Datum slTable ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  intro p hp x hx
  have h0 := hx 0
  have h1 := hx 1
  simp [slTable] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [pair2, vector, sl3Datum, vec2] at h0 h1 ⊢ <;> omega

def gSystem : FiniteRootSystem g2Datum := by
  refine tableSystem g2Datum gTable ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  intro p hp x hx
  have h0 := hx 0
  have h1 := hx 1
  simp [gTable] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [pair2, vector, g2Datum, vec2] at h0 h1 ⊢ <;> omega

lemma nonconj {r l} {D : RootDatum r l} (R : FiniteRootSystem D) {x y : Fin r → Int}
    (hx : IsDom D x) (hy : IsDom D y) (hne : y ≠ x) : ¬ WConjugate D x y := by
  rintro ⟨w, rfl⟩
  exact hne (unique_dom R x hx w hy)

lemma sl_dom (x : Fin 2 → Int) : ∃ w : List (Fin 2), IsDom sl3Datum (weylAct sl3Datum w x) := by
  by_contra! h
  have h0 := h []
  have h1 := h [0]
  have h2 := h [1]
  have h3 := h [0, 1]
  have h4 := h [1, 0]
  have h5 := h [0, 1, 0]
  simp [IsDom, Fin.forall_fin_two, weylAct, weylRefl, sl3Datum, pair2, vecSub, vecSmul, vec2] at h0 h1 h2 h3 h4 h5
  omega

lemma g_dom (x : Fin 2 → Int) : ∃ w : List (Fin 2), IsDom g2Datum (weylAct g2Datum w x) := by
  by_contra! h
  have h0 := h []
  have h1 := h [0]
  have h2 := h [1]
  have h3 := h [0, 1]
  have h4 := h [1, 0]
  have h5 := h [0, 1, 0]
  have h6 := h [1, 0, 1]
  have h7 := h [0, 1, 0, 1]
  have h8 := h [1, 0, 1, 0]
  have h9 := h [0, 1, 0, 1, 0]
  have h10 := h [1, 0, 1, 0, 1]
  have h11 := h [0, 1, 0, 1, 0, 1]
  simp [IsDom, Fin.forall_fin_two, weylAct, weylRefl, g2Datum, pair2, vecSub, vecSmul, vec2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  omega

end OMA.P_mo_437231

open OMA.P_mo_437231

theorem OMA.solution : type_of% @OMA.S_mo_437231.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r l D ⟨R⟩
    refine ⟨fun w x hx hy => unique_dom R x hx w hy, labels D, ?_⟩
    intro hs x y hx hy
    constructor
    · rintro ⟨w, rfl⟩
      rw [unique_dom R x hx w hy]
    · intro h
      have e := hs _ ((labels D x y).mp h)
      exact ⟨[], funext fun i => sub_eq_zero.mp (congrFun e i)⟩

  · have hx : IsDom gl2Datum (vec2 1 0) := by unfold IsDom; decide +kernel
    have hy : IsDom gl2Datum (vec2 2 1) := by unfold IsDom; decide +kernel
    refine ⟨⟨glSystem⟩, ?_, hx, hy, ?_, nonconj glSystem hx hy ?_⟩
    · intro h
      have e := h (vec2 1 1) (by unfold IsCentral; decide +kernel)
      exact (by decide : (1 : Int) ≠ 0) (congrFun e 0)
    · funext i; fin_cases i; rfl
    · intro h; exact (by decide : (2 : Int) ≠ 1) (congrFun h 0)
  · have hx : IsDom sl3Datum (vec2 2 1) := by unfold IsDom; decide +kernel
    have hy : IsDom sl3Datum (vec2 1 2) := by unfold IsDom; decide +kernel
    refine ⟨⟨slSystem⟩, ?_, sl_dom, ?_, hx, hy, ⟨sl3DiagAut, ?_, ?_⟩, nonconj slSystem hx hy ?_⟩
    · intro x h
      have h0 := h 0
      have h1 := h 1
      rw [pair2] at h0 h1
      change 2 * x 0 + (-1) * x 1 = 0 at h0
      change (-1) * x 0 + 2 * x 1 = 0 at h1
      apply key_inj
      change (x 0, x 1) = (0, 0)
      exact Prod.ext (by omega) (by omega)
    · refine ⟨?_, ?_, by decide +kernel⟩
      · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
      · intro i; fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
    · refine ⟨?_, ?_, by decide +kernel⟩
      · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
      · intro i; fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
    · decide +kernel
    · intro h; exact (by decide : (1 : Int) ≠ 2) (congrFun h 0)
  · have hx : IsDom g2Datum (vec2 2 1) := by unfold IsDom; decide +kernel
    have hy : IsDom g2Datum (g2SpecialIsog (vec2 2 1)) := by unfold IsDom; decide +kernel
    refine ⟨⟨gSystem⟩, ?_, g_dom, ?_, ?_, ?_, ?_, hx, hy, rfl, rfl, nonconj gSystem hx hy ?_⟩
    · intro x h
      have h0 := h 0
      have h1 := h 1
      rw [pair2] at h0 h1
      change 2 * x 0 + (-3) * x 1 = 0 at h0
      change (-1) * x 0 + 2 * x 1 = 0 at h1
      apply key_inj
      change (x 0, x 1) = (0, 0)
      exact Prod.ext (by omega) (by omega)
    · intro f h i
      have hc := h.2.2 0 1
      have hi := h.1 0 1
      have hf (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hf (f 0) with h0 | h0 <;> rcases hf (f 1) with h1 | h1
      · exact ((by decide : (0 : Fin 2) ≠ 1) (hi (h0.trans h1.symm))).elim
      · exact (Fin.forall_fin_two (p := fun j => f j = j)).mpr ⟨h0, h1⟩ i
      · rw [h0, h1] at hc
        exact ((by decide : (-1 : Int) ≠ -3) hc).elim
      · exact ((by decide : (0 : Fin 2) ≠ 1) (hi (h0.trans h1.symm))).elim
    · intro x; funext i; fin_cases i <;> rfl
    · intro x; funext i; fin_cases i <;>
        simp [weylRefl, g2SpecialIsog, g2Datum, pair2, vec2, vecSub, vecSmul] <;> ring
    · intro x; funext i; fin_cases i <;>
        simp [weylRefl, g2SpecialIsog, g2Datum, pair2, vec2, vecSub, vecSmul] <;> ring
    · intro h; exact (by decide : (3 : Int) ≠ 2) (congrFun h 0)
