import OMAStatements.S_mo_13364

open OMA.S_mo_13364
open Finset

namespace OMA.P_mo_13364

lemma pair_options {α : Type*} [DecidableEq α] (A : Finset α) (a b c : α)
    (h : A.card = 2) (hs : A ⊆ {a,b,c}) :
    A = {a,b} ∨ A = {b,c} ∨ A = {c,a} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
  have hx := hs (show x ∈ ({x,y} : Finset α) by simp)
  have hy := hs (show y ∈ ({x,y} : Finset α) by simp)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp_all [Finset.pair_comm]

lemma tri {α : Type*} [DecidableEq α] (A B C : Finset α)
    (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (ht : (A ∪ B ∪ C).card = 3) (v : α) :
    (v ∈ A ∨ v ∈ B ∨ v ∈ C) →
    ((v ∈ A ∧ v ∈ B ∧ v ∉ C) ∨
     (v ∈ A ∧ v ∉ B ∧ v ∈ C) ∨ (v ∉ A ∧ v ∈ B ∧ v ∈ C)) := by
  obtain ⟨a,b,c,hab',hac',hbc',he⟩ := card_eq_three.mp ht
  have hA : A ⊆ {a,b,c} := by rw [← he]; exact subset_union_left.trans subset_union_left
  have hB : B ⊆ {a,b,c} := by rw [← he]; exact subset_union_right.trans subset_union_left
  have hC : C ⊆ {a,b,c} := by rw [← he]; exact subset_union_right
  rcases pair_options A a b c ha hA with rfl|rfl|rfl <;>
    rcases pair_options B a b c hb hB with rfl|rfl|rfl <;>
    rcases pair_options C a b c hc hC with rfl|rfl|rfl <;>
    simp_all only [ne_eq, not_true_eq_false, mem_insert, mem_singleton] <;> grind

lemma lower (p : ℕ) (P Q R : Fin p → Finset (Fin (2*p)))
    (hv : Valid P Q R) (π σ : Equiv.Perm (Fin p)) :
    (7*p+1)/2 ≤ cost P Q R π σ := by
  classical
  obtain ⟨⟨hp,dp,cp⟩,⟨hq,dq,cq⟩,⟨hr,dr,cr⟩,npq,npr,nqr⟩ := hv
  let U := fun i => P i ∪ Q (π i) ∪ R (σ i)
  let T := univ.filter fun i => (U i).card = 3
  let S := univ.filter fun i => (U i).card ≠ 3
  have hmin (i : Fin p) : 3 ≤ (U i).card := by
    have hsub : P i ⊆ U i := subset_union_left.trans subset_union_left
    have hsub' : Q (π i) ⊆ U i := subset_union_right.trans subset_union_left
    have hc := card_le_card hsub
    by_contra! h
    have h1 := eq_of_subset_of_card_le hsub (by rw [hp]; omega)
    have h2 := eq_of_subset_of_card_le hsub' (by rw [hq]; omega)
    exact npq i (π i) (h1.trans h2.symm)
  have htri (i : Fin p) (hi : (U i).card = 3) (v : Fin (2*p)) :
      v ∈ U i → ((v ∈ P i ∧ v ∈ Q (π i) ∧ v ∉ R (σ i)) ∨
        (v ∈ P i ∧ v ∉ Q (π i) ∧ v ∈ R (σ i)) ∨
        (v ∉ P i ∧ v ∈ Q (π i) ∧ v ∈ R (σ i))) := by
    intro h
    apply tri _ _ _ (hp i) (hq _) (hr _) (npq _ _) (npr _ _) (nqr _ _) hi v
    simpa [U, or_assoc] using h
  have uniqueP (v : Fin (2*p)) (i j : Fin p) (hi : v ∈ P i) (hj : v ∈ P j) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (dp i j h) hi hj
  have uniqueQ (v : Fin (2*p)) (i j : Fin p) (hi : v ∈ Q (π i)) (hj : v ∈ Q (π j)) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (dq _ _ (fun e => h (π.injective e))) hi hj
  have uniqueR (v : Fin (2*p)) (i j : Fin p) (hi : v ∈ R (σ i)) (hj : v ∈ R (σ j)) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (dr _ _ (fun e => h (σ.injective e))) hi hj
  have cover : S.biUnion U = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨i,hi⟩ := cp v
    obtain ⟨j,hj⟩ := cq v
    obtain ⟨k,hk⟩ := cr v
    have hj' : v ∈ Q (π (π.symm j)) := by simpa using hj
    have hk' : v ∈ R (σ (σ.symm k)) := by simpa using hk
    have hvi : v ∈ U i := by simp [U, hi]
    have hvj : v ∈ U (π.symm j) := by simp [U, hj]
    have hvk : v ∈ U (σ.symm k) := by simp [U, hk]
    by_contra hn
    have ht (l : Fin p) (hl : v ∈ U l) : (U l).card = 3 := by
      by_contra hh
      exact hn (mem_biUnion.mpr ⟨l, by simp [S, hh], hl⟩)
    have h1 := htri i (ht i hvi) v hvi
    have h2 := htri (π.symm j) (ht _ hvj) v hvj
    have h3 := htri (σ.symm k) (ht _ hvk) v hvk
    grind
  have hs : 2*p ≤ ∑ i ∈ S, (U i).card := by
    have h := card_biUnion_le (s := S) (t := U)
    simpa [cover] using h
  have h4 : 4*S.card ≤ ∑ i ∈ S, (U i).card := by
    calc
      4*S.card = ∑ i ∈ S, 4 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => by
        have := hmin i
        have hh : (U i).card ≠ 3 := (mem_filter.mp hi).2
        omega
  have h3 : ∑ i ∈ T, (U i).card = 3*T.card := by
    calc
      _ = ∑ i ∈ T, 3 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = _ := by simp [Nat.mul_comm]
  have hd : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hu : T ∪ S = univ := by ext i; simp [T,S, em]
  have hcard := card_union_of_disjoint hd
  rw [hu] at hcard
  simp at hcard
  have hsum := sum_union (f := fun i => (U i).card) hd
  rw [hu, h3] at hsum
  change (7*p+1)/2 ≤ ∑ i, (U i).card
  omega

def leftE (p q : ℕ) : Fin (2*p) ↪ Fin (2*(p+q)) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (fun x : Fin (2*(p+q)) => x.val) h)⟩

def rightE (p q : ℕ) : Fin (2*q) ↪ Fin (2*(p+q)) :=
  ⟨fun i => ⟨2*p+i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; change 2*p+a.val = 2*p+b.val at this; omega)⟩

def join {p q : ℕ} (A : Fin p → Finset (Fin (2*p))) (B : Fin q → Finset (Fin (2*q))) :
    Fin (p+q) → Finset (Fin (2*(p+q))) :=
  Fin.addCases (fun i => (A i).map (leftE p q)) (fun i => (B i).map (rightE p q))

lemma cross {p q} (A : Finset (Fin (2*p))) (B : Finset (Fin (2*q))) :
    Disjoint (A.map (leftE p q)) (B.map (rightE p q)) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
  obtain ⟨b,hb,he⟩ := mem_map.mp hw
  have h := congrArg Fin.val he
  change 2*p+b.val = a.val at h
  omega

lemma joinPair {p q} {A : Fin p → Finset (Fin (2*p))} {B : Fin q → Finset (Fin (2*q))}
    (ha : IsPairing A) (hb : IsPairing B) : IsPairing (join A B) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [join, ha.1, hb.1]
  · intro i j
    refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b h
    · simpa [join, disjoint_map] using ha.2.1 a b (by intro e; exact h (congrArg (Fin.castAdd q) e))
    · simpa [join] using cross (A a) (B b)
    · simpa [join] using (cross (A b) (B a)).symm
    · simpa [join, disjoint_map] using hb.2.1 a b (by intro e; exact h (congrArg (Fin.natAdd p) e))
  · intro v
    by_cases h : v.val < 2*p
    · obtain ⟨i,hi⟩ := ha.2.2 ⟨v.val,h⟩
      refine ⟨Fin.castAdd q i, ?_⟩
      simp only [join, Fin.addCases_left]
      exact mem_map.mpr ⟨⟨v.val,h⟩,hi,Fin.ext rfl⟩
    · obtain ⟨i,hi⟩ := hb.2.2 ⟨v.val-2*p,by omega⟩
      refine ⟨Fin.natAdd p i, ?_⟩
      simp only [join, Fin.addCases_right]
      exact mem_map.mpr ⟨_,hi,Fin.ext (by change 2*p+(v.val-2*p) = v.val; omega)⟩

lemma joinNe {p q} {A C : Fin p → Finset (Fin (2*p))} {B D : Fin q → Finset (Fin (2*q))}
    (ha : IsPairing A) (hb : IsPairing B) (h1 : ∀ i j, A i ≠ C j) (h2 : ∀ i j, B i ≠ D j) :
    ∀ i j, join A B i ≠ join C D j := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b h
  · exact h1 a b (map_injective (leftE p q) (by simpa only [join, Fin.addCases_left] using h))
  · have hd := cross (A a) (D b)
    simp only [join, Fin.addCases_left, Fin.addCases_right] at h
    rw [← h, disjoint_self] at hd
    have := congrArg Finset.card hd
    simp [ha.1] at this
  · have hd := (cross (C b) (B a)).symm
    simp only [join, Fin.addCases_left, Fin.addCases_right] at h
    rw [← h, disjoint_self] at hd
    have := congrArg Finset.card hd
    simp [hb.1] at this
  · exact h2 a b (map_injective (rightE p q) (by simpa only [join, Fin.addCases_right] using h))

lemma joinValid {p q} {A C E : Fin p → Finset (Fin (2*p))} {B D F : Fin q → Finset (Fin (2*q))}
    (h : Valid A C E) (h' : Valid B D F) : Valid (join A B) (join C D) (join E F) := by
  obtain ⟨ha,hc,he,hac,hae,hce⟩ := h
  obtain ⟨hb,hd,hf,hbd,hbf,hdf⟩ := h'
  exact ⟨joinPair ha hb,joinPair hc hd,joinPair he hf,joinNe ha hb hac hbd,
    joinNe ha hb hae hbf,joinNe hc hd hce hdf⟩

lemma joinCost {p q} (A C E : Fin p → Finset (Fin (2*p))) (B D F : Fin q → Finset (Fin (2*q))) :
    cost (join A B) (join C D) (join E F) 1 1 = cost A C E 1 1 + cost B D F 1 1 := by
  simp [cost, Fin.sum_univ_add, join, ← map_union]

def P2 : Fin 2 → Finset (Fin 4) := ![{0,1},{2,3}]
def Q2 : Fin 2 → Finset (Fin 4) := ![{1,2},{0,3}]
def R2 : Fin 2 → Finset (Fin 4) := ![{0,2},{1,3}]

def P3 : Fin 3 → Finset (Fin 6) := ![{0,1},{3,4},{2,5}]
def Q3 : Fin 3 → Finset (Fin 6) := ![{1,2},{0,3},{4,5}]
def R3 : Fin 3 → Finset (Fin 6) := ![{0,2},{1,4},{3,5}]

lemma base2 : Valid P2 Q2 R2 ∧ cost P2 Q2 R2 1 1 = 7 := by unfold Valid IsPairing; decide
lemma base3 : Valid P3 Q3 R3 ∧ cost P3 Q3 R3 1 1 = 11 := by unfold Valid IsPairing; decide

lemma upper (p : ℕ) (hp : 2 ≤ p) : ∃ P Q R : Fin p → Finset (Fin (2*p)),
    Valid P Q R ∧ cost P Q R 1 1 = (7*p+1)/2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h2 : p = 2
    · subst p; exact ⟨P2,Q2,R2,base2⟩
    by_cases h3 : p = 3
    · subst p; exact ⟨P3,Q3,R3,base3⟩
    have he : p = (p-2)+2 := by omega
    obtain ⟨A,C,E,hv,hc⟩ := ih (p-2) (by omega) (by omega)
    generalize hn : p-2 = n at A C E hv hc he
    subst p
    refine ⟨join A P2,join C Q2,join E R2,joinValid hv base2.1,?_⟩
    rw [joinCost,hc,base2.2]
    omega

end OMA.P_mo_13364

open OMA.P_mo_13364

theorem OMA.solution : type_of% @OMA.S_mo_13364.main := by
  refine ⟨lower,?_⟩
  intro p hp
  obtain ⟨P,Q,R,hv,hc⟩ := upper p hp
  exact ⟨P,Q,R,hv,1,1,hc⟩
