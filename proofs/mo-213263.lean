import OMAStatements.S_mo_213263
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

open OMA.S_mo_213263
open scoped BigOperators

namespace OMA.P_mo_213263

variable {d : Nat}

def entry (d i j : Nat) : Option (CyclicFacet d) :=
  if h : i + 1 < j ∧ j + 1 < d + 2 then some ⟨i, j, h.1, h.2⟩ else none

def row (d i : Nat) := (List.range (d + 2)).filterMap (entry d i)

lemma entry_coords {i j : Nat} {f : CyclicFacet d} (h : entry d i j = some f) :
    f.i = i ∧ f.j = j := by
  unfold entry at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  · simp at h

lemma row_first {i : Nat} {f : CyclicFacet d} (h : f ∈ row d i) : f.i = i := by
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h
  exact (entry_coords hj).1

lemma facet_mem (f : CyclicFacet d) : f ∈ allFacets d := by
  change f ∈ (List.range (d + 2)).flatMap (row d)
  refine List.mem_flatMap.mpr ⟨f.i, List.mem_range.mpr (by have := f.hij; have := f.hj; omega), ?_⟩
  refine List.mem_filterMap.mpr ⟨f.j, List.mem_range.mpr (by have := f.hj; omega), ?_⟩
  cases f with
  | mk i j hij hj => simp [entry, hij, hj]

lemma facets_nodup : (allFacets d).Nodup := by
  change ((List.range (d + 2)).flatMap (row d)).Nodup
  refine List.nodup_flatMap.mpr ⟨?_, (List.nodup_range).imp ?_⟩
  · intro i _
    apply List.Nodup.filterMap _ List.nodup_range
    intro j k f hj hk
    exact (entry_coords hj).2.symm.trans (entry_coords hk).2
  · intro i j h f hf hg
    exact h ((row_first hf).symm.trans (row_first hg))

lemma row_length (i : Nat) : (row d i).length = d - 1 - i := by
  rw [row, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  let l := (List.range (d + 2)).filter (fun j => (entry d i j).isSome)
  change l.length = d - 1 - i
  have hn : l.Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hn]
  have hset : l.toFinset = Finset.Ico (i + 2) (d + 1) := by
    ext j
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_Ico]
    unfold entry
    split <;> simp_all <;> omega
  rw [hset, Nat.card_Ico]
  omega

lemma facets_length : (allFacets d).length = d * (d - 1) / 2 := by
  change ((List.range (d + 2)).flatMap (row d)).length = _
  rw [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range (d + 2)).toFinset = Finset.range (d + 2) := by ext j; simp
  rw [hr]
  simp only [row_length]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_range_id,
    ← Finset.sum_range_reflect (fun i : Nat => i) d]
  simp <;> omega

lemma positive_pair (t : Nat → Int) (ht : StrictMono t) (a k : Nat)
    (h₀ : k ≠ a) (h₁ : k ≠ a + 1) :
    0 < (t k - t a) * (t k - t (a + 1)) := by
  by_cases h : k < a
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht h)) (sub_neg.mpr (ht (by omega)))
  · exact mul_pos (sub_pos.mpr (ht (by omega))) (sub_pos.mpr (ht (by omega)))

def indices : List (Fin 4) := [0, 1, 2, 3]

lemma signed_eq (f : CyclicFacet d) :
    signedFaces f = indices.map (fun k => (faceOf f k, faceSign k)) := rfl

def hits (t : Tri2 d) : List (CyclicFacet d × Fin 4) :=
  ((allFacets d) ×ˢ indices).filter (fun p => decide (faceOf p.1 p.2 = t))

def incident (t : Tri2 d) : Finset (CyclicFacet d × Fin 4) := (hits t).toFinset

lemma hits_nodup (t : Tri2 d) : (hits t).Nodup :=
  (facets_nodup.product (by decide : indices.Nodup)).filter _

lemma mem_incident {t : Tri2 d} (p : CyclicFacet d × Fin 4) :
    p ∈ incident t ↔ faceOf p.1 p.2 = t := by
  rcases p with ⟨f, k⟩
  have hk : ∀ k : Fin 4, k ∈ indices := by decide
  simp [incident, hits, facet_mem, hk]

lemma incidence_eq (t : Tri2 d) : incidenceCount d t = (incident t).card := by
  rw [incident, List.toFinset_card_of_nodup (hits_nodup t)]
  simp only [incidenceCount, signed_eq, hits, SProd.sprod, List.product, List.filter_flatMap,
    List.filter_map, List.length_flatMap, List.length_map, Function.comp_def]

lemma sum_selected {α : Type} (p : α → Prop) [DecidablePred p] (g : α → Int) (l : List α) :
    (l.map (fun x => if p x then g x else 0)).sum =
      ((l.filter (fun x => decide (p x))).map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

lemma boundary_eq (c : CyclicFacet d → Int) (t : Tri2 d) :
    boundary3 d c t = ∑ p ∈ incident t, faceSign p.2 * c p.1 := by
  unfold boundary3
  rw [← List.sum_eq_foldl, incident, List.sum_toFinset _ (hits_nodup t), hits, ← sum_selected]
  simp only [signed_eq, SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]

lemma facet_eq {f g : CyclicFacet d} (hi : f.i = g.i) (hj : f.j = g.j) : f = g := by
  cases f; cases g; simp_all

lemma tri_eq {s t : Tri2 d} (ha : s.a = t.a) (hb : s.b = t.b) (hc : s.c = t.c) : s = t := by
  cases s; cases t; simp_all

lemma same_sign {p q : CyclicFacet d × Fin 4}
    (ht : faceOf p.1 p.2 = faceOf q.1 q.2) (hs : faceSign p.2 = faceSign q.2) : p = q := by
  obtain ⟨f, ⟨k, hk⟩⟩ := p
  obtain ⟨g, ⟨l, hl⟩⟩ := q
  have ha := congrArg Tri2.a ht
  have hb := congrArg Tri2.b ht
  have hc := congrArg Tri2.c ht
  have hf := f.hij
  have hg := g.hij
  interval_cases k <;> interval_cases l <;>
    simp only [Prod.fst, Prod.snd, faceOf, faceSign] at ha hb hc hs <;>
    first | omega | exact Prod.ext (show f = g from facet_eq (by omega) (by omega)) rfl

def signIndex (p : CyclicFacet d × Fin 4) : Fin 2 :=
  if faceSign p.2 = 1 then 0 else 1

lemma sign_cases (k : Fin 4) : faceSign k = 1 ∨ faceSign k = -1 := by revert k; decide

lemma incident_bound (t : Tri2 d) : (incident t).card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (s := incident t) (t := Finset.univ)
    signIndex (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro p hp q hq he
  apply same_sign ((mem_incident p |>.mp hp).trans (mem_incident q |>.mp hq).symm)
  unfold signIndex at he
  rcases sign_cases p.2 with h | h <;> rcases sign_cases q.2 with h' | h' <;> simp_all

lemma opposite {p q : CyclicFacet d × Fin 4} (h : p ≠ q)
    (ht : faceOf p.1 p.2 = faceOf q.1 q.2) : faceSign p.2 + faceSign q.2 = 0 := by
  have hn := fun hs => h (same_sign ht hs)
  rcases sign_cases p.2 with h | h <;> rcases sign_cases q.2 with h' | h' <;> simp_all

lemma cycle_const (c : CyclicFacet d → Int) (m : Int) (hc : ∀ f, c f = m) :
    IsRel3Cycle d c := by
  intro t ht
  rw [incidence_eq] at ht
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp (le_antisymm (incident_bound t) ht)
  have hp : p ∈ incident t := by simp [he]
  have hq : q ∈ incident t := by simp [he]
  have ho := opposite hpq ((mem_incident p |>.mp hp).trans (mem_incident q |>.mp hq).symm)
  rw [boundary_eq, he, Finset.sum_insert (by simpa using hpq), Finset.sum_singleton, hc, hc, ← add_mul, ho, zero_mul]

lemma linked {c : CyclicFacet d → Int} (hc : IsRel3Cycle d c) (f g : CyclicFacet d)
    (k l : Fin 4) (ht : faceOf f k = faceOf g l) (hk : faceSign k = 1)
    (hl : faceSign l = -1) : c f = c g := by
  let p : CyclicFacet d × Fin 4 := (f, k)
  let q : CyclicFacet d × Fin 4 := (g, l)
  have hn : p ≠ q := by
    intro he
    have h := congrArg (fun x : CyclicFacet d × Fin 4 => faceSign x.2) he
    change faceSign k = faceSign l at h
    omega
  have hs : ({p, q} : Finset _) ⊆ incident (faceOf f k) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (mem_incident _).mpr rfl
    · obtain rfl := Finset.mem_singleton.mp hx
      exact (mem_incident _).mpr ht.symm
  have he := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_pair hn]; exact incident_bound _)
  have hz := hc (faceOf f k) (by rw [incidence_eq, ← he, Finset.card_pair hn])
  rw [boundary_eq, ← he, Finset.sum_insert (by simpa using hn), Finset.sum_singleton] at hz
  change faceSign k * c f + faceSign l * c g = 0 at hz
  rw [hk, hl] at hz
  simp at hz
  omega

def base (hd : 2 ≤ d) : CyclicFacet d := ⟨0, 2, by decide, by omega⟩

lemma cycle_connected (hd : 2 ≤ d) (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c)
    (f : CyclicFacet d) : c f = c (base hd) := by
  suffices step : ∀ n (g : CyclicFacet d), g.i + g.j = n → c g = c (base hd) from
    step _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨i, j, hij, hj⟩ hn
    change i + j = n at hn
    cases i with
    | zero =>
      by_cases h : j = 2
      · subst j
        rfl
      · let g : CyclicFacet d := ⟨0, j - 1, by omega, by omega⟩
        refine (linked hc g ⟨0, j, hij, hj⟩ 2 3 ?_ rfl rfl).symm.trans
          (ih (g.i + g.j) (by change 0 + (j - 1) < n; omega) g rfl)
        exact tri_eq rfl rfl (by change j - 1 + 1 = j; omega)
    | succ i =>
      let g : CyclicFacet d := ⟨i, j, by omega, hj⟩
      exact (linked hc g ⟨i + 1, j, hij, hj⟩ 0 1 rfl rfl rfl).symm.trans
        (ih (g.i + g.j) (by change i + j < n; omega) g rfl)

end OMA.P_mo_213263

open OMA.P_mo_213263

theorem OMA.solution : type_of% @OMA.S_mo_213263.main := by
  intro d hd
  refine ⟨⟨facets_nodup, facet_mem, facets_length⟩, ?_, ?_, ?_⟩
  · intro t ht f k _
    have hm : StrictMono t := fun ⦃a b⦄ h => ht a b h
    constructor
    · simp only [momentHyperplaneVal, mul_eq_zero, sub_eq_zero, hm.injective.eq_iff, or_assoc]
    · intro h₀ h₁ h₂ h₃
      unfold momentHyperplaneVal
      rw [mul_assoc ((t k - t f.i) * (t k - t (f.i + 1)))]
      exact mul_pos (positive_pair t hm f.i k h₀ h₁) (positive_pair t hm f.j k h₂ h₃)
  · intro t
    rw [incidence_eq]
    exact incident_bound t
  · refine ⟨fun _ => 1, cycle_const _ 1 (fun _ => rfl), ?_, ?_⟩
    · intro c
      constructor
      · intro hc
        refine ⟨c (base hd), fun f => by simpa using cycle_connected hd c hc f, ?_⟩
        intro m hm
        simpa using (hm (base hd)).symm
      · rintro ⟨m, hm, _⟩
        exact cycle_const c m (fun f => by simpa using hm f)
    · simp [pinchDegree, ← List.sum_eq_foldl, List.map_const, List.sum_replicate, facets_length]
