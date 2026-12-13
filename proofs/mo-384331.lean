import OMAStatements.S_mo_384331
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_384331

namespace OMA.P_mo_384331

lemma pairInter {n : ℕ} {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∉ s) : s ∩ {x, y} = {x} := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl | rfl⟩
    · rfl
    · exact (hy hz).elim
  · rintro rfl
    exact ⟨hx, Or.inl rfl⟩

def pairVertex {n : ℕ} (x y : Fin n) (h : x ≠ y) : Vertex n :=
  ⟨{x, y}, Finset.card_eq_two.mpr ⟨x, y, h, rfl⟩⟩

lemma adjPair {n : ℕ} (S : Vertex n) {x y : Fin n} (hx : x ∈ S.val)
    (hy : y ∉ S.val) (h : x ≠ y) :
    (johnsonGraph n).Adj S (pairVertex x y h) := by
  change (S.val ∩ {x, y}).card = 1
  rw [pairInter hx hy, Finset.card_singleton]

def neighborOfPair {n : ℕ} (S : Vertex n) (p : ↥S.val × ↥(S.valᶜ)) :
    (johnsonGraph n).neighborSet S := by
  have hy : p.2.val ∉ S.val := Finset.mem_compl.mp p.2.property
  have h : p.1.val ≠ p.2.val := fun e => hy (e ▸ p.1.property)
  exact ⟨pairVertex p.1.val p.2.val h, adjPair S p.1.property hy h⟩

lemma neighborOfPair_bijective {n : ℕ} (S : Vertex n) :
    Function.Bijective (neighborOfPair S) := by
  constructor
  · intro p q h
    have hp : p.2.val ∉ S.val := Finset.mem_compl.mp p.2.property
    have hq : q.2.val ∉ S.val := Finset.mem_compl.mp q.2.property
    have he : ({p.1.val, p.2.val} : Finset (Fin n)) = {q.1.val, q.2.val} :=
      congrArg (fun T : (johnsonGraph n).neighborSet S => T.val.val) h
    have hx : p.1.val = q.1.val := by
      have hm : p.1.val ∈ ({q.1.val, q.2.val} : Finset (Fin n)) := by
        rw [← he]
        simp
      rcases Finset.mem_insert.mp hm with e | hm
      · exact e
      · have e := Finset.mem_singleton.mp hm
        exact (hq (e ▸ p.1.property)).elim
    have hy : p.2.val = q.2.val := by
      have hm : p.2.val ∈ ({q.1.val, q.2.val} : Finset (Fin n)) := by
        rw [← he]
        simp
      rcases Finset.mem_insert.mp hm with e | hm
      · exact (hp (e.symm ▸ q.1.property)).elim
      · exact Finset.mem_singleton.mp hm
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  · rintro ⟨T, hT⟩
    change (S.val ∩ T.val).card = 1 at hT
    have hi : (T.val ∩ S.val).card = 1 := by rwa [Finset.inter_comm]
    have hd := Finset.card_sdiff_add_card_inter T.val S.val
    have hd' : (T.val \ S.val).card = 1 := by
      rw [hi, T.property] at hd
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hT
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd'
    have hx' : x ∈ S.val ∩ T.val := by rw [hx]; simp
    have hy' : y ∈ T.val \ S.val := by rw [hy]; simp
    obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx'
    obtain ⟨hyT, hyS⟩ := Finset.mem_sdiff.mp hy'
    have hxy : x ≠ y := fun e => hyS (e ▸ hxS)
    refine ⟨(⟨x, hxS⟩, ⟨y, Finset.mem_compl.mpr hyS⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change ({x, y} : Finset (Fin n)) = T.val
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxT
      · exact hyT
    · rw [T.property, Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩]

lemma shortWalk {n : ℕ} (S T : Vertex n) (hne : S ≠ T) :
    ∃ w : (johnsonGraph n).Walk S T, w.length ≤ 2 := by
  by_cases hadj : (johnsonGraph n).Adj S T
  · exact ⟨hadj.toWalk, by simp [SimpleGraph.Adj.length_toWalk]⟩
  · change (S.val ∩ T.val).card ≠ 1 at hadj
    have hsubS : S.val ∩ T.val ⊆ S.val := Finset.inter_subset_left
    have hsubT : S.val ∩ T.val ⊆ T.val := Finset.inter_subset_right
    have hle := Finset.card_le_card hsubS
    rw [S.property] at hle
    have hneTwo : (S.val ∩ T.val).card ≠ 2 := by
      intro h
      have hS := Finset.eq_of_subset_of_card_le hsubS (by rw [S.property, h])
      have hT := Finset.eq_of_subset_of_card_le hsubT (by rw [T.property, h])
      exact hne (Subtype.ext (hS.symm.trans hT))
    have hempty : S.val ∩ T.val = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [S.property]; decide)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [T.property]; decide)
    have hout {z : Fin n} (hs : z ∈ S.val) (ht : z ∈ T.val) : False := by
      have hz := Finset.mem_inter.mpr ⟨hs, ht⟩
      rw [hempty] at hz
      exact Finset.notMem_empty _ hz
    have hxy : x ≠ y := fun e => hout hx (e.symm ▸ hy)
    have hleft := adjPair S hx (fun hs => hout hs hy) hxy
    have hright : (johnsonGraph n).Adj T (pairVertex x y hxy) := by
      change (T.val ∩ {x, y}).card = 1
      rw [show ({x, y} : Finset (Fin n)) = {y, x} by ext; simp [or_comm]]
      rw [pairInter hy (fun ht => hout hx ht), Finset.card_singleton]
    exact ⟨.cons hleft (.cons hright.symm .nil), by simp⟩

end OMA.P_mo_384331

open OMA.P_mo_384331

theorem OMA.solution : type_of% @OMA.S_mo_384331.main := by
  intro n
  refine ⟨?_, ?_, fun _ => shortWalk⟩
  · simp [Vertex]
  · intro S
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    rw [← Fintype.card_congr (Equiv.ofBijective (neighborOfPair S) (neighborOfPair_bijective S))]
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
      Fintype.card_fin, S.property]
