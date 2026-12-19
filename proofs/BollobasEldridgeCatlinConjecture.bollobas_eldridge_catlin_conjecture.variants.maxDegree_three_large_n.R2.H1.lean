import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2
import Mathlib.Data.Finset.Max

/-! Credit: @bigdegenenergy. -/

open BollobasEldridgeCatlinConjecture

private lemma mate_exists {V : Type} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (hM : M.maxDegree ≤ 1) :
    ∃ m : V → V, Function.Involutive m ∧ ∀ ⦃x y⦄, M.Adj x y → m x = y := by
  classical
  have unique : ∀ {a b c}, M.Adj a b → M.Adj a c → b = c := by
    intro a b c hab hac
    have hcard : (M.neighborFinset a).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (M.degree_le_maxDegree a).trans hM
    exact Finset.card_le_one.mp hcard b (by simpa using hab) c (by simpa using hac)
  let m (x : V) := if h : ∃ y, M.Adj x y then h.choose else x
  have hm : ∀ ⦃x y⦄, M.Adj x y → m x = y := by
    intro x y hxy
    have h : ∃ y, M.Adj x y := ⟨y, hxy⟩
    dsimp only [m]
    rw [dif_pos h]
    exact unique h.choose_spec hxy
  refine ⟨m, ?_, hm⟩
  intro x
  by_cases h : ∃ y, M.Adj x y
  · rw [hm h.choose_spec]
    exact hm h.choose_spec.symm
  · have he : m x = x := dif_neg h
    rw [he, he]

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2.H1 := by
  intro V _ _ G M _ _ hn hG hM
  classical
  obtain ⟨m, hmi, hm⟩ := mate_exists M hM
  let e : Equiv.Perm V := ⟨m, m, hmi, hmi⟩
  let bad (p : Equiv.Perm V) : Finset V :=
    Finset.univ.filter fun x => M.Adj x (m x) ∧ G.Adj (p x) (p (m x))
  have mem_bad (p : Equiv.Perm V) (x : V) :
      x ∈ bad p ↔ M.Adj x (m x) ∧ G.Adj (p x) (p (m x)) := by simp [bad]
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm V)) (fun p => (bad p).card)
    ⟨Equiv.refl V, Finset.mem_univ _⟩
  apply Packs.symm
  refine ⟨p, ?_⟩
  intro x y hxy hpxy
  have hx : m x = y := hm hxy
  have hy : m y = x := hm hxy.symm
  have xbad : x ∈ bad p := (mem_bad p x).2 ⟨hx ▸ hxy, hx ▸ hpxy⟩
  have deg (v : V) : (G.neighborFinset v).card ≤ 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree v).trans hG
  let A := (G.neighborFinset (p y)).map p.symm.toEmbedding
  let B := (G.neighborFinset (p x)).map (p.symm.trans e).toEmbedding
  have hA (v : V) : v ∈ A ↔ G.Adj (p y) (p v) := by
    simp only [A, Finset.mem_map]
    change (∃ w ∈ G.neighborFinset (p y), p.symm w = v) ↔ _
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨p v, by simpa using hv, p.symm_apply_apply v⟩
  have hB (v : V) : v ∈ B ↔ G.Adj (p x) (p (m v)) := by
    simp only [B, Finset.mem_map]
    change (∃ w ∈ G.neighborFinset (p x), m (p.symm w) = v) ↔ _
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hmi (p.symm w), p.apply_symm_apply]
      simpa using hw
    · intro hv
      exact ⟨p (m v), by simpa using hv, by rw [p.symm_apply_apply, hmi]⟩
  have xa : x ∈ A := (hA _).2 hpxy.symm
  have xb : x ∈ B := (hB _).2 (by rw [hx]; exact hpxy)
  let C := insert y (A ∪ B.erase x)
  have cardC : C.card ≤ 6 := by
    have ca : A.card ≤ 3 := by simpa [A] using deg (p y)
    have cb : B.card ≤ 3 := by simpa [B] using deg (p x)
    have cbe := Finset.card_erase_add_one xb
    have cu := Finset.card_union_le A (B.erase x)
    have ci := Finset.card_insert_le y (A ∪ B.erase x)
    change (insert y (A ∪ B.erase x)).card ≤ 6
    omega
  obtain ⟨z, _, hz⟩ : ∃ z ∈ (Finset.univ : Finset V), z ∉ C := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [Finset.card_univ]
    omega
  have zy : z ≠ y := fun h => hz (by simp [C, h])
  have za : z ∉ A := fun h => hz (by simp [C, h])
  have zx : z ≠ x := fun h => za (h ▸ xa)
  have zb : z ∉ B := fun h => hz (by simp [C, h, zx])
  let q := (Equiv.swap x z).trans p
  have qx : q x = p z := by simp [q]
  have qz : q z = p x := by simp [q]
  have qother (v : V) (vx : v ≠ x) (vz : v ≠ z) : q v = p v := by
    simp [q, Equiv.swap_apply_of_ne_of_ne vx vz]
  have qy : q y = p y := qother y hxy.ne.symm zy.symm
  have goodx : ¬ G.Adj (q x) (q (m x)) := by
    rw [qx, hx, qy]
    exact fun h => za ((hA _).2 h.symm)
  have goodz : ¬ G.Adj (q z) (q (m z)) := by
    have mzx : m z ≠ x := fun hh => zy (hmi.injective (hh.trans hy.symm))
    by_cases mzz : m z = z
    · rw [mzz]
      exact fun h => h.ne rfl
    · rw [qz, qother _ mzx mzz]
      exact fun h => zb ((hB _).2 h)
  have sub : bad q ⊆ (bad p).erase x := by
    intro v hv
    obtain ⟨hMv, hGv⟩ := (mem_bad q v).1 hv
    have vx : v ≠ x := fun h => goodx (h ▸ hGv)
    have vz : v ≠ z := fun h => goodz (h ▸ hGv)
    have mvx : m v ≠ x := by
      intro h
      apply goodx
      rw [← h, hmi]
      exact hGv.symm
    have mvz : m v ≠ z := by
      intro h
      apply goodz
      rw [← h, hmi]
      exact hGv.symm
    rw [qother _ vx vz, qother _ mvx mvz] at hGv
    exact Finset.mem_erase.mpr ⟨vx, (mem_bad p v).2 ⟨hMv, hGv⟩⟩
  have small := Finset.card_le_card sub
  have eqc := Finset.card_erase_add_one xbad
  have minc := hp q (Finset.mem_univ q)
  omega
