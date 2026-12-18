import OMAStatements.S_mo_434068
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_434068

namespace OMA.P_mo_434068

lemma bracket (p : Nat) (lam : Int) (v : Fin p → Int) (i : Fin p) :
    ((eAct p lam (fAct p v) i - fAct p (eAct p lam v) i) - hAct p lam v i) % (p : Int) = 0 ∧
    ((hAct p lam (eAct p lam v) i - eAct p lam (hAct p lam v) i) - 2 * eAct p lam v i) % (p : Int) = 0 ∧
    ((hAct p lam (fAct p v) i - fAct p (hAct p lam v) i) + 2 * fAct p v i) % (p : Int) = 0 := by
  have hi := i.isLt
  constructor
  · have hef : eAct p lam (fAct p v) i =
        if i.val + 1 < p then ((i.val : Int) + 1) * (lam - i.val) * v i else 0 := by
      unfold eAct fAct
      simp only [Fin.val_mk]
      split_ifs <;> try omega <;> try rfl
      have he : (⟨i.val + 1 - 1, by omega⟩ : Fin p) = i := Fin.ext (by rfl)
      rw [he, Nat.cast_add, Nat.cast_one]
    have hfe : fAct p (eAct p lam v) i = (i.val : Int) * (lam - i.val + 1) * v i := by
      unfold fAct eAct
      simp only [Fin.val_mk]
      split_ifs with h h' <;> try omega
      · have he : (⟨i.val - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
        rw [he, Nat.sub_add_cancel (show 1 ≤ i.val by omega),
          Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
        ring
      · have hz : i.val = 0 := by omega
        simp [hz]
    rw [hef, hfe, hAct]
    split_ifs with h
    · convert Int.zero_emod (p : Int) using 1 <;> ring
    · rw [← Int.dvd_iff_emod_eq_zero]
      refine ⟨(i.val - lam) * v i, ?_⟩
      have hp : (p : Int) = (i.val : Int) + 1 := by omega
      rw [hp]
      ring
  · constructor
    · unfold hAct eAct
      split_ifs
      · simp only [Fin.val_mk, Nat.cast_add, Nat.cast_one]
        ring_nf
        simp
      · simp
    · unfold hAct fAct
      split_ifs with h
      · simp only [Fin.val_mk, Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
        ring_nf
        simp
      · simp

lemma equiv (p a : Nat) (ha : 0 < a) (hap : a < p) (v : Fin p → Int) (i : Fin p) :
    (hAct p ((a : Int) - 1) (d1Map p a v) i -
      d1Map p a (hAct p ((p : Int) - 1 - a) v) i) % (p : Int) = 0 ∧
    fAct p (d1Map p a v) i = d1Map p a (fAct p v) i ∧
    (eAct p ((a : Int) - 1) (d1Map p a v) i -
      d1Map p a (eAct p ((p : Int) - 1 - a) v) i) % (p : Int) = 0 := by
  have hi := i.isLt
  constructor
  · unfold hAct d1Map
    split_ifs with h
    · rw [← Int.dvd_iff_emod_eq_zero]
      refine ⟨-v ⟨i.val - a, by omega⟩, ?_⟩
      push_cast [Nat.cast_sub h]
      ring
    · simp
  · constructor
    · unfold fAct d1Map
      simp only [Fin.val_mk]
      split_ifs <;> try omega <;> try rfl
      apply congrArg v
      apply Fin.ext
      dsimp
      omega
    · unfold eAct d1Map
      simp only [Fin.val_mk]
      split_ifs <;> try omega
      all_goals try (simp only [mul_zero, zero_sub, sub_zero, Int.zero_emod]; done)
      · have hx : (⟨i.val + 1 - a, by omega⟩ : Fin p) =
            ⟨i.val - a + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx, ← Int.dvd_iff_emod_eq_zero]
        refine ⟨-(((i.val - a : Nat) : Int) + 1) * v ⟨i.val - a + 1, by omega⟩, ?_⟩
        push_cast [Nat.cast_sub (show a ≤ i.val by omega)]
        ring
      · have hz : (a : Int) - 1 - i.val = 0 := by omega
        simp [hz]
      · have hz : (p : Int) - 1 - a - ((i.val - a : Nat) : Int) = 0 := by omega
        simp [hz]

lemma shiftKer (p a : Nat) (ha : a ≤ p) (v : Fin p → Int) :
    (∀ i, d1Map p a v i = 0) ↔ ∀ j : Fin p, j.val < p - a → v j = 0 := by
  constructor
  · intro h j hj
    simpa [d1Map, show a ≤ j.val + a by omega] using h ⟨j.val + a, by omega⟩
  · intro h i
    unfold d1Map
    split
    · exact h _ (by change i.val - a < p - a; have := i.isLt; omega)
    · rfl

lemma shiftIm (p a : Nat) (v : Fin p → Int) :
    (∀ j : Fin p, j.val < a → v j = 0) ↔ ∃ w, d1Map p a w = v := by
  constructor
  · intro h
    refine ⟨fun j => if hj : j.val + a < p then v ⟨j.val + a, hj⟩ else 0, ?_⟩
    funext i
    have := i.isLt
    unfold d1Map
    simp only [Fin.val_mk]
    split_ifs with h1 h2
    · apply congrArg v
      apply Fin.ext
      dsimp
      omega
    · omega
    · exact (h i (by omega)).symm
  · rintro ⟨w, rfl⟩ j hj
    simp [d1Map, show ¬ a ≤ j.val by omega]

lemma quotientExact (p r : Nat) (hr2 : r < p) :
    let lam : Int := (r : Int) - 1
    (∀ (v : Fin p → Int) (i : Fin r),
        hAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (hAct p lam v) i ∧
        fAct r (projMap p r (by omega) v) i = projMap p r (by omega) (fAct p v) i ∧
        eAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (eAct p lam v) i) ∧
    (∀ u : Fin r → Int, ∃ v : Fin p → Int, projMap p r (by omega) v = u) ∧
    (∀ v : Fin p → Int,
        (∀ i, projMap p r (by omega) v i = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v i
    have := i.isLt
    refine ⟨rfl, ?_, ?_⟩
    · unfold projMap fAct
      split_ifs <;> rfl
    · unfold projMap eAct
      simp only [Fin.val_mk]
      split_ifs <;> try omega <;> try rfl
      have hz : (r : Int) - 1 - (i.val : Int) = 0 := by omega
      simp [hz]
  · intro u
    refine ⟨fun i => if h : i.val < r then u ⟨i.val, h⟩ else 0, ?_⟩
    funext i
    simp [projMap, i.isLt]
  · intro v
    rw [← shiftIm]
    exact ⟨fun h j hj => h ⟨j.val, hj⟩, fun h i => h ⟨i.val, by omega⟩ i.isLt⟩

lemma sumRep (g : Nat → Int) (n : Nat) : intSum g n = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, Finset.sum_range_succ, ih]

lemma parity (n m : Nat) (Z : Nat → Fin n → Int) (k : Fin n)
    (h : ∀ idx, idx < m → intSum (fun j => if hj : j < n then Z idx ⟨j, hj⟩ else 0) n % 2 = 0) :
    ¬ ∃ c : Nat → Int, ∀ j : Fin n, intSum (fun idx => c idx * Z idx j) m = simpleClass n k j := by
  rintro ⟨c, hc⟩
  let E (idx j : Nat) : Int := if hj : j < n then Z idx ⟨j, hj⟩ else 0
  have eqn : (∑ idx ∈ Finset.range m, c idx * ∑ j ∈ Finset.range n, E idx j) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ j ∈ Finset.range n, (if j = k.val then (1 : Int) else 0)
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      simpa [E, hj', sumRep, simpleClass, Fin.ext_iff] using hc ⟨j, hj'⟩
    · simp [Finset.sum_ite_eq', Finset.mem_range, k.isLt]
  have hd : (2 : Int) ∣ ∑ idx ∈ Finset.range m, c idx * ∑ j ∈ Finset.range n, E idx j := by
    apply Finset.dvd_sum
    intro idx hi
    apply dvd_mul_of_dvd_right
    rw [Int.dvd_iff_emod_eq_zero, ← sumRep]
    exact h idx (Finset.mem_range.mp hi)
  rw [eqn] at hd
  norm_num at hd

lemma alternating (n : Nat) (k j : Fin n) :
    intSum (fun s => if hs : k.val + s < n then altOne s * openChainVerma n ⟨k.val + s, hs⟩ j else 0)
      (n - k.val) = simpleClass n k j := by
  let g (s : Nat) : Int := if hs : k.val + s < n then altOne s * openChainVerma n ⟨k.val + s, hs⟩ j else 0
  let d (x : Nat) : Int := if j.val = x then 1 else 0
  have step (t : Nat) (ht : t ≤ n - k.val) :
      intSum g t = d k.val - altOne t * d (k.val + t) := by
    induction t with
    | zero => simp [intSum, altOne]
    | succ t ih =>
      have hk := k.isLt
      have hkt : k.val + t < n := by omega
      have hs : altOne (t + 1) = -altOne t := by
        unfold altOne
        split_ifs <;> omega
      rw [intSum, ih (by omega), hs, show k.val + (t + 1) = k.val + t + 1 by omega]
      simp only [g, dif_pos hkt, openChainVerma]
      change d k.val - altOne t * d (k.val + t) + altOne t * (d (k.val + t) + d (k.val + t + 1)) = _
      ring
  have hj := j.isLt
  have hk := k.isLt
  have hz : d (k.val + (n - k.val)) = 0 := if_neg (by omega)
  change intSum g _ = _
  rw [step _ (by omega), hz, mul_zero, sub_zero]
  simp [d, simpleClass, Fin.ext_iff]

end OMA.P_mo_434068

open OMA.P_mo_434068

theorem OMA.solution : type_of% @OMA.S_mo_434068.main := by
  refine ⟨bracket, ?_, parity, alternating⟩
  intro p r hr1 hr2
  obtain ⟨hq, hs, he⟩ := quotientExact p r hr2
  refine ⟨equiv p r (by omega) hr2, ?_, hq, hs, he, ?_, ?_⟩
  · have h₁ : ((p - r : Nat) : Int) - 1 = (p : Int) - 1 - (r : Int) := by omega
    have h₂ : (p : Int) - 1 - ((p - r : Nat) : Int) = (r : Int) - 1 := by omega
    have hd (v : Fin p → Int) : d2Map p r v = d1Map p (p - r) v := by
      funext j
      unfold d2Map d1Map
      split_ifs <;> rfl
    simpa only [h₁, h₂, hd] using equiv p (p - r) (by omega) (by omega)
  · intro w
    change (∀ i, d1Map p r w i = 0) ↔ ∃ v, d1Map p (p - r) v = w
    rw [shiftKer p r (by omega), ← shiftIm]
  · intro v
    change (∀ i, d1Map p (p - r) v i = 0) ↔ ∃ w, d1Map p r w = v
    rw [shiftKer p (p - r) (by omega), ← shiftIm, show p - (p - r) = r by omega]
