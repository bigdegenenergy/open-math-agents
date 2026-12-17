import OMAStatements.S_mo_472444
import Mathlib

open OMA.S_mo_472444

namespace OMA.P_mo_472444

open SimpleGraph

lemma adjOf {p q : ℝ × ℝ} (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1) :
    unitDistGraph.Adj p q := h

/-! Part 1 -/

lemma no4' (u1 u2 v1 v2 w1 w2 : ℝ) (h1 : u1 ^ 2 + u2 ^ 2 = 1) (h2 : v1 ^ 2 + v2 ^ 2 = 1)
    (h3 : w1 ^ 2 + w2 ^ 2 = 1) (h12 : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 = 1)
    (h13 : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 = 1) (h23 : (v1 - w1) ^ 2 + (v2 - w2) ^ 2 = 1) :
    False := by
  have p12 : u1 * v1 + u2 * v2 = 1 / 2 := by linear_combination (h1 + h2 - h12) / 2
  have p13 : u1 * w1 + u2 * w2 = 1 / 2 := by linear_combination (h1 + h3 - h13) / 2
  have p23 : v1 * w1 + v2 * w2 = 1 / 2 := by linear_combination (h2 + h3 - h23) / 2
  have e1 : (u1 * v2 - u2 * v1) / 2 = (w1 * v2 - w2 * v1) + (u1 * w2 - u2 * w1) / 2 := by
    linear_combination (-(u1 * v2 - u2 * v1)) * p13 + (w1 * v2 - w2 * v1) * h1 +
      (u1 * w2 - u2 * w1) * p12
  have e2 : (u1 * v2 - u2 * v1) / 2 = (w1 * v2 - w2 * v1) / 2 + (u1 * w2 - u2 * w1) := by
    linear_combination (-(u1 * v2 - u2 * v1)) * p23 + (w1 * v2 - w2 * v1) * p12 +
      (u1 * w2 - u2 * w1) * h2
  have s1 : (u1 * v2 - u2 * v1) ^ 2 = 3 / 4 := by
    linear_combination (v1 ^ 2 + v2 ^ 2) * h1 + h2 - (u1 * v1 + u2 * v2 + 1 / 2) * p12
  have s2 : (w1 * v2 - w2 * v1) ^ 2 = 3 / 4 := by
    linear_combination (v1 ^ 2 + v2 ^ 2) * h3 + h2 - (v1 * w1 + v2 * w2 + 1 / 2) * p23
  have h : w1 * v2 - w2 * v1 = (u1 * v2 - u2 * v1) / 3 := by linarith
  rw [h] at s2
  nlinarith [s1, s2]

lemma no4 (p0 p1 p2 p3 : ℝ × ℝ) (h01 : unitDistGraph.Adj p0 p1) (h02 : unitDistGraph.Adj p0 p2)
    (h03 : unitDistGraph.Adj p0 p3) (h12 : unitDistGraph.Adj p1 p2)
    (h13 : unitDistGraph.Adj p1 p3) (h23 : unitDistGraph.Adj p2 p3) : False := by
  change (p0.1 - p1.1) ^ 2 + (p0.2 - p1.2) ^ 2 = 1 at h01
  change (p0.1 - p2.1) ^ 2 + (p0.2 - p2.2) ^ 2 = 1 at h02
  change (p0.1 - p3.1) ^ 2 + (p0.2 - p3.2) ^ 2 = 1 at h03
  change (p1.1 - p2.1) ^ 2 + (p1.2 - p2.2) ^ 2 = 1 at h12
  change (p1.1 - p3.1) ^ 2 + (p1.2 - p3.2) ^ 2 = 1 at h13
  change (p2.1 - p3.1) ^ 2 + (p2.2 - p3.2) ^ 2 = 1 at h23
  exact no4' (p1.1 - p0.1) (p1.2 - p0.2) (p2.1 - p0.1) (p2.2 - p0.2) (p3.1 - p0.1) (p3.2 - p0.2)
    (by linear_combination h01) (by linear_combination h02) (by linear_combination h03)
    (by linear_combination h12) (by linear_combination h13) (by linear_combination h23)

lemma cliqueFree4 : unitDistGraph.CliqueFree 4 := by
  intro t ht
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 ht.card_eq
  have hc := ht.isClique
  exact no4 a b c d (hc (by simp) (by simp) hab) (hc (by simp) (by simp) hac)
    (hc (by simp) (by simp) had) (hc (by simp) (by simp) hbc) (hc (by simp) (by simp) hbd)
    (hc (by simp) (by simp) hcd)

lemma triangle : ∃ f : Fin 3 → ℝ × ℝ, ∀ i j : Fin 3, i ≠ j → unitDistGraph.Adj (f i) (f j) := by
  have ha : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h01 : unitDistGraph.Adj ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) := adjOf (by norm_num)
  have h02 : unitDistGraph.Adj ((0 : ℝ), (0 : ℝ)) ((1 : ℝ) / 2, Real.sqrt 3 / 2) :=
    adjOf (by dsimp only; linear_combination ha / 4)
  have h12 : unitDistGraph.Adj ((1 : ℝ), (0 : ℝ)) ((1 : ℝ) / 2, Real.sqrt 3 / 2) :=
    adjOf (by dsimp only; linear_combination ha / 4)
  refine ⟨![((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((1 : ℝ) / 2, Real.sqrt 3 / 2)], ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h01 | exact h02 | exact h12
    | exact h01.symm | exact h02.symm | exact h12.symm

/-! Part 2 -/

noncomputable def mP : Fin 7 → ℝ × ℝ :=
  ![((0 : ℝ), (0 : ℝ)),
    (Real.sqrt 11 / 4 - Real.sqrt 3 / 12, 1 / 4 + Real.sqrt 3 * Real.sqrt 11 / 12),
    (Real.sqrt 11 / 4 + Real.sqrt 3 / 12, 1 / 4 - Real.sqrt 3 * Real.sqrt 11 / 12),
    (Real.sqrt 11 / 2, 1 / 2),
    (Real.sqrt 11 / 4 - Real.sqrt 3 / 12, -1 / 4 - Real.sqrt 3 * Real.sqrt 11 / 12),
    (Real.sqrt 11 / 4 + Real.sqrt 3 / 12, -1 / 4 + Real.sqrt 3 * Real.sqrt 11 / 12),
    (Real.sqrt 11 / 2, -1 / 2)]

lemma fin3 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ y → w ≠ z → w = x := by
  intro x y z w
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp

lemma moser : ¬ Nonempty ((unitDistGraph.comap mP).Coloring (Fin 3)) := by
  rintro ⟨C⟩
  have ha : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  set a := Real.sqrt 3
  set b := Real.sqrt 11
  have A : ∀ i j : Fin 7, unitDistGraph.Adj (mP i) (mP j) → C i ≠ C j := fun i j h => C.valid h
  have c01 := A 0 1 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c02 := A 0 2 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c12 := A 1 2 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 36 + 1 / 36) * ha + (1 / 12) * hb))
  have c13 := A 1 3 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c23 := A 2 3 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c04 := A 0 4 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c05 := A 0 5 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c45 := A 4 5 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 36 + 1 / 36) * ha + (1 / 12) * hb))
  have c46 := A 4 6 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c56 := A 5 6 (adjOf (by
    simp only [mP, Matrix.cons_val]
    linear_combination (b ^ 2 / 144 + 1 / 144) * ha + (1 / 12) * hb))
  have c36 := A 3 6 (adjOf (by
    simp only [mP, Matrix.cons_val]
    ring))
  have e3 := fin3 (C 0) (C 1) (C 2) (C 3) c01 c02 c12 (Ne.symm c13) (Ne.symm c23)
  have e6 := fin3 (C 0) (C 4) (C 5) (C 6) c04 c05 c45 (Ne.symm c46) (Ne.symm c56)
  exact c36 (e3.trans e6.symm)

lemma no3 : ¬ Nonempty (unitDistGraph.Coloring (Fin 3)) := by
  rintro ⟨C⟩
  exact moser ⟨Coloring.mk (fun i => C (mP i)) (fun h => C.valid h)⟩

/-! Part 3 -/

noncomputable def bj (p : ℝ × ℝ) : ℤ := ⌊5 * p.2 / 3⌋
noncomputable def bi (p : ℝ × ℝ) : ℤ := ⌊5 * p.1 / 4 - (bj p : ℝ) / 3⌋
noncomputable def col7 (p : ℝ × ℝ) : ZMod 7 := ((bi p + 5 * bj p : ℤ) : ZMod 7)

lemma key (d e : ℤ) (U V : ℝ) (hU1 : (d : ℝ) + e / 3 - 1 < U) (hU2 : U < d + e / 3 + 1)
    (hV1 : (e : ℝ) - 1 < V) (hV2 : V < e + 1) (h7 : (7 : ℤ) ∣ d + 5 * e)
    (h : 16 / 25 * U ^ 2 + 9 / 25 * V ^ 2 = 1) : False := by
  have he1 : e ≤ 2 := by
    by_contra hc
    push_neg at hc
    have : (3 : ℝ) ≤ e := by exact_mod_cast hc
    nlinarith [sq_nonneg U]
  have he2 : -2 ≤ e := by
    by_contra hc
    push_neg at hc
    have : (e : ℝ) ≤ -3 := by exact_mod_cast (show e ≤ -3 by omega)
    nlinarith [sq_nonneg U]
  have hd1 : d ≤ 2 := by
    by_contra hc
    push_neg at hc
    have : (3 : ℝ) ≤ d := by exact_mod_cast hc
    have : (-2 : ℝ) ≤ e := by exact_mod_cast he2
    nlinarith [sq_nonneg V]
  have hd2 : -2 ≤ d := by
    by_contra hc
    push_neg at hc
    have : (d : ℝ) ≤ -3 := by exact_mod_cast (show d ≤ -3 by omega)
    have : (e : ℝ) ≤ 2 := by exact_mod_cast he1
    nlinarith [sq_nonneg V]
  interval_cases d <;> interval_cases e
  all_goals first
    | omega
    | (norm_num at hU1 hU2 hV1 hV2; nlinarith [sq_nonneg U, sq_nonneg V])

noncomputable def C7 : unitDistGraph.Coloring (ZMod 7) :=
  Coloring.mk col7 (by
    intro p q hpq hcol
    change (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 at hpq
    have h7 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 7).1 hcol
    push_cast at h7
    have hp1 := Int.floor_le (5 * p.2 / 3)
    have hp2 := Int.lt_floor_add_one (5 * p.2 / 3)
    have hq1 := Int.floor_le (5 * q.2 / 3)
    have hq2 := Int.lt_floor_add_one (5 * q.2 / 3)
    have hp3 := Int.floor_le (5 * p.1 / 4 - (bj p : ℝ) / 3)
    have hp4 := Int.lt_floor_add_one (5 * p.1 / 4 - (bj p : ℝ) / 3)
    have hq3 := Int.floor_le (5 * q.1 / 4 - (bj q : ℝ) / 3)
    have hq4 := Int.lt_floor_add_one (5 * q.1 / 4 - (bj q : ℝ) / 3)
    change ((bj p : ℤ) : ℝ) ≤ _ at hp1
    change _ < ((bj p : ℤ) : ℝ) + 1 at hp2
    change ((bj q : ℤ) : ℝ) ≤ _ at hq1
    change _ < ((bj q : ℤ) : ℝ) + 1 at hq2
    change ((bi p : ℤ) : ℝ) ≤ _ at hp3
    change _ < ((bi p : ℤ) : ℝ) + 1 at hp4
    change ((bi q : ℤ) : ℝ) ≤ _ at hq3
    change _ < ((bi q : ℤ) : ℝ) + 1 at hq4
    refine key (bi q - bi p) (bj q - bj p) (5 * q.1 / 4 - 5 * p.1 / 4)
      (5 * q.2 / 3 - 5 * p.2 / 3) ?_ ?_ ?_ ?_ ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · have : bi q - bi p + 5 * (bj q - bj p) = (bi q + 5 * bj q) - (bi p + 5 * bj p) := by ring
      rw [this]; exact h7
    · linear_combination hpq)

/-! Part 4 -/

lemma glue {V : Type} (G : SimpleGraph V) (A B : Set V) (k : Nat)
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hedge : ∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hcl : ∀ u v : V, u ∈ A ∩ B → v ∈ A ∩ B → u ≠ v → G.Adj u v)
    (hA : Nonempty ((G.induce A).Coloring (Fin k)))
    (hB : Nonempty ((G.induce B).Coloring (Fin k))) : Nonempty (G.Coloring (Fin k)) := by
  classical
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  have injB : ∀ u v (hu : u ∈ A ∩ B) (hv : v ∈ A ∩ B),
      cB ⟨u, hu.2⟩ = cB ⟨v, hv.2⟩ → u = v := by
    intro u v hu hv h
    by_contra hne
    exact cB.valid (show (G.induce B).Adj ⟨u, hu.2⟩ ⟨v, hv.2⟩ from hcl u v hu hv hne) h
  let S : Set (Fin k) := {γ | ∃ v, ∃ h : v ∈ A ∩ B, cB ⟨v, h.2⟩ = γ}
  let f : Fin k → Fin k := fun γ =>
    if h : ∃ v, ∃ h : v ∈ A ∩ B, cB ⟨v, h.2⟩ = γ then
      cA ⟨h.choose, h.choose_spec.choose.1⟩ else γ
  have hf : ∀ v (h : v ∈ A ∩ B), f (cB ⟨v, h.2⟩) = cA ⟨v, h.1⟩ := by
    intro v h
    have hex : ∃ w, ∃ h' : w ∈ A ∩ B, cB ⟨w, h'.2⟩ = cB ⟨v, h.2⟩ := ⟨v, h, rfl⟩
    have e : f (cB ⟨v, h.2⟩) = cA ⟨hex.choose, hex.choose_spec.choose.1⟩ := dif_pos hex
    rw [e]
    have := injB _ _ hex.choose_spec.choose h hex.choose_spec.choose_spec
    exact congrArg cA (Subtype.ext this)
  have hinj : Set.InjOn f S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [hf u hu, hf v hv] at h
    have : u = v := by
      by_contra hne
      exact cA.valid (show (G.induce A).Adj ⟨u, hu.1⟩ ⟨v, hv.1⟩ from hcl u v hu hv hne) h
    subst this
    rfl
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (by simp) (fun x _ => by simp) hinj
  let g' : Fin k → Fin k := fun γ => (g γ : Fin k)
  have g'inj : Function.Injective g' := fun a b h => g.injective (Subtype.ext h)
  have hg' : ∀ v (h : v ∈ A ∩ B), g' (cB ⟨v, h.2⟩) = cA ⟨v, h.1⟩ := fun v h => by
    rw [← hf v h]
    exact hg _ ⟨v, h, rfl⟩
  let col : V → Fin k := fun v =>
    if hv : v ∈ A then cA ⟨v, hv⟩ else g' (cB ⟨v, (hcov v).resolve_left hv⟩)
  have e1 : ∀ v (hv : v ∈ A), col v = cA ⟨v, hv⟩ := fun v hv => dif_pos hv
  have e2 : ∀ v (hv : v ∉ A), col v = g' (cB ⟨v, (hcov v).resolve_left hv⟩) :=
    fun v hv => dif_neg hv
  have key2 : ∀ u v, G.Adj u v → u ∈ A → v ∉ A → col u ≠ col v := by
    intro u v huv hu hv
    have hB' : u ∈ B ∧ v ∈ B := by
      rcases hedge u v huv with h | h
      · exact absurd h.2 hv
      · exact h
    rw [e1 u hu, e2 v hv, ← hg' u ⟨hu, hB'.1⟩]
    intro h
    exact cB.valid (show (G.induce B).Adj ⟨u, hB'.1⟩ ⟨v, hB'.2⟩ from huv) (g'inj h)
  refine ⟨Coloring.mk col ?_⟩
  intro u v huv
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · rw [e1 u hu, e1 v hv]
    exact cA.valid (show (G.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
  · exact key2 u v huv hu hv
  · exact (key2 v u huv.symm hv hu).symm
  · rw [e2 u hu, e2 v hv]
    intro h
    exact cB.valid (show (G.induce B).Adj ⟨u, (hcov u).resolve_left hu⟩
      ⟨v, (hcov v).resolve_left hv⟩ from huv) (g'inj h)

lemma crit (n k : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hG : ¬ Nonempty (G.Coloring (Fin k)))
    (hc : Nonempty ((G.induce {u : Fin n | u ≠ v}).Coloring (Fin k))) :
    k ≤ (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card := by
  classical
  obtain ⟨c⟩ := hc
  by_contra hlt
  push_neg at hlt
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  let N := Finset.univ.filter (fun u : Fin n => G.Adj v u)
  let φ : Fin n → Fin k := fun u => if h : u ≠ v then c ⟨u, h⟩ else ⟨0, hk⟩
  have hcard : (N.image φ).card < (Finset.univ : Finset (Fin k)).card := by
    calc (N.image φ).card ≤ N.card := Finset.card_image_le
      _ < k := hlt
      _ = _ := by simp
  obtain ⟨γ, -, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  apply hG
  have hnb : ∀ u (h : u ≠ v), G.Adj v u → c ⟨u, h⟩ ≠ γ := by
    intro u h hadj heq
    apply hγ
    refine Finset.mem_image.2 ⟨u, by simp [N, hadj], ?_⟩
    show (if h : u ≠ v then c ⟨u, h⟩ else ⟨0, hk⟩) = γ
    rw [dif_pos h]
    exact heq
  let col : Fin n → Fin k := fun u => if h : u ≠ v then c ⟨u, h⟩ else γ
  have e1 : col v = γ := dif_neg (not_not.2 rfl)
  have e2 : ∀ u (h : u ≠ v), col u = c ⟨u, h⟩ := fun u h => dif_pos h
  refine ⟨Coloring.mk col ?_⟩
  intro a b hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · rw [ha, hb] at hab
    exact absurd hab (G.irrefl)
  · rw [ha] at hab ⊢
    rw [e1, e2 b hb]
    exact (hnb b hb hab).symm
  · rw [hb] at hab ⊢
    rw [e1, e2 a ha]
    exact hnb a ha hab.symm
  · rw [e2 a ha, e2 b hb]
    exact c.valid (show (G.induce {u : Fin n | u ≠ v}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

end OMA.P_mo_472444

open OMA.P_mo_472444

theorem OMA.solution : type_of% @OMA.S_mo_472444.main := by
  refine ⟨⟨triangle, cliqueFree4⟩, ⟨⟨mP, moser⟩, no3⟩, ⟨⟨C7⟩, ?_⟩, ?_, ?_⟩
  · intro n f
    exact ⟨SimpleGraph.Coloring.mk (fun i => C7 (f i)) (fun h => C7.valid h)⟩
  · intro V G A B k hcov hedge hcl hA hB
    exact glue G A B k hcov hedge hcl hA hB
  · intro n k G _ v hG hc
    exact crit n k G v hG hc
