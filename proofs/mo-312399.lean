import OMAStatements.S_mo_312399
import Mathlib

open OMA.S_mo_312399 Finset
open scoped BigOperators

namespace OMA.P_mo_312399

abbrev fiber {a b : ℕ} (q : Fin a → Fin b) (y : Fin b) :=
  univ.filter (fun x => q x = y)

def score (G : DualGraph) (v : Fin G.n) := 2 * G.w v + G.deg v

theorem sumScore (G : DualGraph) : ∑ v, score G v = 2 * ((∑ v, G.w v) + G.m) := by
  have hs := sum_card_fiberwise_eq_card_filter univ univ G.s
  have ht := sum_card_fiberwise_eq_card_filter univ univ G.t
  simp only [mem_univ, filter_true, card_univ, Fintype.card_fin] at hs ht
  simp only [score, DualGraph.deg, sum_add_distrib, ← mul_sum, hs, ht]
  omega

theorem endpoint {a b c d : ℕ} (p : Fin a → Fin b) (q : Fin b → Fin c)
    (p' : Fin d → Fin c) (e : Fin a) (E : {i // i ≠ e} ≃ Fin d)
    (h : ∀ i : {i // i ≠ e}, p' (E i) = q (p i)) (y : Fin c) :
    (fiber p' y).card + (if q (p e) = y then 1 else 0) =
      ∑ v ∈ fiber q y, (fiber p v).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_filter, mem_univ, true_and]
  unfold fiber
  have hb {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
      (∑ x, if P x then (1 : ℕ) else 0) = (univ.filter P).card :=
    sum_boole P univ
  rw [← hb, ← hb]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e]
  rw [add_comm]
  congr 1
  exact (Fintype.sum_equiv E _ _ (fun i => by rw [h i])).symm

theorem contractCore {G H : DualGraph} {e : Fin G.m}
    (q : Fin G.n → Fin H.n) (E : {i // i ≠ e} ≃ Fin H.m)
    (hq : Function.Surjective q) (he : q (G.s e) = q (G.t e))
    (hs : ∀ i : {i // i ≠ e}, H.s (E i) = q (G.s i))
    (ht : ∀ i : {i // i ≠ e}, H.t (E i) = q (G.t i))
    (b : Fin H.n → ℕ)
    (hc : ∀ y, (fiber q y).card + b y = 1 + (if q (G.s e) = y then 1 else 0))
    (hw : ∀ y, H.w y = (∑ v ∈ fiber q y, G.w v) + b y) {g : ℕ}
    (hG : G.IsStable g) :
    (H.IsStable g ∧ H.m + 1 = G.m) ∧
      ((∀ v, 1 ≤ G.w v) → ∀ y, 1 ≤ H.w y) := by
  have hm := Fintype.card_congr ((Equiv.optionSubtypeNe e).symm.trans (E.optionCongr))
  simp only [Fintype.card_fin, Fintype.card_option] at hm
  have pos (y : Fin H.n) : 0 < (fiber q y).card := by
    obtain ⟨x, rfl⟩ := hq y
    exact card_pos.mpr ⟨x, by simp [fiber]⟩
  have localEq (y : Fin H.n) :
      score H y + 2 * (fiber q y).card = (∑ v ∈ fiber q y, score G v) + 2 := by
    have h₁ := endpoint G.s q H.s e E hs y
    have h₂ := endpoint G.t q H.t e E ht y
    rw [← he] at h₂
    simp only [score, DualGraph.deg, sum_add_distrib, ← mul_sum]
    have h₃ := hc y
    have h₄ := hw y
    simp only [fiber] at *
    omega
  have htotal := sum_congr rfl (fun y (_ : y ∈ univ) => localEq y)
  have hcard := sum_fiberwise (univ : Finset (Fin G.n)) q (fun _ => (1 : ℕ))
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hcard
  rw [sum_add_distrib, sum_add_distrib, sumScore] at htotal
  simp only [← mul_sum, fiber, sum_fiberwise, hcard, sumScore, sum_const,
    card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at htotal
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hm.symm⟩, ?_⟩
  · exact Nat.zero_lt_of_lt (q ⟨0, hG.1⟩).isLt
  · intro y z
    obtain ⟨u, rfl⟩ := hq y
    obtain ⟨v, rfl⟩ := hq z
    apply Relation.ReflTransGen.lift' q _ u v (hG.2.1 u v)
    intro x y hxy
    dsimp only [Function.onFun]
    obtain ⟨i, h | h⟩ := hxy
    · by_cases hi : i = e
      · subst i; rw [← h.1, ← h.2, he]
      · exact .single ⟨E ⟨i, hi⟩, Or.inl ⟨(hs _).trans (congrArg q h.1), (ht _).trans (congrArg q h.2)⟩⟩
    · by_cases hi : i = e
      · subst i; rw [← h.1, ← h.2, he]
      · exact .single ⟨E ⟨i, hi⟩, Or.inr ⟨(hs _).trans (congrArg q h.1), (ht _).trans (congrArg q h.2)⟩⟩
  · have := hG.2.2.1
    omega
  · intro y
    have h := sum_le_sum (s := fiber q y) (f := fun _ => 3) (g := score G)
      (fun v _ => hG.2.2.2 v)
    simp only [sum_const, Nat.nsmul_eq_mul] at h
    have := localEq y
    have := pos y
    change 2 < score H y
    omega
  · intro hp y
    have h := sum_le_sum (s := fiber q y) (f := fun _ => 1) (g := G.w)
      (fun v _ => hp v)
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at h
    have := pos y
    rw [hw]
    omega

theorem pairFiber {a b : ℕ} (q : Fin a → Fin b) {s t : Fin a}
    (he : q s = q t)
    (hc : ∀ x y, q x = q y → x = y ∨ (x = s ∧ y = t) ∨ (x = t ∧ y = s)) :
    fiber q (q s) = {s, t} := by
  ext x
  simp only [fiber, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨fun h => (hc x s h).elim Or.inl (fun h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)),
    fun h => h.elim (fun h => congrArg q h) (fun h => (congrArg q h).trans he.symm)⟩

theorem otherFiber {a b : ℕ} (q : Fin a → Fin b) {s t : Fin a}
    (he : q s = q t)
    (hc : ∀ x y, q x = q y → x = y ∨ (x = s ∧ y = t) ∨ (x = t ∧ y = s))
    (x : Fin a) (hx : q x ≠ q s) : fiber q (q x) = {x} := by
  ext v
  simp only [fiber, mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun h => ?_, congrArg q⟩
  rcases hc v x h with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h
  · exact (hx he.symm).elim
  · exact (hx rfl).elim

theorem contraction {G H : DualGraph} {g : ℕ} (hG : G.IsStable g)
    (h : G.ContractsTo H) :
    (H.IsStable g ∧ H.m + 1 = G.m) ∧
      ((∀ v, 1 ≤ G.w v) → ∀ y, 1 ≤ H.w y) := by
  obtain ⟨e, h⟩ := h
  rcases h with ⟨he, Q, E, hE, hw⟩ | ⟨he, q, E, hq, hst, hcoll, hE, hw, hwo⟩
  · refine contractCore (e := e) Q E Q.surjective (congrArg Q he) (fun i => (hE i).1)
      (fun i => (hE i).2) (fun y => if Q (G.s e) = y then 1 else 0) ?_ ?_ hG
    all_goals
      intro y
      obtain ⟨x, rfl⟩ := Q.surjective y
      have hf : fiber Q (Q x) = {x} := by ext z; simp [fiber]
      rw [hf]
    · simp
    · rw [hw]
      by_cases hx : x = G.s e <;> simp [hx, eq_comm]
  · refine contractCore (e := e) q E hq hst (fun i => (hE i).1) (fun i => (hE i).2)
      (fun _ => 0) ?_ ?_ hG
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      by_cases hx : q x = q (G.s e)
      · rw [hx, pairFiber q hst hcoll]; simp [he]
      · rw [otherFiber q hst hcoll x hx]; simp [Ne.symm hx]
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      by_cases hx : q x = q (G.s e)
      · rw [hx, pairFiber q hst hcoll]; simp [hw, he]
      · rw [otherFiber q hst hcoll x hx]
        have hxs : x ≠ G.s e := fun h => hx (congrArg q h)
        have hxt : x ≠ G.t e := fun h => hx ((congrArg q h).trans hst.symm)
        simp [hwo x hxs hxt]

theorem existsContract (G : DualGraph) (e : Fin G.m) : ∃ H, G.ContractsAt e H := by
  let E := Fintype.equivFin {i : Fin G.m // i ≠ e}
  by_cases h : G.s e = G.t e
  · let H : DualGraph := ⟨G.n, _, fun i => G.s (E.symm i), fun i => G.t (E.symm i),
        fun x => if x = G.s e then G.w x + 1 else G.w x⟩
    exact ⟨H, Or.inl ⟨h, Equiv.refl _, E, fun i => by simp [H], fun _ => rfl⟩⟩
  · let Q := Fintype.equivFin {v : Fin G.n // v ≠ G.t e}
    let r (x : Fin G.n) : {v : Fin G.n // v ≠ G.t e} :=
      if hx : x = G.t e then ⟨G.s e, h⟩ else ⟨x, hx⟩
    let q (x : Fin G.n) := Q (r x)
    have qr (x : {v : Fin G.n // v ≠ G.t e}) : q x = Q x := by simp [q, r, x.property]
    let H : DualGraph := ⟨_, _, fun i => q (G.s (E.symm i)), fun i => q (G.t (E.symm i)),
        fun i => if (Q.symm i).1 = G.s e then G.w (G.s e) + G.w (G.t e) else G.w (Q.symm i)⟩
    refine ⟨H, Or.inr ⟨h, q, E, ?_, ?_, ?_, fun i => by simp [H], ?_, ?_⟩⟩
    · intro y
      exact ⟨Q.symm y, (qr _).trans (Q.apply_symm_apply y)⟩
    · simp [q, r, h]
    · intro x y hxy
      have hr := Q.injective hxy
      change r x = r y at hr
      by_cases hx : x = G.t e <;> by_cases hy : y = G.t e <;>
        simp_all [r, Subtype.ext_iff]
    · simp [H, q, r, h]
    · intro x hx ht
      simp [H, q, r, hx, ht]

end OMA.P_mo_312399

open OMA.P_mo_312399

theorem OMA.solution : type_of% @OMA.S_mo_312399.main := by
  intro g hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G hG
    have h := sum_le_sum (s := univ) (f := fun _ => 3) (g := score G)
      (fun v _ => hG.2.2.2 v)
    simp only [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin, sumScore] at h
    have := hG.2.2.1
    omega
  · exact fun G hG => ⟨existsContract G, fun _ h => (contraction hG h).1⟩
  · intro G H hG h
    have hgood : H.IsStable g ∧ ((∀ v, 1 ≤ G.w v) → ∀ y, 1 ≤ H.w y) := by
      induction h with
      | refl => exact ⟨hG, id⟩
      | tail h hj ih =>
        have hc := contraction ih.1 hj
        exact ⟨hc.1.1, hc.2 ∘ ih.2⟩
    exact hgood.2
  · intro G hG h
    obtain ⟨v, hv⟩ := h
    have h := hG.2.2.2 v
    rw [hv] at h
    have hs := card_filter_le (univ : Finset (Fin G.m)) (fun e => G.s e = v)
    have ht := card_filter_le (univ : Finset (Fin G.m)) (fun e => G.t e = v)
    simp only [card_univ, Fintype.card_fin] at hs ht
    unfold DualGraph.deg at h
    omega
  · let G : DualGraph := ⟨2, 2, fun _ => 0, id, fun x => if x = 0 then 0 else g - 1⟩
    refine ⟨G, ⟨by change 0 < 2; decide, ?_, ?_, ?_⟩, rfl, ⟨0, rfl⟩⟩
    · intro u v
      fin_cases u <;> fin_cases v
      · exact .refl
      · exact .single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
      · exact .refl
    · simp [G, Fin.sum_univ_two]; omega
    · have hd₀ : (⟨2, 2, fun _ => 0, id, fun _ => 0⟩ : DualGraph).deg 0 = 3 := by decide
      have hd₁ : (⟨2, 2, fun _ => 0, id, fun _ => 0⟩ : DualGraph).deg 1 = 1 := by decide
      intro v
      fin_cases v
      · change 2 < 0 + G.deg 0
        rw [show G.deg 0 = 3 from hd₀]; decide
      · have hd : G.deg 1 = 1 := hd₁
        change 2 < 2 * (g - 1) + G.deg 1
        omega
  · let G : DualGraph := ⟨1, 0, Fin.elim0, Fin.elim0, fun _ => g⟩
    refine ⟨G, ⟨by change 0 < 1; decide, fun u v => ?_, by simp [G, Nat.add_comm], fun v => ?_⟩, rfl,
      fun _ => by change 1 ≤ g; omega⟩
    · rw [Subsingleton.elim v u]
    · change 2 < 2 * g + G.deg v
      omega
