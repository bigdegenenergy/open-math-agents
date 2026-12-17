import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1
import Mathlib

/-!
Each fibre `{p ∈ P i | h p = t}` has at most `4` points, so it embeds in `Fin 4`. Give every
`a ∈ C` the colour `i ↦ (number of v a i inside its fibre)`, one of `4 ^ 4 = 256` colours, and keep
a largest colour class `B` (pigeonhole: `#C ≤ 256 * #B`). Inside `B`, two values in column `i` with
the same height lie in the same fibre and have the same number, so they are equal.
-/

namespace OMA.E101ThinProof

open Classical

lemma pigeon {ι κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (C : Finset ι)
    (col : ι → κ) : ∃ c, C.card ≤ Fintype.card κ * (C.filter (fun a => col a = c)).card := by
  by_contra hne
  push_neg at hne
  have hsum : C.card = ∑ c : κ, (C.filter (fun a => col a = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (col x))
  obtain ⟨c0⟩ := (inferInstance : Nonempty κ)
  have hlt : ∑ c : κ, Fintype.card κ * (C.filter (fun a => col a = c)).card <
      ∑ _c : κ, C.card :=
    Finset.sum_lt_sum_of_nonempty ⟨c0, Finset.mem_univ _⟩ (fun c _ => hne c)
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- The fibre of `h` over `t` inside `P`. -/
noncomputable def fib {α β : Type} (P : Finset α) (h : α → β) (t : β) : Finset α :=
  P.filter (fun p => h p = t)

/-- The number of `p` inside its own fibre (0 if `p ∉ P`). -/
noncomputable def idx {α β : Type} (P : Finset α) (h : α → β)
    (e : (t : β) → fib P h t ↪ Fin 4) (p : α) : Fin 4 :=
  if hp : p ∈ fib P h (h p) then e (h p) ⟨p, hp⟩ else 0

lemma idx_eq {α β : Type} (P : Finset α) (h : α → β) (e : (t : β) → fib P h t ↪ Fin 4)
    (p : α) (t : β) (ht : h p = t) (hp : p ∈ fib P h t) : idx P h e p = e t ⟨p, hp⟩ := by
  subst ht
  unfold idx
  rw [dif_pos hp]

lemma mem_fib {α β : Type} (P : Finset α) (h : α → β) (t : β) (p : α) (hp : p ∈ P)
    (ht : h p = t) : p ∈ fib P h t := by
  unfold fib
  exact Finset.mem_filter.mpr ⟨hp, ht⟩

end OMA.E101ThinProof

open OMA.E101ThinProof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1.H2 := by
  intro ι α β C P h v hv hfib
  have hemb : ∀ (i : Fin 4) (t : β), ∃ _f : fib (P i) h t ↪ Fin 4, True := fun i t =>
    ⟨Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      unfold fib
      convert hfib i t)), trivial⟩
  choose e _ using hemb
  obtain ⟨c, hc⟩ := pigeon C (fun a (i : Fin 4) => idx (P i) h (e i) (v a i))
  have h256 : Fintype.card (Fin 4 → Fin 4) = 256 := by simp
  rw [h256] at hc
  refine ⟨C.filter (fun a => (fun i => idx (P i) h (e i) (v a i)) = c),
    Finset.filter_subset _ _, hc, ?_⟩
  intro i a ha b hb hab
  obtain ⟨haC, hca⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbC, hcb⟩ := Finset.mem_filter.mp hb
  have hpa := mem_fib (P i) h (h (v a i)) (v a i) (hv a haC i) rfl
  have hpb := mem_fib (P i) h (h (v a i)) (v b i) (hv b hbC i) hab.symm
  have e1 := idx_eq (P i) h (e i) (v a i) _ rfl hpa
  have e2 := idx_eq (P i) h (e i) (v b i) _ hab.symm hpb
  have hai : idx (P i) h (e i) (v a i) = idx (P i) h (e i) (v b i) :=
    congrFun (hca.trans hcb.symm) i
  rw [e1, e2] at hai
  exact congrArg Subtype.val ((e i (h (v a i))).injective hai)
