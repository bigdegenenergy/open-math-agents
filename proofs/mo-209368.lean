import OMAStatements.S_mo_209368

open OMA.S_mo_209368

namespace OMA.P_mo_209368

open Finset

def imagePair {n : ℕ} (p : Fin n × Fin n) (σ : Equiv.Perm (Fin n)) :
    Fin n × Fin n :=
  (σ p.1, σ p.2)

def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1.val + 1 = p.2.val

def directedEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val

def distinctPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ≠ p.2

def fiber {n : ℕ} (p q : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => imagePair p σ = q

lemma fiber_card_eq {n : ℕ} (p q r : Fin n × Fin n)
    (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) : (fiber p q).card = (fiber p r).card := by
  have injectivePair (s : Fin n × Fin n) (hs : s.1 ≠ s.2) :
      Function.Injective (fun b : Bool => if b then s.1 else s.2) := by
    intro a b h
    cases a <;> cases b <;> simp_all
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair _ _
    (injectivePair q hq) (injectivePair r hr)
  have h₁ : τ q.1 = r.1 := by simpa using hτ true
  have h₂ : τ q.2 = r.2 := by simpa using hτ false
  apply Finset.card_equiv (Equiv.mulLeft τ)
  intro σ
  unfold fiber
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
  change (σ p.1, σ p.2) = q ↔ (τ (σ p.1), τ (σ p.2)) = r
  rw [Prod.ext_iff, Prod.ext_iff]
  dsimp only
  rw [← h₁, ← h₂, τ.injective.eq_iff, τ.injective.eq_iff]

lemma fiber_card {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ 7)
    (p q : Fin n × Fin n) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (fiber p q).card = (n - 2).factorial := by
  have htotal : (univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ r ∈ distinctPairs n, (fiber p r).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro σ _
    simp [distinctPairs, imagePair, σ.injective.ne hp]
  have huniform : ∑ r ∈ distinctPairs n, (fiber p r).card =
      (distinctPairs n).card * (fiber p q).card := by
    apply Finset.sum_const_nat
    intro r hr
    exact fiber_card_eq p r q (by simpa [distinctPairs] using hr) hq
  rw [huniform, card_univ, Fintype.card_perm, Fintype.card_fin] at htotal
  have hcount : (distinctPairs n).card = n * (n - 1) := by
    interval_cases n <;> decide +kernel
  rw [hcount] at htotal
  interval_cases n <;> norm_num [Nat.factorial] at htotal ⊢ <;> omega

lemma edge_total {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ 7) (p : Fin n × Fin n)
    (hp : p ∈ edges n) :
    (∑ σ : Equiv.Perm (Fin n), if imagePair p σ ∈ directedEdges n then 1 else 0) =
      (directedEdges n).card * (n - 2).factorial := by
  have hp' : p.1.val + 1 = p.2.val := by simpa [edges] using hp
  have hne : p.1 ≠ p.2 := fun h => by simp [h] at hp'
  rw [Finset.sum_boole, ← Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.sum_const_nat
  intro q hq
  have hq' : q.1.val + 1 = q.2.val ∨ q.2.val + 1 = q.1.val := by
    simpa [directedEdges] using hq
  exact fiber_card hn hm p q hne (fun h => by simp [h] at hq')

end OMA.P_mo_209368

open OMA.P_mo_209368

theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n hn hm
  by_cases h : n = 1
  · subst n
    decide +kernel
  have hn' : 2 ≤ n := by omega
  have countEdges : (edges n).card = n - 1 := by
    interval_cases n <;> decide +kernel
  have countDirected : (directedEdges n).card = 2 * (n - 1) := by
    interval_cases n <;> decide +kernel
  calc
    ∑ σ : Equiv.Perm (Fin n), preserved σ =
        ∑ σ : Equiv.Perm (Fin n), ∑ p ∈ edges n,
          if imagePair p σ ∈ directedEdges n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_boole]
      unfold preserved
      congr 1
      ext p
      simp [preserved, edges, directedEdges, imagePair]
    _ = (edges n).card * ((directedEdges n).card * (n - 2).factorial) := by
      rw [Finset.sum_comm]
      exact Finset.sum_const_nat (fun p hp => edge_total hn' hm p hp)
    _ = _ := by
      rw [countEdges, countDirected]
      interval_cases n <;> decide +kernel
