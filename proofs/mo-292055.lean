import OMAStatements.S_mo_292055
import Mathlib

open OMA.S_mo_292055

namespace OMA.P_mo_292055

theorem sumFin_eq : ∀ (n : Nat) (f : Fin n → Int), sumFin n f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq n, Fin.sum_univ_castSucc]

theorem inter_eq {m : Nat} (u v : NSVec m) :
    inter u v = u 0 * v 0 - ∑ i : Fin m, u i.succ * v i.succ := by
  rw [inter, sumFin_eq]

theorem selfInter_eq {m : Nat} (v : NSVec m) :
    selfInter v = v 0 * v 0 - ∑ i : Fin m, v i.succ * v i.succ := inter_eq v v

theorem inter_comm' {m : Nat} (u v : NSVec m) : inter u v = inter v u := by
  rw [inter_eq, inter_eq, mul_comm (u 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cs {m : Nat} (b d : Fin m → Int) :
    (∑ i, b i * d i) ^ 2 ≤ (∑ i, b i * b i) * (∑ i, d i * d i) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b d
  simpa [sq] using this

theorem sumsq_nonneg {m : Nat} (d : Fin m → Int) : 0 ≤ ∑ i, d i * d i :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (d i))

theorem perp {m : Nat} (H D : NSVec m) (hH : selfInter H > 0) (h0 : inter H D = 0) :
    selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ j, D j = 0) := by
  rw [selfInter_eq] at hH ⊢
  rw [inter_eq] at h0
  have hcs := cs (fun i => H i.succ) (fun i => D i.succ)
  have hβ0 := sumsq_nonneg (fun i => H i.succ)
  have hδ0 := sumsq_nonneg (fun i => D i.succ)
  generalize hB : ∑ i : Fin m, H i.succ * D i.succ = B at hcs h0
  generalize hβ : ∑ i : Fin m, H i.succ * H i.succ = β at hcs hβ0 hH
  generalize hδ : ∑ i : Fin m, D i.succ * D i.succ = δ at hcs hδ0 ⊢
  have hBd : B = H 0 * D 0 := by linarith
  have ha : 0 < H 0 * H 0 := by nlinarith
  have key : H 0 * H 0 * (D 0 * D 0 - δ) ≤ (β - H 0 * H 0) * δ := by
    have : H 0 * H 0 * (D 0 * D 0) = B ^ 2 := by rw [hBd]; ring
    nlinarith
  have hle : D 0 * D 0 - δ ≤ 0 := by
    by_contra hc
    push_neg at hc
    have : 0 < H 0 * H 0 * (D 0 * D 0 - δ) := mul_pos ha hc
    nlinarith
  refine ⟨hle, ?_, ?_⟩
  · intro hz
    have hδz : δ = 0 := by
      have : 0 ≤ (β - H 0 * H 0) * δ := by rw [hz] at key; simpa using key
      nlinarith
    have hd0 : D 0 = 0 := by
      have : D 0 * D 0 = 0 := by linarith
      exact mul_self_eq_zero.1 this
    have hdi : ∀ i : Fin m, D i.succ = 0 := by
      intro i
      rw [← hδ] at hδz
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_self_nonneg (D (Fin.succ i)))).1 hδz i (Finset.mem_univ _)
      exact mul_self_eq_zero.1 this
    intro j
    refine Fin.cases ?_ ?_ j
    · exact hd0
    · exact hdi
  · intro hD
    rw [← hδ]
    simp [hD]

theorem hodge {m : Nat} (H D : NSVec m) (hH : selfInter H > 0) :
    inter H D * inter H D ≥ selfInter H * selfInter D := by
  rw [selfInter_eq] at hH ⊢
  rw [selfInter_eq, inter_eq]
  have hcs := cs (fun i => H i.succ) (fun i => D i.succ)
  have hβ0 := sumsq_nonneg (fun i => H i.succ)
  have hδ0 := sumsq_nonneg (fun i => D i.succ)
  generalize ∑ i : Fin m, H i.succ * D i.succ = B at hcs ⊢
  generalize ∑ i : Fin m, H i.succ * H i.succ = β at hcs hβ0 hH ⊢
  generalize ∑ i : Fin m, D i.succ * D i.succ = δ at hcs hδ0 ⊢
  generalize H 0 = a at hH ⊢
  generalize D 0 = d at hH ⊢
  have hX : β * ((a * d - B) * (a * d - B) - (a * a - β) * (d * d - δ)) =
      (a * B - β * d) ^ 2 + (a * a - β) * (β * δ - B ^ 2) := by ring
  rcases hβ0.lt_or_eq with hβ | hβ
  · by_contra hc
    push_neg at hc
    have h1 : (a * d - B) * (a * d - B) - (a * a - β) * (d * d - δ) < 0 := by linarith
    have h2 : β * ((a * d - B) * (a * d - B) - (a * a - β) * (d * d - δ)) < 0 :=
      mul_neg_of_pos_of_neg hβ h1
    have h3 : 0 ≤ (a * a - β) * (β * δ - B ^ 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (a * B - β * d)]
  · subst hβ
    have hB : B = 0 := by
      have : B ^ 2 ≤ 0 := by simpa using hcs
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg B))
    subst hB
    nlinarith [mul_nonneg (mul_self_nonneg a) hδ0]

theorem inter_linComb {m r : Nat} (X : NSVec m) (a : Fin r → Int) (C : Fin r → NSVec m) :
    inter X (linComb a C) = ∑ i, a i * inter X (C i) := by
  simp only [inter_eq, linComb, sumFin_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem K_char_odd {m : Nat} (K : NSVec m) (hK : ∀ j, K j % 2 = 1) (v : NSVec m) :
    ∃ t : Int, selfInter v - inter K v = 2 * t := by
  have hx : ∀ x k : Int, k % 2 = 1 → (2 : Int) ∣ x * x - k * x := by
    intro x k hk
    obtain ⟨c, hc⟩ : ∃ c, k = 2 * c + 1 := ⟨k / 2, by omega⟩
    obtain ⟨s, hs⟩ := Int.even_mul_pred_self x
    have e : x * x - (2 * c + 1) * x = x * (x - 1) - 2 * (c * x) := by ring
    exact ⟨s - c * x, by rw [hc, e, hs]; ring⟩
  have h : selfInter v - inter K v = (v 0 * v 0 - K 0 * v 0) -
      ∑ i : Fin m, (v i.succ * v i.succ - K i.succ * v i.succ) := by
    rw [selfInter_eq, inter_eq, Finset.sum_sub_distrib]
    ring
  have hd : (2 : Int) ∣ selfInter v - inter K v := by
    rw [h]
    exact dvd_sub (hx _ _ (hK 0)) (Finset.dvd_sum (fun i _ => hx _ _ (hK _)))
  obtain ⟨t, ht⟩ := hd
  exact ⟨t, ht⟩

theorem indep {m r : Nat} (S : GenTypeSurface m) (C : Fin r → NSVec m)
    (hC : IsNegTwoConfig S C) : IsZLinIndep C := by
  have hKC : ∀ i, inter S.K (C i) = 0 := fun i => by
    have := (hC.1 i).1.1
    have := (hC.1 i).2
    omega
  have hHC : ∀ i, inter S.H (C i) > 0 := fun i => (hC.1 i).1.2.2
  have hK2 : selfInter S.K > 0 := by
    have := S.K_sq
    have := S.m_le_eight
    omega
  have pos : ∀ b : Fin r → Int, (∀ i, 0 ≤ b i) → (∀ j, linComb b C j = 0) → ∀ i, b i = 0 := by
    intro b hb h0 i
    have h1 : inter S.H (linComb b C) = 0 := by
      have : linComb b C = 0 := funext h0
      rw [this]
      simp [inter_eq]
    rw [inter_linComb] at h1
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ b i * inter S.H (C i) :=
      fun i _ => mul_nonneg (hb i) (hHC i).le
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h1 i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (hHC i).ne'
  intro a ha
  obtain ⟨p, hp⟩ : ∃ p : Fin r → Int, ∀ i, p i = max (a i) 0 := ⟨fun i => max (a i) 0, fun i => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin r → Int, ∀ i, n i = max (-a i) 0 :=
    ⟨fun i => max (-a i) 0, fun i => rfl⟩
  have hp0 : ∀ i, 0 ≤ p i := fun i => by rw [hp]; exact le_max_right _ _
  have hn0 : ∀ i, 0 ≤ n i := fun i => by rw [hn]; exact le_max_right _ _
  have hsub : ∀ i, p i - n i = a i := fun i => by
    rw [hp, hn]; simp only [max_def]; split_ifs <;> omega
  have hmul : ∀ i, n i * p i = 0 := fun i => by
    rw [hp, hn]; simp only [max_def]; split_ifs <;> first | (exfalso; omega) | simp
  have hpn : ∀ j, linComb p C j = linComb n C j := by
    intro j
    have h := ha j
    simp only [linComb, sumFin_eq] at h ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hsub i]
    ring
  have hKP : inter S.K (linComb p C) = 0 := by
    rw [inter_linComb]
    simp [hKC]
  have hNP : linComb n C = linComb p C := funext fun j => (hpn j).symm
  have hPP : selfInter (linComb p C) ≥ 0 := by
    have e : selfInter (linComb p C) = inter (linComb p C) (linComb n C) := by
      rw [hNP]; rfl
    rw [e, inter_linComb]
    apply Finset.sum_nonneg
    intro j _
    rw [inter_comm', inter_linComb, Finset.mul_sum]
    apply Finset.sum_nonneg
    intro i _
    by_cases hij : i = j
    · subst hij
      rw [← mul_assoc, hmul i, zero_mul]
    · exact mul_nonneg (hn0 j) (mul_nonneg (hp0 i) (hC.2 j i (Ne.symm hij)))
  obtain ⟨hle, hiff⟩ := perp S.K (linComb p C) hK2 hKP
  have hP0 : ∀ j, linComb p C j = 0 := hiff.1 (le_antisymm hle hPP)
  have hpz := pos p hp0 hP0
  have hnz := pos n hn0 (fun j => by rw [hNP]; exact hP0 j)
  intro i
  rw [← hsub i, hpz i, hnz i]
  rfl

theorem rank_le {m r : Nat} (S : GenTypeSurface m) (C : Fin r → NSVec m)
    (hC : IsNegTwoConfig S C) : r ≤ m := by
  have hind := indep S C hC
  have hKC : ∀ i, inter S.K (C i) = 0 := fun i => by
    have := (hC.1 i).1.1
    have := (hC.1 i).2
    omega
  have hK2 : selfInter S.K > 0 := by
    have := S.K_sq
    have := S.m_le_eight
    omega
  have hli : LinearIndependent ℤ (Fin.cons S.K C : Fin (r + 1) → NSVec m) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hlin : ∀ j, linComb g (Fin.cons S.K C : Fin (r + 1) → NSVec m) j = 0 := by
      intro j
      have := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [linComb, sumFin_eq]
      exact this
    have h1 : inter S.K (linComb g (Fin.cons S.K C : Fin (r + 1) → NSVec m)) = 0 := by
      have : linComb g (Fin.cons S.K C : Fin (r + 1) → NSVec m) = 0 := funext hlin
      rw [this]
      simp [inter_eq]
    rw [inter_linComb, Fin.sum_univ_succ] at h1
    simp only [Fin.cons_zero, Fin.cons_succ, hKC, mul_zero, Finset.sum_const_zero,
      add_zero] at h1
    have hg0 : g 0 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (ne_of_gt hK2)
    have hrest : ∀ j, linComb (fun i => g i.succ) C j = 0 := by
      intro j
      have := hlin j
      simp only [linComb, sumFin_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hg0,
        zero_mul, zero_add] at this
      simp only [linComb, sumFin_eq]
      exact this
    have hs := hind _ hrest
    intro i
    refine Fin.cases ?_ ?_ i
    · exact hg0
    · exact hs
  have := hli.fintype_card_le_finrank
  simpa using this

def K8 : NSVec 8 := ![3, 1, 1, 1, 1, 1, 1, 1, 1]
def H8 : NSVec 8 := ![15, -1, -2, -3, -4, -5, -6, -7, -8]

def S8 : GenTypeSurface 8 where
  m_le_eight := le_refl 8
  K := K8
  H := H8
  K_sq := by decide +kernel
  K_char := K_char_odd K8 (by decide +kernel)
  H_sq_pos := by decide +kernel
  HK_pos := by decide +kernel

def C8 : Fin 8 → NSVec 8 :=
  ![![0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 1],
    ![1, 1, 1, 1, 0, 0, 0, 0, 0]]

theorem hC8 : IsNegTwoConfig S8 C8 := by
  unfold IsNegTwoConfig IsSmoothRatCurve
  decide +kernel

def S0 : GenTypeSurface 0 where
  m_le_eight := by norm_num
  K := ![3]
  H := ![1]
  K_sq := by decide +kernel
  K_char := K_char_odd ![3] (by decide +kernel)
  H_sq_pos := by decide +kernel
  HK_pos := by decide +kernel

def S1 : GenTypeSurface 1 where
  m_le_eight := by norm_num
  K := ![3, 1]
  H := ![2, 1]
  K_sq := by decide +kernel
  K_char := K_char_odd ![3, 1] (by decide +kernel)
  H_sq_pos := by decide +kernel
  HK_pos := by decide +kernel

theorem inter1 (u v : NSVec 1) : inter u v = u 0 * v 0 - u 1 * v 1 := by
  rw [inter_eq]
  simp

end OMA.P_mo_292055

open OMA.P_mo_292055 in
theorem OMA.solution : type_of% @OMA.S_mo_292055.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m H D hH
    exact ⟨hodge H D hH, perp H D hH⟩
  · intro m S C hC
    obtain ⟨h1, h2, _⟩ := hC
    exact ⟨by omega, by omega⟩
  · refine ⟨⟨S0⟩, fun S C => ?_⟩
    have hC : selfInter C ≥ 0 := by
      rw [selfInter_eq]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact mul_self_nonneg _
    refine ⟨?_, hC⟩
    rintro ⟨h1, h2, _⟩
    omega
  · intro m r S C hC
    exact ⟨indep S C hC, rank_le S C hC⟩
  · intro k hk
    refine ⟨8, S8, fun i => C8 (Fin.castLE hk i), ?_, ?_⟩
    · intro i
      exact hC8.1 _
    · intro i j hij
      exact hC8.2 _ _ (fun h => hij (Fin.castLE_injective hk h))
  · refine ⟨S1, fun t => ![(t : Int), -(t : Int) - 2], fun t => ?_⟩
    have ht : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
    have e1 : inter S1.K ![(t : Int), -(t : Int) - 2] = 4 * (t : Int) + 2 := by
      rw [inter1]; simp [S1]; ring
    have e2 : inter S1.H ![(t : Int), -(t : Int) - 2] = 3 * (t : Int) + 2 := by
      rw [inter1]; simp [S1]; ring
    have e3 : selfInter ![(t : Int), -(t : Int) - 2] = -4 * (t : Int) - 4 := by
      unfold selfInter; rw [inter1]; simp; ring
    refine ⟨⟨?_, ?_, ?_⟩, e3⟩
    · rw [e1, e3]; ring
    · rw [e1]; omega
    · rw [e2]; omega
