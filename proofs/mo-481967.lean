import OMAStatements.S_mo_481967
import Mathlib

open OMA.S_mo_481967

namespace OMA.P_mo_481967

theorem finSum_eq : ∀ {m : Nat} (f : Fin m → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by
    rw [finSum, finSum_eq, Fin.sum_univ_castSucc]
    rfl

theorem countFin_eq : ∀ {m : Nat} (P : Fin m → Bool),
    countFin P = ∑ i, (if P i = true then 1 else 0)
  | 0, P => by simp [countFin]
  | m + 1, P => by
    rw [countFin, countFin_eq, Fin.sum_univ_castSucc]
    rfl

theorem countFin_card {m : Nat} (p : Fin m → Prop) [DecidablePred p] :
    countFin (fun i => decide (p i)) = Fintype.card {i // p i} := by
  rw [countFin_eq, Fintype.card_subtype, Finset.sum_boole]
  simp

theorem key {m : Nat} (d : Fin m → ℤ) (T : (Fin m → ℤ) → (Fin m → ℤ))
    (hadd : ∀ u v i, T (fun j => u j + v j) i = T u i + T v i)
    (hsmul : ∀ c v i, T (fun j => c * v j) i = c * T v i)
    (hrev : ∀ v, ∑ i, d i * (T v i * T v i) = -∑ i, d i * (v i * v i)) :
    Fintype.card {i // 0 < d i} ≤ Fintype.card {i // d i < 0} := by
  let ext : ({i // 0 < d i} → ℤ) → (Fin m → ℤ) :=
    fun w i => if h : 0 < d i then w ⟨i, h⟩ else 0
  let f : ({i // 0 < d i} → ℤ) →ₗ[ℤ] ({i // d i < 0} → ℤ) :=
    { toFun := fun w j => T (ext w) j.1
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply]
        rw [← hadd]
        congr 2
        funext i
        simp only [ext]
        split_ifs <;> simp
      map_smul' := by
        intro c a
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← hsmul]
        congr 2
        funext i
        simp only [ext]
        split_ifs <;> simp }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : ∀ j : {i // d i < 0}, T (ext w) j.1 = 0 := fun j => congrFun hw j
    have hTnonneg : 0 ≤ ∑ i, d i * (T (ext w) i * T (ext w) i) := by
      apply Finset.sum_nonneg
      intro i _
      rcases lt_or_ge (d i) 0 with h | h
      · rw [h1 ⟨i, h⟩]; simp
      · exact mul_nonneg h (mul_self_nonneg _)
    have hterm : ∀ i, 0 ≤ d i * (ext w i * ext w i) := by
      intro i
      simp only [ext]
      split_ifs with h
      · exact mul_nonneg h.le (mul_self_nonneg _)
      · simp
    have hsum0 : ∑ i, d i * (ext w i * ext w i) = 0 :=
      le_antisymm (by linarith [hrev (ext w)]) (Finset.sum_nonneg fun i _ => hterm i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)] at hsum0
    funext k
    have hk := hsum0 k.1 (Finset.mem_univ _)
    simp only [ext, dif_pos k.2] at hk
    have hd : d k.1 ≠ 0 := ne_of_gt k.2
    rcases mul_eq_zero.mp hk with h | h
    · exact absurd h hd
    · simpa using mul_self_eq_zero.mp h
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem aux (a b : ℤ) (d1 d2 : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) (h : (d1 : ℤ) * a = d2 * b) :
    a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    rw [ha, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · omega
    · exact h'
  · intro hb
    rw [hb, mul_zero] at h
    rcases mul_eq_zero.mp h with h' | h'
    · omega
    · exact h'

theorem part2b (M : Manifold8Data) (hM : IsCommensurableWithNonOrientable M) :
    M.sig = 0 ∧ M.p1sq = 0 ∧ M.p2 = 0 := by
  obtain ⟨M', d, ⟨hd, hp1, hp2, hs⟩, hr⟩ := hM
  have e1 := congrArg Manifold8Data.sig hr
  have e2 := congrArg Manifold8Data.p1sq hr
  have e3 := congrArg Manifold8Data.p2 hr
  simp only [Manifold8Data.reverse] at e1 e2 e3
  have hd' : (d : ℤ) ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have : (d : ℤ) * M.sig = 0 := by rw [← hs]; omega
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd'
    · exact h
  · have : (d : ℤ) * M.p1sq = 0 := by rw [← hp1]; omega
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd'
    · exact h
  · have : (d : ℤ) * M.p2 = 0 := by rw [← hp2]; omega
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd'
    · exact h

end OMA.P_mo_481967

open OMA.P_mo_481967 in
theorem OMA.solution : type_of% @OMA.S_mo_481967.main := by
  have hgen : ∀ M : Manifold8Data, M.sig = 0 → M.p2 ≠ 0 →
      ¬ IsCommensurableWithNonOrientable M := by
    intro M _ hp h
    exact hp (part2b M h).2.2
  refine ⟨?_, ⟨?_, part2b⟩, ⟨?_, hgen⟩⟩
  · intro m d ⟨T⟩
    have hrev : ∀ v, ∑ i, d i * (T.toFun v i * T.toFun v i) = -∑ i, d i * (v i * v i) := by
      intro v
      have := T.rev_quad v
      simp only [quadForm, finSum_eq] at this
      exact this
    have k1 := key d T.toFun T.map_add T.map_smul hrev
    have hrev' : ∀ v, ∑ i, (fun i => -d i) i * (T.toFun v i * T.toFun v i) =
        -∑ i, (fun i => -d i) i * (v i * v i) := by
      intro v
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hrev]
    have k2 := key (fun i => -d i) T.toFun T.map_add T.map_smul hrev'
    have c1 : Fintype.card {i // 0 < (fun i => -d i) i} = Fintype.card {i // d i < 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp))
    have c2 : Fintype.card {i // (fun i => -d i) i < 0} = Fintype.card {i // 0 < d i} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp))
    rw [c1, c2] at k2
    unfold signature posCount negCount
    rw [countFin_card (fun i => 0 < d i), countFin_card (fun i => d i < 0)]
    omega
  · intro M₁ M₂ ⟨M', d₁, d₂, ⟨h1, a1, b1, c1⟩, ⟨h2, a2, b2, c2⟩⟩
    refine ⟨aux _ _ d₁ d₂ h1 h2 (c1 ▸ c2), aux _ _ d₁ d₂ h1 h2 (a1 ▸ a2),
      aux _ _ d₁ d₂ h1 h2 (b1 ▸ b2)⟩
  · refine ⟨by decide, by decide, by decide, hgen _ (by decide) (by decide)⟩
