import OMAStatements.S_mo_446921
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

open OMA.S_mo_446921

namespace OMA.P_mo_446921

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {d r m : Nat} {u : Fin r → Fin d → Int} {cones : Fin m → Finset (Fin r)}
variable {F : Fin r → Int → Submodule R V} {χ : Fin d → Int}

lemma cochain {p : Nat} {c : (Fin (p + 1) → Fin m) → V} :
    IsCechCochain u cones F χ c ↔
      ∀ f ρ, (∀ q, ρ ∈ cones (f q)) → c f ∈ F ρ (latticePair χ (u ρ)) := by
  simp only [IsCechCochain, isotypicSections, Submodule.mem_finsetInf,
    coneInter, Finset.mem_filter_univ]

lemma square {W : Type} [AddCommGroup W] (p : Nat) (c : (Fin (p + 1) → Fin m) → W) :
    cechDiff (p + 1) (cechDiff p c) = 0 := by
  funext f
  simp only [cechDiff, Pi.zero_apply, Finset.smul_sum, smul_smul, ← Finset.sum_product',
    Finset.univ_product_univ]
  let swap (ij : Fin (p + 3) × Fin (p + 2)) :=
    (ij.1.succAbove ij.2, ij.2.predAbove ij.1)
  apply Finset.sum_ninvolution swap
  · rintro ⟨i, j⟩
    have faces : (fun t => f ((i.succAbove j).succAbove ((j.predAbove i).succAbove t))) =
        (fun t => f (i.succAbove (j.succAbove t))) := by
      funext t
      rw [Fin.succAbove_succAbove_succAbove_predAbove]
    have sign : ((-1 : Int) ^ (i.succAbove j).val * (-1) ^ (j.predAbove i).val) =
        -((-1 : Int) ^ i.val * (-1) ^ j.val) := by
      rcases Fin.lt_or_le j.castSucc i with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
        have hi : i.val = (i.val - 1) + 1 := by
          change j.val < i.val at h
          omega
        conv_rhs => rw [hi, pow_succ]
        simp [Fin.val_pred, mul_comm, mul_left_comm]
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        simp [Fin.val_succ, Fin.coe_castPred, pow_succ, mul_comm, mul_left_comm]
    change _ + (((-1 : Int) ^ (i.succAbove j).val * (-1) ^ (j.predAbove i).val) • _) = 0
    rw [faces, sign, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · simp
  · rintro ⟨i, j⟩
    simp [swap, Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

lemma zeroCochain (b : Fin r → Int) (cover : ∀ ρ, ∃ j, ρ ∈ cones j)
    (bot : ∀ ρ j, b ρ < j → F ρ j = ⊥) (bad : ∃ ρ, b ρ < latticePair χ (u ρ))
    (c : (Fin 1 → Fin m) → V) (hc : IsCechCochain u cones F χ c)
    (hz : cechDiff 0 c = 0) : c = 0 := by
  obtain ⟨ρ, hρ⟩ := bad
  obtain ⟨j, hj⟩ := cover ρ
  have h : c (fun _ => j) = 0 := by
    simpa [bot ρ _ hρ] using cochain.mp hc (fun _ => j) ρ (fun _ => hj)
  funext f
  have e := congrFun hz (Fin.cons j f)
  have hj' : (fun t : Fin 1 => Fin.cons (α := fun _ => Fin m) j f ((1 : Fin 2).succAbove t)) = (fun _ => j) := by
    funext t
    rw [Subsingleton.elim t 0]
    rfl
  simpa [cechDiff, Fin.sum_univ_two, hj', h] using e

lemma contract (a : Fin r → Int) (top : ∀ ρ j, j ≤ a ρ → F ρ j = ⊤)
    (j₀ : Fin m) (bound : ∀ ρ, ρ ∉ cones j₀ → latticePair χ (u ρ) ≤ a ρ)
    (p : Nat) (c : (Fin (p + 2) → Fin m) → V) (hc : IsCechCochain u cones F χ c)
    (hz : cechDiff (p + 1) c = 0) :
    ∃ b : (Fin (p + 1) → Fin m) → V, IsCechCochain u cones F χ b ∧ cechDiff p b = c := by
  refine ⟨fun f => c (Fin.cons j₀ f), cochain.mpr ?_, ?_⟩
  · intro f ρ h
    by_cases hj : ρ ∈ cones j₀
    · exact cochain.mp hc _ ρ (fun q => Fin.cases (by simpa using hj)
        (fun t => by simpa using h t) q)
    · simp [top ρ _ (bound ρ hj)]
  · funext f
    have e := congrFun hz (Fin.cons j₀ f)
    have tuple (i : Fin (p + 2)) :
        (fun t => Fin.cons (α := fun _ => Fin m) j₀ f (i.succ.succAbove t)) =
          Fin.cons j₀ (fun t => f (i.succAbove t)) := by
      funext t
      cases t using Fin.cases with
      | zero => simp only [Fin.succ_succAbove_zero, Fin.cons_zero]
      | succ k => simp only [Fin.succ_succAbove_succ, Fin.cons_succ]
    have e' : c f - cechDiff p (fun g => c (Fin.cons j₀ g)) f = 0 := by
      simpa [cechDiff, Fin.sum_univ_succ, tuple, pow_succ, Finset.sum_neg_distrib,
        sub_eq_add_neg] using e
    exact (sub_eq_zero.mp e').symm

lemma weighted (u : Fin r → Fin d → Int) (w : Fin r → Int)
    (rel : ∀ t, ∑ ρ, w ρ * u ρ t = 0) (χ : Fin d → Int) :
    ∑ ρ, w ρ * latticePair χ (u ρ) = 0 := by
  simp only [latticePair, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (w _) (χ _), ← Finset.mul_sum, rel, mul_zero]
  simp

def vec (R : Type) [CommRing R] (k : Fin 3) (i : Fin 2) : R :=
  if k.val = 2 ∨ i.val = k.val then 1 else 0

lemma vec_line [Nontrivial R] (j k : Fin 3) :
    vec R j ∈ lineSubmodule (vec R k) ↔ j = k := by
  constructor
  · rintro ⟨t, h⟩
    have h₀ := congrFun h (0 : Fin 2)
    have h₁ := congrFun h (1 : Fin 2)
    simp only [vec, Pi.smul_apply, smul_eq_mul] at h₀ h₁
    fin_cases j <;> fin_cases k <;> (first | rfl | skip) <;>
      (try norm_num at h₀) <;> (try norm_num at h₁) <;> exfalso <;>
      first | exact one_ne_zero (h₀.trans h₁.symm) | exact one_ne_zero (h₁.trans h₀.symm)
  · rintro rfl
    exact ⟨1, (one_smul R _).symm⟩

lemma line_leq [Nontrivial R] (j k : Fin 3) :
    lineSubmodule (vec R j) = lineSubmodule (vec R k) → j = k := by
  intro h
  exact (vec_line j k).mp (h ▸ (vec_line j j).mpr rfl)

lemma witness [Nontrivial R] :
    ¬ ∃ e₁ e₂ : Fin 2 → R, ∀ ρ ∈ p3Cones 3,
      witnessFiltration R ρ 0 = ⊥ ∨ witnessFiltration R ρ 0 = ⊤ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₁ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₂ := by
  rintro ⟨e₁, e₂, h⟩
  have options (j : Fin 3) :
      lineSubmodule (vec R j) = lineSubmodule e₁ ∨
      lineSubmodule (vec R j) = lineSubmodule e₂ := by
    have hj := h j.castSucc (by fin_cases j <;> decide)
    have e : witnessFiltration R j.castSucc 0 = lineSubmodule (vec R j) := by
      fin_cases j <;> simp only [witnessFiltration] <;> norm_num <;>
        congr 1 <;> funext i <;> fin_cases i <;> rfl
    rw [e] at hj
    rcases hj with hb | ht | hj
    · have hz : vec R j = 0 := by simpa [hb] using (vec_line (R := R) j j).mpr rfl
      fin_cases j <;> first
        | simpa [vec] using congrFun hz (0 : Fin 2)
        | simpa [vec] using congrFun hz (1 : Fin 2)
    · have hn : vec R (j + 1) ∈ lineSubmodule (vec R j) := by rw [ht]; trivial
      have he := (vec_line (j + 1) j).mp hn
      exact ((show ∀ k : Fin 3, k + 1 ≠ k by decide) j he).elim
    · exact hj
  have distinct (j k : Fin 3) (hne : j ≠ k) :
      lineSubmodule (vec R j) ≠ lineSubmodule (vec R k) := fun e => hne (line_leq j k e)
  rcases options 0 with h₀ | h₀ <;> rcases options 1 with h₁ | h₁ <;>
    rcases options 2 with h₂ | h₂ <;>
    first
    | exact distinct 0 1 (by decide) (h₀.trans h₁.symm)
    | exact distinct 0 2 (by decide) (h₀.trans h₂.symm)
    | exact distinct 1 2 (by decide) (h₁.trans h₂.symm)

lemma raySum (χ : Fin 3 → Int) :
    latticePair χ (p3Rays 0) + latticePair χ (p3Rays 1) + latticePair χ (p3Rays 2) +
      latticePair χ (p3Rays 3) = 0 := by
  simp only [latticePair, Fin.sum_univ_three]
  change (χ 0 * 1 + χ 1 * 0 + χ 2 * 0) + (χ 0 * 0 + χ 1 * 1 + χ 2 * 0) +
    (χ 0 * 0 + χ 1 * 0 + χ 2 * 1) + (χ 0 * (-1) + χ 1 * (-1) + χ 2 * (-1)) = 0
  ring

end OMA.P_mo_446921

open OMA.P_mo_446921

theorem OMA.solution : type_of% @OMA.S_mo_446921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R V _ _ _ d r m u cones F χ p c hc
    refine ⟨cochain.mpr ?_, square p c⟩
    intro f ρ h
    apply Submodule.sum_mem
    intro i _
    have hi : c (fun t => f (i.succAbove t)) ∈ (F ρ (latticePair χ (u ρ))).toAddSubgroup :=
      cochain.mp hc _ ρ (fun t => h (i.succAbove t))
    exact zsmul_mem hi _
  · intro R V _ _ _ d r m u cones F b cover bot χ bad c hc hz
    exact zeroCochain b cover bot bad c hc hz
  · intro R V _ _ _ d r m u cones F a top χ j₀ bound p c hc hz
    exact contract a top j₀ bound p c hc hz
  · intro d r hr u w a b pos rel
    have split (χ : Fin d → Int) (j : Fin r) :=
      (Finset.sum_erase_add _ (fun ρ => w ρ * latticePair χ (u ρ)) (Finset.mem_univ j)).trans
        (weighted u w rel χ)
    constructor
    · intro χ h j
      have he := split χ j
      have hs : ∑ ρ ∈ Finset.univ.erase j, w ρ * latticePair χ (u ρ) ≤
          ∑ ρ ∈ Finset.univ.erase j, w ρ * b ρ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (pos i).le
      linarith
    · intro χ h j
      have he := split χ j
      have hn : (Finset.univ.erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hs : ∑ ρ ∈ Finset.univ.erase j, w ρ * a ρ <
          ∑ ρ ∈ Finset.univ.erase j, w ρ * latticePair χ (u ρ) :=
        Finset.sum_lt_sum_of_nonempty hn fun i _ => mul_lt_mul_of_pos_left (h i) (pos i)
      linarith
  · intro R _ _
    refine ⟨witness, ?_, ?_⟩
    · intro χ c hc hz
      let b (j : Fin 4) : Int := if j = 3 then -1 else 0
      refine zeroCochain b ?_ ?_ ?_ c hc hz
      · intro j
        exact ⟨j + 1, by fin_cases j <;> decide⟩
      · intro j x hx
        fin_cases j <;> (first | change 0 < x at hx | change -1 < x at hx)
        all_goals simp [witnessFiltration, show ¬ x ≤ -1 by omega] <;> omega
      · by_contra! h
        have h₀ := h 0
        have h₁ := h 1
        have h₂ := h 2
        have h₃ := h 3
        norm_num [b] at h₀ h₁ h₂ h₃
        have hs := raySum χ
        omega
    · intro χ hχ p c hc hz
      have hneg : ∃ j, latticePair χ (p3Rays j) ≤ -1 := by
        by_contra! h
        have h₀ := h 0
        have h₁ := h 1
        have h₂ := h 2
        have h₃ := h 3
        have hs := raySum χ
        have e₀ : latticePair χ (p3Rays 0) = 0 := by omega
        have e₁ : latticePair χ (p3Rays 1) = 0 := by omega
        have e₂ : latticePair χ (p3Rays 2) = 0 := by omega
        apply hχ
        funext t
        simp only [latticePair, Fin.sum_univ_three] at e₀ e₁ e₂
        change χ 0 * 1 + χ 1 * 0 + χ 2 * 0 = 0 at e₀
        change χ 0 * 0 + χ 1 * 1 + χ 2 * 0 = 0 at e₁
        change χ 0 * 0 + χ 1 * 0 + χ 2 * 1 = 0 at e₂
        fin_cases t
        · simpa using e₀
        · simpa using e₁
        · simpa using e₂
      obtain ⟨j, hj⟩ := hneg
      refine contract (fun _ => -1) ?_ j ?_ p c hc hz
      · intro i x hx
        fin_cases i <;> simp [witnessFiltration, hx]
      · intro i hi
        have : i = j := by simpa [p3Cones] using hi
        simpa [this] using hj
