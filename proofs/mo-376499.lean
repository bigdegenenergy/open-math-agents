import OMAStatements.S_mo_376499
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib

open OMA.S_mo_376499

namespace OMA.P_mo_376499

noncomputable def ca (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then 0 else if j = 2 then -1 else if j = 3 then 0
  else 1 - 2 / (1 + (j : ℝ) ^ 2)

noncomputable def cb (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 0 else if j = 3 then -1
  else 2 * (j : ℝ) / (1 + (j : ℝ) ^ 2)

lemma ca_big (j : ℕ) (h : 4 ≤ j) : ca j = 1 - 2 / (1 + (j : ℝ) ^ 2) := by
  unfold ca
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma cb_big (j : ℕ) (h : 4 ≤ j) : cb j = 2 * (j : ℝ) / (1 + (j : ℝ) ^ 2) := by
  unfold cb
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma cab (j : ℕ) : ca j ^ 2 + cb j ^ 2 = 1 := by
  rcases (show j < 4 ∨ 4 ≤ j by omega) with h | h
  · interval_cases j <;> norm_num [ca, cb]
  · rw [ca_big j h, cb_big j h]
    have hp : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
    field_simp
    ring

lemma ca_range (j : ℕ) (h : 4 ≤ j) : 0 < ca j ∧ ca j < 1 := by
  rw [ca_big j h]
  have hj : (4 : ℝ) ≤ j := by exact_mod_cast h
  have hp : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
  have h1 : 2 / (1 + (j : ℝ) ^ 2) < 1 := by rw [div_lt_one hp]; nlinarith
  have h2 : 0 < 2 / (1 + (j : ℝ) ^ 2) := by positivity
  constructor <;> linarith

lemma cinj (j1 j2 : ℕ) (ha : ca j1 = ca j2) (hb : cb j1 = cb j2) : j1 = j2 := by
  rcases (show j1 < 4 ∨ 4 ≤ j1 by omega) with h1 | h1 <;>
    rcases (show j2 < 4 ∨ 4 ≤ j2 by omega) with h2 | h2
  · interval_cases j1 <;> interval_cases j2 <;>
      first | rfl | (revert ha hb; norm_num [ca, cb])
  · obtain ⟨hl, hr⟩ := ca_range j2 h2
    have c0 : ca 0 = 1 := by simp [ca]
    have c1 : ca 1 = 0 := by simp [ca]
    have c2 : ca 2 = -1 := by simp [ca]
    have c3 : ca 3 = 0 := by simp [ca]
    interval_cases j1 <;> simp only [c0, c1, c2, c3] at ha <;> linarith
  · obtain ⟨hl, hr⟩ := ca_range j1 h1
    have c0 : ca 0 = 1 := by simp [ca]
    have c1 : ca 1 = 0 := by simp [ca]
    have c2 : ca 2 = -1 := by simp [ca]
    have c3 : ca 3 = 0 := by simp [ca]
    interval_cases j2 <;> simp only [c0, c1, c2, c3] at ha <;> linarith
  · rw [ca_big j1 h1, ca_big j2 h2] at ha
    have hp1 : (0 : ℝ) < 1 + (j1 : ℝ) ^ 2 := by positivity
    have hp2 : (0 : ℝ) < 1 + (j2 : ℝ) ^ 2 := by positivity
    have h3 : 2 / (1 + (j1 : ℝ) ^ 2) = 2 / (1 + (j2 : ℝ) ^ 2) := by linarith
    rw [div_eq_div_iff hp1.ne' hp2.ne'] at h3
    have h4 : ((j1 : ℝ)) ^ 2 = (j2 : ℝ) ^ 2 := by linarith
    have h5 : (j1 : ℝ) = j2 := by
      have := abs_eq_abs.mpr (Or.inl rfl : (j1:ℝ) = j1 ∨ _)
      nlinarith [sq_nonneg ((j1 : ℝ) - j2), sq_nonneg ((j1 : ℝ) + j2),
        (Nat.cast_nonneg j1 : (0:ℝ) ≤ j1), (Nat.cast_nonneg j2 : (0:ℝ) ≤ j2)]
    exact_mod_cast h5

noncomputable def M {n : ℕ} (a b : ℝ) (s : Fin n → ℝ) (x : Fin (n + 2) → ℝ) :
    Fin (n + 2) → ℝ :=
  (Fin.cons (a * x 0 - b * x 1)
    (Fin.cons (b * x 0 + a * x 1) (fun i => s i * x i.succ.succ) : Fin (n + 1) → ℝ) :
    Fin (n + 2) → ℝ)

lemma M_dot {n : ℕ} (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (s : Fin n → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (x y : Fin (n + 2) → ℝ) :
    (∑ i, M a b s x i * M a b s y i) = ∑ i, x i * y i := by
  simp only [M, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one']
  have h : ∑ i : Fin n, s i * x i.succ.succ * (s i * y i.succ.succ) =
      ∑ i : Fin n, x i.succ.succ * y i.succ.succ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hs i
    linear_combination (x i.succ.succ * y i.succ.succ) * this
  rw [h]
  linear_combination (x 0 * y 0 + x 1 * y 1) * hab

lemma M_inv {n : ℕ} (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (s : Fin n → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (x : Fin (n + 2) → ℝ) :
    M a (-b) s (M a b s x) = x := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp only [M, Fin.cons_zero, Fin.cons_one]
    linear_combination x 0 * hab
  · simp only [M, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Fin.succ_zero_eq_one']
    linear_combination x 1 * hab
  · simp only [M, Fin.cons_succ]
    have := hs i
    linear_combination x i.succ.succ * this

noncomputable def G {n : ℕ} (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (s : Fin n → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (x : SpherePoint (n + 1)) : SpherePoint (n + 1) :=
  ⟨M a b s x.1, by
    have h1 := M_dot a b hab s hs x.1 x.1
    have h2 := x.2
    simp only [sq] at h2 ⊢
    rw [h1]
    exact h2⟩

lemma G_iso {n : ℕ} (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (s : Fin n → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) : IsSphereIsometry (n + 1) (G a b hab s hs) := by
  refine ⟨?_, fun x y => M_dot a b hab s hs x.1 y.1⟩
  have hab' : a ^ 2 + (-b) ^ 2 = 1 := by rw [neg_sq]; exact hab
  refine Function.bijective_iff_has_inverse.2 ⟨G a (-b) hab' s hs, fun x => ?_, fun x => ?_⟩
  · apply Subtype.ext
    exact M_inv a b hab s hs x.1
  · apply Subtype.ext
    have := M_inv a (-b) hab' s hs x.1
    rw [neg_neg] at this
    exact this

lemma quad (u v : ℝ) : ∃ j : ℕ, j < 4 ∧ 0 ≤ ca j * u - (-cb j) * v ∧
    0 ≤ (-cb j) * u + ca j * v ∧ (0 < ca j * u - (-cb j) * v ∨ (-cb j) * u + ca j * v = 0) := by
  rcases lt_trichotomy u 0 with hu | hu | hu <;> rcases lt_trichotomy v 0 with hv | hv | hv
  · refine ⟨2, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨2, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨1, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨3, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨0, by norm_num, ?_⟩
    norm_num [ca, cb]
    subst hu; subst hv; norm_num
  · refine ⟨1, by norm_num, ?_⟩
    norm_num [ca, cb]
    subst hu; refine ⟨by linarith, by norm_num, Or.inl (by linarith)⟩
  · refine ⟨3, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨0, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨0, by norm_num, ?_⟩
    norm_num [ca, cb]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩

theorem tiling (n m : ℕ) (hm : 4 ≤ m) : HasIsometricTiling (n + 1) (2 ^ n * m) := by
  let e : (Fin n → Fin 2) × Fin m ≃ Fin (2 ^ n * m) :=
    (Equiv.prodCongr finFunctionFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  let sg : (Fin n → Fin 2) → Fin n → ℝ := fun σ i => if σ i = 0 then 1 else -1
  have hsg : ∀ σ i, sg σ i ^ 2 = 1 := by
    intro σ i
    simp only [sg]
    split_ifs <;> norm_num
  let F : (Fin n → Fin 2) × Fin m → SpherePoint (n + 1) → SpherePoint (n + 1) :=
    fun q => G (ca q.2.1) (cb q.2.1) (cab q.2.1) (sg q.1) (hsg q.1)
  set c : ℝ := Real.sqrt (1 / ((n : ℝ) + 1)) with hcdef
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc2 : c ^ 2 = 1 / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  let pv : Fin (n + 2) → ℝ :=
    (Fin.cons c (Fin.cons 0 (fun _ => c) : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ)
  have hpv : (Finset.univ.sum fun i => (pv i) ^ 2) = 1 := by
    simp only [pv, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc2]
    field_simp
    ring
  let p : SpherePoint (n + 1) := ⟨pv, hpv⟩
  let ev : Fin (n + 2) → ℝ :=
    (Fin.cons 0 (Fin.cons 1 (fun _ => 0) : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ)
  have hev : (Finset.univ.sum fun i => (ev i) ^ 2) = 1 := by
    simp [ev, Fin.sum_univ_succ]
  let T : SpherePoint (n + 1) → Prop := fun y => (∀ i, 0 ≤ y.1 i) ∧ (0 < y.1 0 ∨ y.1 1 = 0)
  let Ti : SpherePoint (n + 1) → Prop := fun y => y = p
  refine ⟨T, Ti, fun k => F (e.symm k), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [hx]
    refine ⟨fun i => ?_, Or.inl ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [p, pv]; exact hcpos.le
      · simp [p, pv]
      · simp [p, pv]; exact hcpos.le
    · simp [p, pv]; exact hcpos
  · exact ⟨p, rfl⟩
  · intro x hx
    exact hx.1
  · refine ⟨⟨ev, hev⟩, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [ev]
      · simp [ev]
      · simp [ev]
    · simp [T, ev]
  · intro k
    exact G_iso _ _ _ _ _
  · intro x
    obtain ⟨j, hj4, h0, h1, h01⟩ := quad (x.1 0) (x.1 1)
    let σ : Fin n → Fin 2 := fun i => if x.1 i.succ.succ < 0 then 1 else 0
    let jj : Fin m := ⟨j, by omega⟩
    have hab' : ca j ^ 2 + (-cb j) ^ 2 = 1 := by rw [neg_sq]; exact cab j
    refine ⟨e (σ, jj), G (ca j) (-cb j) hab' (sg σ) (hsg σ) x, ⟨fun i => ?_, ?_⟩, ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simpa [G, M] using h0
      · simpa [G, M] using h1
      · show 0 ≤ sg σ i * x.1 i.succ.succ
        by_cases hneg : x.1 i.succ.succ < 0
        · have hs1 : σ i = 1 := by simp [σ, hneg]
          simp only [sg, hs1]
          norm_num <;> linarith
        · have hs0 : σ i = 0 := by simp [σ, hneg]
          simp only [sg, hs0]
          norm_num <;> linarith
    · simpa [G, M] using h01
    · simp only [F, Equiv.symm_apply_apply]
      apply Subtype.ext
      have := M_inv (ca j) (-cb j) hab' (sg σ) (hsg σ) x.1
      rw [neg_neg] at this
      exact this
  · intro k1 k2 hk y1 y2 hy1 hy2 heq
    simp only [Ti] at hy1 hy2
    subst hy1 hy2
    apply hk
    obtain ⟨⟨σ1, j1⟩, rfl⟩ := e.surjective k1
    obtain ⟨⟨σ2, j2⟩, rfl⟩ := e.surjective k2
    simp only [F, Equiv.symm_apply_apply] at heq
    have hc := congrArg (fun z : SpherePoint (n + 1) => z.1) heq
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    have ei := fun i : Fin n => congrFun hc i.succ.succ
    simp only [G, M, p, pv, Fin.cons_zero, Fin.cons_one, Fin.cons_succ] at e0 e1 ei
    have ha : ca j1.1 = ca j2.1 := by
      have : (ca j1.1 - ca j2.1) * c = 0 := by linear_combination e0
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hcpos.ne'
    have hb : cb j1.1 = cb j2.1 := by
      have : (cb j1.1 - cb j2.1) * c = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hcpos.ne'
    have hj : j1 = j2 := Fin.ext (cinj _ _ ha hb)
    have hσ : σ1 = σ2 := by
      funext i
      have h := ei i
      simp only [sg] at h
      revert h
      generalize σ1 i = u
      generalize σ2 i = w
      fin_cases u <;> fin_cases w <;> intro h <;> simp at h ⊢ <;> linarith
    rw [hj, hσ]

end OMA.P_mo_376499

open OMA.P_mo_376499 in
theorem OMA.solution : type_of% @OMA.S_mo_376499.main := by
  have P1 : ∀ n m : Nat, 1 ≤ n → 5 ≤ m → HasIsometricTiling n (2 ^ (n - 1) * m) := by
    intro n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa using tiling k m (by omega)
  refine ⟨P1, fun m hm => P1 4 m (by norm_num) hm, ?_⟩
  intro n B hn
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (B + 5)
  exact ⟨p, 2 ^ (n - 1) * p, hpp, by omega, dvd_mul_left _ _, P1 n p hn (by omega)⟩
