import OMAStatements.S_mo_314423
import Mathlib.Data.Fintype.Card

open OMA.S_mo_314423

namespace OMA.P_mo_314423

lemma rot_val_zero (n : ℕ) (x : Fin (n + 1)) (h : x.1 = 0) : (rot n x).1 = n := by
  have h' : x = 0 := Fin.ext h
  simp [rot, h']

lemma rot_val_ne_zero (n : ℕ) (x : Fin (n + 1)) (h : x.1 ≠ 0) : (rot n x).1 = x.1 - 1 := by
  have h' : x ≠ 0 := Fin.ne_of_val_ne h
  simp [rot, h']

lemma stdCycle_val_eq (n : ℕ) (x : Fin (n + 1)) (h : x.1 = n) : (stdCycle n x).1 = 0 := by
  simp [stdCycle, rot, h]

lemma stdCycle_val_lt (n : ℕ) (x : Fin (n + 1)) (h : x.1 < n) : (stdCycle n x).1 = x.1 + 1 := by
  have hne : x.1 ≠ n := by omega
  simp [stdCycle, rot, hne]

lemma stdCycle_val (n : ℕ) (x : Fin (n + 1)) :
    (stdCycle n x).1 = if x.1 = n then 0 else x.1 + 1 := by
  by_cases h : x.1 = n
  · simp [h, stdCycle_val_eq]
  · have hlt : x.1 < n := by omega
    simp [h, stdCycle_val_lt n x hlt]

lemma rot_val (n : ℕ) (x : Fin (n + 1)) :
    (rot n x).1 = if x.1 = 0 then n else x.1 - 1 := by
  by_cases h : x.1 = 0
  · simp [h, rot_val_zero]
  · simp [h, rot_val_ne_zero]

lemma stdCycle_pow_zero_val (n k : ℕ) (hk : k ≤ n) : ((stdCycle n ^ k) 0).1 = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, stdCycle_val_lt n _ (by rw [ih (by omega)]; omega)]
    exact congrArg (· + 1) (ih (by omega))

lemma stdCycle_pow_val (n : ℕ) (k : Fin (n + 1)) : (stdCycle n ^ k.1) 0 = k := by
  apply Fin.ext
  exact stdCycle_pow_zero_val n k.1 (Nat.le_of_lt_succ k.2)

lemma stdCycle_pow_succ_zero (n : ℕ) : (stdCycle n ^ (n + 1)) 0 = 0 := by
  rw [pow_succ', Equiv.Perm.mul_apply]
  apply Fin.ext
  have h : ((stdCycle n ^ n) 0).1 = n := stdCycle_pow_zero_val n n le_rfl
  exact stdCycle_val_eq n _ h

lemma stdCycle_pow_n_plus_one (n : ℕ) : stdCycle n ^ (n + 1) = 1 := by
  refine Equiv.ext fun x => ?_
  rw [← stdCycle_pow_val n x, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm (n + 1) x.1,
    pow_add, Equiv.Perm.mul_apply, stdCycle_pow_succ_zero]
  rfl

lemma rot_pow_n_plus_one (n : ℕ) : rot n ^ (n + 1) = 1 := by
  have hrot : rot n = (stdCycle n)⁻¹ := rfl
  rw [hrot, inv_pow, stdCycle_pow_n_plus_one, inv_one]

lemma extendPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : extendPerm σ 0 = 0 := by
  apply Fin.ext
  simp [extendPerm]

lemma extendPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    extendPerm σ j.succ = (σ j).succ := by
  apply Fin.ext
  simp [extendPerm]

lemma extendPerm_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    extendPerm (π * σ) = extendPerm π * extendPerm σ := by
  ext x
  cases x using Fin.cases with
  | zero => simp [extendPerm_zero, Equiv.Perm.mul_apply]
  | succ j => simp [extendPerm_succ, Equiv.Perm.mul_apply]

lemma extendPerm_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (extendPerm σ)⁻¹ = extendPerm σ⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← extendPerm_mul, mul_inv_cancel]
  ext x
  cases x using Fin.cases with
  | zero => simp [extendPerm_zero]
  | succ j => simp [extendPerm_succ]

lemma conjAct_pow {n : ℕ} (π c : Equiv.Perm (Fin (n + 1))) (k : ℕ) :
    conjAct π c ^ k = conjAct π (c ^ k) := by
  induction k with
  | zero => simp [conjAct]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp [conjAct, mul_assoc]

lemma isFullCycle_pow_inj {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c) :
    Function.Injective (fun k : Fin (n + 1) => (c ^ k.1) 0) := by
  have : Finite (Fin (n + 1)) := ⟨Equiv.refl _⟩
  exact Finite.injective_iff_surjective.mpr hc

lemma isFullCycle_pow_succ_zero {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c) :
    (c ^ (n + 1)) 0 = 0 := by
  have hinj := isFullCycle_pow_inj hc
  obtain ⟨k, hk⟩ := hc ((c ^ (n + 1)) 0)
  by_cases hk0 : k = 0
  · subst hk0
    simpa using hk.symm
  · exfalso
    have hk_pos : 0 < k.1 := Fin.pos_iff_ne_zero.mpr hk0
    let d : Fin (n + 1) := ⟨n + 1 - k.1, by omega⟩
    have hd0 : d ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [d] at hv
      omega
    have hpow : (c ^ k.1) ((c ^ d.1) 0) = (c ^ k.1) 0 := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hsum : k.1 + d.1 = n + 1 := by
        dsimp [d]
        omega
      rw [hsum, ← hk]
    have hd_zero : (c ^ d.1) 0 = (c ^ (0 : Fin (n + 1)).1) 0 :=
      (c ^ k.1).injective hpow
    exact hd0 (hinj hd_zero)

lemma isFullCycle_pow_n_plus_one {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c) :
    c ^ (n + 1) = 1 := by
  refine Equiv.ext fun x => ?_
  obtain ⟨k, rfl⟩ := hc x
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm (n + 1) k.1, pow_add, Equiv.Perm.mul_apply,
    isFullCycle_pow_succ_zero hc]
  rfl

lemma permToCycle_isFullCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsFullCycle (permToCycle σ) := by
  intro y
  refine ⟨(extendPerm σ)⁻¹ y, ?_⟩
  change (conjAct (extendPerm σ) (stdCycle n) ^ ((extendPerm σ)⁻¹ y).1) 0 = y
  rw [conjAct_pow, conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, extendPerm_inv,
    extendPerm_zero, stdCycle_pow_val, ← extendPerm_inv]
  exact (extendPerm σ).apply_symm_apply y

lemma permToCycle_injective {n : ℕ} : Function.Injective (@permToCycle n) := by
  intro σ₁ σ₂ h
  ext j
  have h1 := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p ^ (j.1 + 1)) 0) h
  have eval_ptc : ∀ σ : Equiv.Perm (Fin n),
      (permToCycle σ ^ (j.1 + 1)) 0 = (σ j).succ := by
    intro σ
    change (conjAct (extendPerm σ) (stdCycle n) ^ (j.1 + 1)) 0 = (σ j).succ
    rw [conjAct_pow, conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, extendPerm_inv,
      extendPerm_zero]
    erw [stdCycle_pow_val n j.succ]
    exact extendPerm_succ σ j
  rw [eval_ptc σ₁, eval_ptc σ₂] at h1
  exact congrArg Fin.val (Fin.succ_inj.mp h1)

lemma permToCycle_surjective {n : ℕ} (c : Equiv.Perm (Fin (n + 1))) (hc : IsFullCycle c) :
    ∃ σ : Equiv.Perm (Fin n), permToCycle σ = c := by
  let f : Fin (n + 1) → Fin (n + 1) := fun k => (c ^ k.1) 0
  have hinj : Function.Injective f := isFullCycle_pow_inj hc
  have hne0 : ∀ j : Fin n, f j.succ ≠ 0 := by
    intro j hj
    have h0 : f 0 = 0 := by simp [f]
    exact Fin.succ_ne_zero j (hinj (hj.trans h0.symm))
  let g : Fin n → Fin n := fun j => (f j.succ).pred (hne0 j)
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ hj
    have hsucc : f j₁.succ = f j₂.succ := by
      have := congrArg Fin.succ hj
      simpa [g] using this
    exact Fin.succ_inj.mp (hinj hsucc)
  have : Finite (Fin n) := ⟨Equiv.refl _⟩
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g hg_bij
  refine ⟨σ, ?_⟩
  have hext : ∀ k : Fin (n + 1), extendPerm σ k = f k := by
    intro k
    cases k using Fin.cases with
    | zero => simp [extendPerm_zero, f]
    | succ j =>
      rw [extendPerm_succ]
      change (g j).succ = f j.succ
      simp [g]
  refine Equiv.ext fun x => ?_
  obtain ⟨k, rfl⟩ := hc x
  change permToCycle σ (f k) = c (f k)
  rw [← hext k, permToCycle, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hinv : (extendPerm σ)⁻¹ ((extendPerm σ) k) = k := (extendPerm σ).symm_apply_apply k
  rw [hinv]
  by_cases hkn : k.1 = n
  · have hstd : stdCycle n k = 0 := by
      apply Fin.ext
      exact stdCycle_val_eq n k hkn
    rw [hstd, extendPerm_zero, hext]
    have hc_succ : c (f k) = (c ^ (n + 1)) 0 := by
      dsimp [f]
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hkn]
    rw [hc_succ, isFullCycle_pow_succ_zero hc]
  · have hklt : k.1 < n := by omega
    have hstd : stdCycle n k = ⟨k.1 + 1, by omega⟩ := by
      apply Fin.ext
      exact stdCycle_val_lt n k hklt
    rw [hstd, hext, hext]
    dsimp [f]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']

lemma conjAct_extendPerm_permToCycle {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    conjAct (extendPerm π) (permToCycle σ) = permToCycle (π * σ) := by
  simp [conjAct, permToCycle, extendPerm_mul, extendPerm_inv, mul_assoc]

lemma conjAct_isFullCycle (n : ℕ) (π c : Equiv.Perm (Fin (n + 1))) (hc : IsFullCycle c) :
    IsFullCycle (conjAct π c) := by
  intro y
  obtain ⟨a, ha⟩ := hc (π⁻¹ 0)
  obtain ⟨b, hb⟩ := hc (π⁻¹ y)
  by_cases hle : a.1 ≤ b.1
  · refine ⟨⟨b.1 - a.1, by omega⟩, ?_⟩
    rw [conjAct_pow, conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← ha, ← Equiv.Perm.mul_apply (c ^ _), ← pow_add]
    have hsum : b.1 - a.1 + a.1 = b.1 := by omega
    rw [hsum, hb]
    exact π.apply_symm_apply y
  · refine ⟨⟨n + 1 + b.1 - a.1, by omega⟩, ?_⟩
    rw [conjAct_pow, conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← ha, ← Equiv.Perm.mul_apply (c ^ _), ← pow_add]
    have hsum : n + 1 + b.1 - a.1 + a.1 = (n + 1) + b.1 := by omega
    rw [hsum, pow_add, Equiv.Perm.mul_apply, isFullCycle_pow_n_plus_one hc,
      Equiv.Perm.one_apply, hb]
    exact π.apply_symm_apply y

lemma spliceEquiv_inl_val (n m : ℕ) (i : Fin (n + 1)) (x : {x : Fin (n + 2) // x ≠ i.succ}) :
    (spliceEquiv n m i (Sum.inl x)).1 = if x.1.1 ≤ i.1 then x.1.1 else x.1.1 + m := by
  dsimp [spliceEquiv]
  split_ifs <;> rfl

lemma spliceEquiv_inr_val (n m : ℕ) (i : Fin (n + 1)) (y : {y : Fin (m + 2) // y ≠ 0}) :
    (spliceEquiv n m i (Sum.inr y)).1 = i.1 + y.1.1 := rfl

lemma cycleComp_pow (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (k : ℕ) (z : Fin (n + m + 2)) :
    (cycleComp c₁ c₂ i h₁ h₂ ^ k) z =
      spliceEquiv n m i ((splicePerm c₁ c₂ i h₁ h₂ ^ k) ((spliceEquiv n m i).symm z)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp [cycleComp]
    rw [pow_succ', Equiv.Perm.mul_apply]
    simp

lemma spliceEquiv_symm_zero (n m : ℕ) (i : Fin (n + 1)) :
    (spliceEquiv n m i).symm 0 = Sum.inl ⟨0, (Fin.succ_ne_zero i).symm⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [spliceEquiv]

lemma cycleComp_isFullCycle (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2)))
    (c₂ : Equiv.Perm (Fin (m + 2))) (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0)
    (hc₁ : IsFullCycle c₁) (hc₂ : IsFullCycle c₂) :
    IsFullCycle (cycleComp c₁ c₂ i h₁ h₂) := by
  let s := splicePerm c₁ c₂ i h₁ h₂
  let x₀ : {x : Fin (n + 2) // x ≠ i.succ} := ⟨0, (Fin.succ_ne_zero i).symm⟩
  have hinj₁ := isFullCycle_pow_inj hc₁
  have hinj₂ := isFullCycle_pow_inj hc₂
  obtain ⟨a, ha⟩ := hc₁ i.succ
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    exact (Fin.succ_ne_zero i) ha.symm
  have ha_pos : 0 < a.1 := Fin.pos_iff_ne_zero.mpr ha0
  have hseg1 : ∀ t : ℕ, t < a.1 →
      ∃ hne : (c₁ ^ t) 0 ≠ i.succ, (s ^ t) (Sum.inl x₀) = Sum.inl ⟨(c₁ ^ t) 0, hne⟩ := by
    intro t ht
    induction t with
    | zero => exact ⟨(Fin.succ_ne_zero i).symm, rfl⟩
    | succ t ih =>
      obtain ⟨hne_t, ht_eq⟩ := ih (by omega)
      have hne_next : (c₁ ^ (t + 1)) 0 ≠ i.succ := by
        intro heq
        rw [← ha] at heq
        have hidx := hinj₁ (a₁ := ⟨t + 1, by omega⟩) (a₂ := a) heq
        have hv := congrArg Fin.val hidx
        dsimp at hv
        omega
      refine ⟨hne_next, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ht_eq]
      have hpow : c₁ ((c₁ ^ t) 0) = (c₁ ^ (t + 1)) 0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      dsimp [s, splicePerm]
      simp [hpow, hne_next]
  have ha_step : (s ^ a.1) (Sum.inl x₀) = Sum.inr ⟨c₂ 0, h₂⟩ := by
    obtain ⟨hne_prev, hprev⟩ := hseg1 (a.1 - 1) (by omega)
    have hsplit : a.1 = (a.1 - 1) + 1 := by omega
    rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hprev]
    have hhit : c₁ ((c₁ ^ (a.1 - 1)) 0) = i.succ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hsplit, ha]
    dsimp [s, splicePerm]
    simp [hhit]
  have hseg2 : ∀ u : ℕ, u ≤ m →
      ∃ hne : (c₂ ^ (u + 1)) 0 ≠ 0,
        (s ^ (a.1 + u)) (Sum.inl x₀) = Sum.inr ⟨(c₂ ^ (u + 1)) 0, hne⟩ := by
    intro u hu
    induction u with
    | zero =>
      refine ⟨by simpa using h₂, ?_⟩
      simp [ha_step]
    | succ u ih =>
      obtain ⟨hne_u, hu_eq⟩ := ih (by omega)
      have hne_next : (c₂ ^ (u + 1 + 1)) 0 ≠ 0 := by
        intro heq
        have h0 : (c₂ ^ (0 : Fin (m + 2)).1) 0 = 0 := by simp
        have hidx := hinj₂ (a₁ := ⟨u + 1 + 1, by omega⟩) (a₂ := 0) (heq.trans h0.symm)
        have hv := congrArg Fin.val hidx
        dsimp at hv
        omega
      refine ⟨hne_next, ?_⟩
      have hsplit : a.1 + (u + 1) = (a.1 + u) + 1 := by omega
      rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hu_eq]
      have hpow : c₂ ((c₂ ^ (u + 1)) 0) = (c₂ ^ (u + 1 + 1)) 0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      dsimp [s, splicePerm]
      simp [hpow, hne_next]
  have hjump2 : (s ^ (a.1 + m + 1)) (Sum.inl x₀) = Sum.inl ⟨c₁ i.succ, h₁⟩ := by
    obtain ⟨hne_m, hm_eq⟩ := hseg2 m le_rfl
    rw [pow_succ', Equiv.Perm.mul_apply, hm_eq]
    have hhit : c₂ ((c₂ ^ (m + 1)) 0) = 0 := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact isFullCycle_pow_succ_zero hc₂
    dsimp [s, splicePerm]
    simp [hhit]
  have hseg3 : ∀ v : ℕ, v ≤ n + 1 - (a.1 + 1) →
      ∃ hne : (c₁ ^ (a.1 + 1 + v)) 0 ≠ i.succ,
        (s ^ (a.1 + m + 1 + v)) (Sum.inl x₀) = Sum.inl ⟨(c₁ ^ (a.1 + 1 + v)) 0, hne⟩ := by
    intro v hv
    induction v with
    | zero =>
      have hpow : (c₁ ^ (a.1 + 1 + 0)) 0 = c₁ i.succ := by
        simp [pow_succ', Equiv.Perm.mul_apply, ha]
      have hne : (c₁ ^ (a.1 + 1 + 0)) 0 ≠ i.succ := by simpa [hpow] using h₁
      refine ⟨hne, ?_⟩
      simpa [hpow] using hjump2
    | succ v ih =>
      obtain ⟨hne_v, hv_eq⟩ := ih (by omega)
      have hne_next : (c₁ ^ (a.1 + 1 + (v + 1))) 0 ≠ i.succ := by
        intro heq
        rw [← ha] at heq
        have hidx := hinj₁ (a₁ := ⟨a.1 + 1 + (v + 1), by omega⟩) (a₂ := a) heq
        have hv' := congrArg Fin.val hidx
        dsimp at hv'
        omega
      refine ⟨hne_next, ?_⟩
      have hsplit : a.1 + m + 1 + (v + 1) = (a.1 + m + 1 + v) + 1 := by omega
      rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hv_eq]
      have hpow : c₁ ((c₁ ^ (a.1 + 1 + v)) 0) = (c₁ ^ (a.1 + 1 + (v + 1))) 0 := by
        have hadd : a.1 + 1 + (v + 1) = (a.1 + 1 + v) + 1 := by omega
        rw [hadd, ← Equiv.Perm.mul_apply, ← pow_succ']
      dsimp [s, splicePerm]
      simp [hpow, hne_next]
  intro y
  have hy_eq : ∃ k : Fin (n + m + 2),
      (s ^ k.1) (Sum.inl x₀) = (spliceEquiv n m i).symm y := by
    cases hsymm : (spliceEquiv n m i).symm y with
    | inl x =>
      obtain ⟨t, ht⟩ := hc₁ x.1
      have hta : t.1 ≠ a.1 := by
        intro heq
        have hta' : t = a := Fin.ext heq
        rw [hta', ha] at ht
        exact x.2 ht.symm
      by_cases hlt : t.1 < a.1
      · refine ⟨⟨t.1, by omega⟩, ?_⟩
        obtain ⟨_, hseq⟩ := hseg1 t.1 hlt
        rw [hseq]
        congr 1
        exact Subtype.ext ht
      · have hgt : a.1 + 1 ≤ t.1 := by omega
        refine ⟨⟨t.1 + m, by omega⟩, ?_⟩
        obtain ⟨_, hseq⟩ := hseg3 (t.1 - (a.1 + 1)) (by omega)
        have hk1 : a.1 + m + 1 + (t.1 - (a.1 + 1)) = t.1 + m := by omega
        have hk2 : a.1 + 1 + (t.1 - (a.1 + 1)) = t.1 := by omega
        rw [hk1] at hseq
        change (s ^ (t.1 + m)) (Sum.inl x₀) = Sum.inl x
        rw [hseq]
        congr 1
        apply Subtype.ext
        dsimp
        rw [hk2, ht]
    | inr z =>
      obtain ⟨u, hu⟩ := hc₂ z.1
      have hu0 : u ≠ 0 := by
        intro h
        rw [h] at hu
        exact z.2 (by simpa using hu.symm)
      have hu_pos : 0 < u.1 := Fin.pos_iff_ne_zero.mpr hu0
      refine ⟨⟨a.1 + (u.1 - 1), by omega⟩, ?_⟩
      obtain ⟨_, hseq⟩ := hseg2 (u.1 - 1) (by omega)
      have hu1 : u.1 - 1 + 1 = u.1 := by omega
      change (s ^ (a.1 + (u.1 - 1))) (Sum.inl x₀) = Sum.inr z
      rw [hseq]
      congr 1
      apply Subtype.ext
      dsimp
      rw [hu1, hu]
  obtain ⟨k, hk⟩ := hy_eq
  refine ⟨k, ?_⟩
  rw [cycleComp_pow, spliceEquiv_symm_zero, hk, Equiv.apply_symm_apply]

lemma cycleComp_inl_val (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0)
    (x : Fin (n + 2)) (hx : x ≠ i.succ) (z : Fin (n + m + 2))
    (hz : z = spliceEquiv n m i (Sum.inl ⟨x, hx⟩)) :
    (cycleComp c₁ c₂ i h₁ h₂ z).1 =
      if c₁ x = i.succ then i.1 + (c₂ 0).1
      else if (c₁ x).1 ≤ i.1 then (c₁ x).1 else (c₁ x).1 + m := by
  rw [hz]
  dsimp [cycleComp]
  rw [(spliceEquiv n m i).symm_apply_apply]
  dsimp [splicePerm]
  by_cases h : c₁ x = i.succ
  · simp [h, spliceEquiv_inr_val]
  · simp [h, spliceEquiv_inl_val]

lemma cycleComp_inr_val (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0)
    (y : Fin (m + 2)) (hy : y ≠ 0) (z : Fin (n + m + 2))
    (hz : z = spliceEquiv n m i (Sum.inr ⟨y, hy⟩)) :
    (cycleComp c₁ c₂ i h₁ h₂ z).1 =
      if c₂ y = 0 then (if (c₁ i.succ).1 ≤ i.1 then (c₁ i.succ).1 else (c₁ i.succ).1 + m)
      else i.1 + (c₂ y).1 := by
  rw [hz]
  dsimp [cycleComp]
  rw [(spliceEquiv n m i).symm_apply_apply]
  dsimp [splicePerm]
  by_cases h : c₂ y = 0
  · simp [h, spliceEquiv_inl_val]
  · simp [h, spliceEquiv_inr_val]

lemma cycleComp_right_unit (n : ℕ) (c : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (h₁ : c i.succ ≠ i.succ) (h₂ : stdCycle 1 0 ≠ 0) :
    cycleComp c (stdCycle 1) i h₁ h₂ = c := by
  ext z
  have hstd0 : stdCycle 1 0 = 1 := by apply Fin.ext; simp [stdCycle, rot]
  have hstd1 : stdCycle 1 1 = 0 := by apply Fin.ext; simp [stdCycle, rot]
  by_cases hle : z.1 ≤ i.1
  · have hz : z = spliceEquiv n 0 i (Sum.inl ⟨z, by
        intro heq; have hv := congrArg Fin.val heq; simp at hv; omega⟩) := by
      apply Fin.ext; simp [spliceEquiv]
    rw [cycleComp_inl_val n 0 c (stdCycle 1) i h₁ h₂ z _ z hz]
    by_cases hc : c z = i.succ
    · simp [hc, hstd0]
    · simp [hc]
  · by_cases heq : z.1 = i.1 + 1
    · have hz_eq : z = i.succ := Fin.ext heq
      have hz : z = spliceEquiv n 0 i (Sum.inr ⟨1, by decide⟩) := by
        apply Fin.ext; simp [spliceEquiv, heq]
      rw [cycleComp_inr_val n 0 c (stdCycle 1) i h₁ h₂ 1 (by decide) z hz, hstd1]
      simp [hz_eq]
    · have hz : z = spliceEquiv n 0 i (Sum.inl ⟨z, by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
        apply Fin.ext; simp [spliceEquiv]
      rw [cycleComp_inl_val n 0 c (stdCycle 1) i h₁ h₂ z _ z hz]
      by_cases hc : c z = i.succ
      · simp [hc, hstd0]
      · simp [hc]

lemma cycleComp_left_unit (m : ℕ) (c : Equiv.Perm (Fin (m + 2)))
    (h₁ : stdCycle 1 (0 : Fin 1).succ ≠ (0 : Fin 1).succ) (h₂ : c 0 ≠ 0) (z : Fin (m + 2)) :
    (cycleComp (stdCycle 1) c 0 h₁ h₂ (z.cast (by omega))).1 = (c z).1 := by
  have hstd0 : stdCycle 1 0 = 1 := by apply Fin.ext; simp [stdCycle, rot]
  have hstd1 : stdCycle 1 1 = 0 := by apply Fin.ext; simp [stdCycle, rot]
  by_cases hz0 : z.1 = 0
  · have hz0' : z = 0 := Fin.ext hz0
    have hz : z.cast (by omega) = spliceEquiv 0 m 0 (Sum.inl ⟨0, by decide⟩) := by
      apply Fin.ext; simp [spliceEquiv, hz0]
    rw [cycleComp_inl_val 0 m (stdCycle 1) c 0 h₁ h₂ 0 (by decide) _ hz, hstd0]
    simp [hz0']
  · have hz : z.cast (by omega) = spliceEquiv 0 m 0 (Sum.inr ⟨z, Fin.ne_of_val_ne hz0⟩) := by
      apply Fin.ext; simp [spliceEquiv]
    rw [cycleComp_inr_val 0 m (stdCycle 1) c 0 h₁ h₂ z _ _ hz]
    erw [hstd1]
    by_cases hc : c z = 0
    · simp [hc]
    · simp [hc]

lemma cycleComp_cyclic_zero (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 2)))
    (c₂ : Equiv.Perm (Fin (m + 2)))
    (h₁ : c₁ (0 : Fin (n + 1)).succ ≠ (0 : Fin (n + 1)).succ) (h₂ : c₂ 0 ≠ 0)
    (h₁' : conjAct (rot (m + 1)) c₂ (Fin.last m).succ ≠ (Fin.last m).succ)
    (h₂' : conjAct (rot (n + 1)) c₁ 0 ≠ 0) (z : Fin (n + m + 2)) :
    (conjAct (rot (n + m + 1)) (cycleComp c₁ c₂ 0 h₁ h₂) z).1 =
      (cycleComp (conjAct (rot (m + 1)) c₂) (conjAct (rot (n + 1)) c₁)
        (Fin.last m) h₁' h₂' (z.cast (by omega))).1 := by
  have hlhs_rw : (conjAct (rot (n + m + 1)) (cycleComp c₁ c₂ 0 h₁ h₂) z).1 =
      (rot (n + m + 1) (cycleComp c₁ c₂ 0 h₁ h₂ (stdCycle (n + m + 1) z))).1 := rfl
  rw [hlhs_rw, rot_val]
  by_cases hzm : z.1 ≤ m
  · let y : Fin (m + 2) := ⟨z.1 + 1, by omega⟩
    have hy0 : y ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [y] at this; omega
    have hzL : stdCycle (n + m + 1) z = spliceEquiv n m 0 (Sum.inr ⟨y, hy0⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inr_val, stdCycle_val]
      have hne : z.1 ≠ n + m + 1 := by omega
      simp [hne, y]
    have hzR : z.cast (by omega) =
        spliceEquiv m n (Fin.last m) (Sum.inl ⟨⟨z.1, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val]
      simp [hzm]
    rw [cycleComp_inr_val n m c₁ c₂ 0 h₁ h₂ y hy0 _ hzL]
    rw [cycleComp_inl_val m n _ _ (Fin.last m) h₁' h₂' ⟨z.1, by omega⟩ _ _ hzR]
    have hc2_eq : (conjAct (rot (m + 1)) c₂ ⟨z.1, by omega⟩).1 =
        (rot (m + 1) (c₂ y)).1 := by
      have hstd : (rot (m + 1))⁻¹ ⟨z.1, by omega⟩ = y := by
        apply Fin.ext
        change (stdCycle (m + 1) ⟨z.1, by omega⟩).1 = y.1
        rw [stdCycle_val]
        have hne : z.1 ≠ m + 1 := by omega
        simp [hne, y]
      rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hstd]
    have hcond : conjAct (rot (m + 1)) c₂ ⟨z.1, by omega⟩ = (Fin.last m).succ ↔ c₂ y = 0 := by
      constructor
      · intro h
        have hv := congrArg Fin.val h
        rw [hc2_eq, rot_val] at hv
        simp at hv
        apply Fin.ext
        by_cases hc : c₂ y = 0
        · simp [hc]
        · simp [hc] at hv
          omega
      · intro h
        apply Fin.ext
        rw [hc2_eq, h, rot_val]
        simp
    by_cases hc2 : c₂ y = 0
    · have hc2' : conjAct (rot (m + 1)) c₂ ⟨z.1, by omega⟩ = (Fin.last m).succ := hcond.mpr hc2
      simp only [hc2, hc2', ↓reduceIte]
      have hc1_eq : (conjAct (rot (n + 1)) c₁ 0).1 = (rot (n + 1) (c₁ (0 : Fin (n + 1)).succ)).1 := by
        have hstd : (rot (n + 1))⁻¹ (0 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := by
          apply Fin.ext
          change (stdCycle (n + 1) 0).1 = 1
          rw [stdCycle_val]
          simp
        rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hstd]
      rw [hc1_eq, rot_val]
      have hc1_ne1 : (c₁ 1).1 ≠ 1 := by
        intro heq
        exact h₁ (Fin.ext heq)
      by_cases hc10 : c₁ 1 = 0
      · simp [hc10]
        omega
      · have hne0 : (c₁ 1).1 ≠ 0 := fun h0 => hc10 (Fin.ext h0)
        simp [hne0]
        omega
    · have hc2' : conjAct (rot (m + 1)) c₂ ⟨z.1, by omega⟩ ≠ (Fin.last m).succ :=
        fun h => hc2 (hcond.mp h)
      simp only [hc2, hc2', ↓reduceIte, Fin.val_last]
      rw [hc2_eq, rot_val]
      have hne0 : (c₂ y).1 ≠ 0 := fun h => hc2 (Fin.ext h)
      have hle_m : (c₂ y).1 - 1 ≤ m := by omega
      simp [hne0, hle_m]
  · let x : Fin (n + 2) := if h : z.1 = n + m + 1 then 0 else ⟨z.1 + 1 - m, by omega⟩
    have hx_ne : x ≠ (0 : Fin (n + 1)).succ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [x] at hv
      split_ifs at hv <;> simp at hv
      omega
    have hzL : stdCycle (n + m + 1) z = spliceEquiv n m 0 (Sum.inl ⟨x, hx_ne⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val, stdCycle_val]
      dsimp [x]
      split_ifs with h1 <;> simp at * <;> omega
    let yR : Fin (n + 2) := ⟨z.1 - m, by omega⟩
    have hyR0 : yR ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [yR] at this; omega
    have hzR : z.cast (by omega) = spliceEquiv m n (Fin.last m) (Sum.inr ⟨yR, hyR0⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inr_val]
      simp [yR]
      omega
    rw [cycleComp_inl_val n m c₁ c₂ 0 h₁ h₂ x hx_ne _ hzL]
    rw [cycleComp_inr_val m n _ _ (Fin.last m) h₁' h₂' yR hyR0 _ hzR]
    have hstd_yR : stdCycle (n + 1) yR = x := by
      have hz_lt := z.2
      apply Fin.ext
      rw [stdCycle_val]
      by_cases hzend : z.1 = n + m + 1
      · have hyR : yR.1 = n + 1 := by dsimp [yR]; omega
        simp [x, hzend, hyR]
      · have hyR' : z.1 - m ≠ n + 1 := by omega
        dsimp [yR, x]
        simp [hyR', hzend]
        omega
    have hc1_eq : (conjAct (rot (n + 1)) c₁ yR).1 = (rot (n + 1) (c₁ x)).1 := by
      rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change (rot (n + 1) (c₁ (stdCycle (n + 1) yR))).1 = _
      rw [hstd_yR]
    have hcond : conjAct (rot (n + 1)) c₁ yR = 0 ↔ c₁ x = (0 : Fin (n + 1)).succ := by
      constructor
      · intro h
        have hv := congrArg Fin.val h
        rw [hc1_eq, rot_val] at hv
        simp at hv
        apply Fin.ext
        by_cases hc : c₁ x = 0
        · simp [hc] at hv
        · simp [hc] at hv
          have hne0 : (c₁ x).1 ≠ 0 := fun h0 => hc (Fin.ext h0)
          simp
          omega
      · intro h
        apply Fin.ext
        rw [hc1_eq, h, rot_val]
        simp
    by_cases hc1 : c₁ x = (0 : Fin (n + 1)).succ
    · have hc1' : conjAct (rot (n + 1)) c₁ yR = 0 := hcond.mpr hc1
      simp only [hc1, hc1', ↓reduceIte, Fin.val_last]
      have hc2_eq : (conjAct (rot (m + 1)) c₂ (Fin.last m).succ).1 =
          (rot (m + 1) (c₂ 0)).1 := by
        have hstd : (rot (m + 1))⁻¹ (Fin.last m).succ = 0 := by
          apply Fin.ext
          change (stdCycle (m + 1) ⟨m + 1, by omega⟩).1 = 0
          rw [stdCycle_val]
          simp
        rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        erw [hstd]
      rw [hc2_eq, rot_val]
      have hc2_ne0 : (c₂ 0).1 ≠ 0 := fun h => h₂ (Fin.ext h)
      have hle_m : (c₂ 0).1 - 1 ≤ m := by omega
      simp [hc2_ne0, hle_m]
    · have hc1' : conjAct (rot (n + 1)) c₁ yR ≠ 0 := fun h => hc1 (hcond.mp h)
      simp only [hc1, hc1', ↓reduceIte]
      rw [hc1_eq, rot_val]
      have hc1_ne1 : (c₁ x).1 ≠ 1 := fun h => hc1 (Fin.ext h)
      by_cases hc10 : (c₁ x).1 = 0
      · simp [hc10]
        omega
      · simp [hc10]
        omega

lemma cycleComp_cyclic_succ (n m : ℕ) (c₁ : Equiv.Perm (Fin (n + 3)))
    (c₂ : Equiv.Perm (Fin (m + 2))) (j : Fin (n + 1))
    (h₁ : c₁ j.succ.succ ≠ j.succ.succ) (h₂ : c₂ 0 ≠ 0)
    (h₁' : conjAct (rot (n + 2)) c₁ j.castSucc.succ ≠ j.castSucc.succ)
    (z : Fin ((n + 1) + m + 2)) :
    (conjAct (rot ((n + 1) + m + 1)) (cycleComp c₁ c₂ j.succ h₁ h₂) z).1 =
      (cycleComp (conjAct (rot (n + 2)) c₁) c₂ j.castSucc h₁' h₂ z).1 := by
  have hlhs_rw : (conjAct (rot ((n + 1) + m + 1)) (cycleComp c₁ c₂ j.succ h₁ h₂) z).1 =
      (rot ((n + 1) + m + 1) (cycleComp c₁ c₂ j.succ h₁ h₂ (stdCycle ((n + 1) + m + 1) z))).1 := rfl
  rw [hlhs_rw, rot_val]
  by_cases hzj : z.1 ≤ j.1
  · let x : Fin (n + 3) := ⟨z.1 + 1, by omega⟩
    have hx_ne : x ≠ j.succ.succ := by
      intro h; have hv := congrArg Fin.val h; dsimp [x] at hv; simp at hv; omega
    have hzL : stdCycle ((n + 1) + m + 1) z = spliceEquiv (n + 1) m j.succ (Sum.inl ⟨x, hx_ne⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val, stdCycle_val]
      have hne : z.1 ≠ (n + 1) + m + 1 := by omega
      simp [hne, x, hzj]
    have hzR : z = spliceEquiv (n + 1) m j.castSucc (Sum.inl ⟨⟨z.1, by omega⟩, by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val]
      simp [hzj]
    rw [cycleComp_inl_val (n + 1) m c₁ c₂ j.succ h₁ h₂ x hx_ne _ hzL]
    rw [cycleComp_inl_val (n + 1) m _ c₂ j.castSucc h₁' h₂ ⟨z.1, by omega⟩ _ z hzR]
    have hc1_eq : (conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩).1 = (rot (n + 2) (c₁ x)).1 := by
      have hstd : (rot (n + 2))⁻¹ ⟨z.1, by omega⟩ = x := by
        apply Fin.ext
        change (stdCycle (n + 2) ⟨z.1, by omega⟩).1 = x.1
        rw [stdCycle_val]
        have hj_lt := j.2
        have hne : z.1 ≠ n + 2 := by omega
        simp [hne, x]
      rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hstd]
    have hcond : conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩ = j.castSucc.succ ↔ c₁ x = j.succ.succ := by
      have hj_lt := j.2
      constructor
      · intro h
        have hv := congrArg Fin.val h
        rw [hc1_eq, rot_val] at hv
        simp at hv
        apply Fin.ext
        by_cases hc : c₁ x = 0
        · simp [hc] at hv; omega
        · simp [hc] at hv
          have hne0 : (c₁ x).1 ≠ 0 := fun h0 => hc (Fin.ext h0)
          simp; omega
      · intro h
        apply Fin.ext
        rw [hc1_eq, h, rot_val]
        simp
    by_cases hc1 : c₁ x = j.succ.succ
    · have hc1' : conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩ = j.castSucc.succ := hcond.mpr hc1
      simp only [hc1, hc1', ↓reduceIte]
      have hc2_ne0 : (c₂ 0).1 ≠ 0 := fun h => h₂ (Fin.ext h)
      simp
    · have hj_lt := j.2
      have hc1' : conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩ ≠ j.castSucc.succ :=
        fun h => hc1 (hcond.mp h)
      simp only [hc1, hc1', ↓reduceIte]
      rw [hc1_eq, rot_val]
      have hc1_ne : (c₁ x).1 ≠ j.1 + 2 := fun h => hc1 (Fin.ext (by simpa using h))
      by_cases hc10 : (c₁ x).1 = 0
      · simp [hc10]
        split_ifs <;> omega
      · simp [hc10]
        split_ifs <;> simp at * <;> omega
  · by_cases hzmid : z.1 ≤ j.1 + m + 1
    · let y : Fin (m + 2) := ⟨z.1 - j.1, by omega⟩
      have hy0 : y ≠ 0 := by intro h; have hv := congrArg Fin.val h; dsimp [y] at hv; omega
      have hzL : stdCycle ((n + 1) + m + 1) z = spliceEquiv (n + 1) m j.succ (Sum.inr ⟨y, hy0⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inr_val, stdCycle_val]
        have hne : z.1 ≠ (n + 1) + m + 1 := by omega
        simp [hne, y]
        omega
      have hzR : z = spliceEquiv (n + 1) m j.castSucc (Sum.inr ⟨y, hy0⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inr_val]
        simp [y]
        omega
      rw [cycleComp_inr_val (n + 1) m c₁ c₂ j.succ h₁ h₂ y hy0 _ hzL]
      rw [cycleComp_inr_val (n + 1) m _ c₂ j.castSucc h₁' h₂ y hy0 z hzR]
      by_cases hc2 : c₂ y = 0
      · have hj_lt := j.2
        simp only [hc2, ↓reduceIte]
        have hc1_eq : (conjAct (rot (n + 2)) c₁ j.castSucc.succ).1 =
            (rot (n + 2) (c₁ j.succ.succ)).1 := by
          have hstd : (rot (n + 2))⁻¹ j.castSucc.succ = j.succ.succ := by
            apply Fin.ext
            change (stdCycle (n + 2) j.castSucc.succ).1 = j.succ.succ.1
            rw [stdCycle_val]
            have hj_ne : j.1 ≠ n + 1 := by omega
            have hne : (j.castSucc.succ).1 ≠ n + 2 := by simp; omega
            simp [hj_ne]
          rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hstd]
        rw [hc1_eq, rot_val]
        have hc1_ne : (c₁ j.succ.succ).1 ≠ j.1 + 2 := fun h => h₁ (Fin.ext (by simpa using h))
        by_cases hc10 : (c₁ j.succ.succ).1 = 0
        · simp [hc10]
          split_ifs <;> omega
        · simp [hc10]
          split_ifs <;> simp at * <;> omega
      · simp only [hc2, ↓reduceIte]
        have hne0 : j.1 + 1 + (c₂ y).1 ≠ 0 := by omega
        simp
    · let xL : Fin (n + 3) :=
          if h : z.1 = (n + 1) + m + 1 then 0 else ⟨z.1 + 1 - m, by omega⟩
      have hxL_ne : xL ≠ j.succ.succ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [xL] at hv
        split_ifs at hv <;> simp at hv
        omega
      have hzL : stdCycle ((n + 1) + m + 1) z =
          spliceEquiv (n + 1) m j.succ (Sum.inl ⟨xL, hxL_ne⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inl_val, stdCycle_val]
        dsimp [xL]
        split_ifs with h1 <;> simp at * <;> omega
      let xR : Fin (n + 3) := ⟨z.1 - m, by omega⟩
      have hxR_ne : xR ≠ j.castSucc.succ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [xR] at hv
        omega
      have hzR : z = spliceEquiv (n + 1) m j.castSucc (Sum.inl ⟨xR, hxR_ne⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inl_val]
        dsimp [xR]
        split_ifs with h1 <;> simp at * <;> omega
      rw [cycleComp_inl_val (n + 1) m c₁ c₂ j.succ h₁ h₂ xL hxL_ne _ hzL]
      rw [cycleComp_inl_val (n + 1) m _ c₂ j.castSucc h₁' h₂ xR hxR_ne z hzR]
      have hstd_xR : stdCycle (n + 2) xR = xL := by
        have hz_lt := z.2
        apply Fin.ext
        rw [stdCycle_val]
        by_cases hzend : z.1 = (n + 1) + m + 1
        · have hxR : xR.1 = n + 2 := by dsimp [xR]; omega
          simp [xL, hzend, hxR]
        · have hxR' : z.1 - m ≠ n + 2 := by omega
          dsimp [xR, xL]
          simp [hxR', hzend]
          omega
      have hc1_eq : (conjAct (rot (n + 2)) c₁ xR).1 = (rot (n + 2) (c₁ xL)).1 := by
        rw [conjAct, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        change (rot (n + 2) (c₁ (stdCycle (n + 2) xR))).1 = _
        rw [hstd_xR]
      have hcond : conjAct (rot (n + 2)) c₁ xR = j.castSucc.succ ↔ c₁ xL = j.succ.succ := by
        have hj_lt := j.2
        constructor
        · intro h
          have hv := congrArg Fin.val h
          rw [hc1_eq, rot_val] at hv
          simp at hv
          apply Fin.ext
          by_cases hc : c₁ xL = 0
          · simp [hc] at hv; omega
          · simp [hc] at hv
            have hne0 : (c₁ xL).1 ≠ 0 := fun h0 => hc (Fin.ext h0)
            simp; omega
        · intro h
          apply Fin.ext
          rw [hc1_eq, h, rot_val]
          simp
      by_cases hc1 : c₁ xL = j.succ.succ
      · have hc1' : conjAct (rot (n + 2)) c₁ xR = j.castSucc.succ := hcond.mpr hc1
        simp only [hc1, hc1', ↓reduceIte]
        have hc2_ne0 : (c₂ 0).1 ≠ 0 := fun h => h₂ (Fin.ext h)
        simp
      · have hj_lt := j.2
        have hc1' : conjAct (rot (n + 2)) c₁ xR ≠ j.castSucc.succ :=
          fun h => hc1 (hcond.mp h)
        simp only [hc1, hc1', ↓reduceIte]
        rw [hc1_eq, rot_val]
        have hc1_ne : (c₁ xL).1 ≠ j.1 + 2 := fun h => hc1 (Fin.ext (by simpa using h))
        by_cases hc10 : (c₁ xL).1 = 0
        · simp [hc10]
          split_ifs <;> omega
        · simp [hc10]
          split_ifs <;> simp at * <;> omega

lemma extFrame_zero {n : ℕ} (f : Fin (n + 1) → ℤ) : extFrame f 0 = 0 := by
  simp [extFrame]

lemma extFrame_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    extFrame f j.succ = f j := by
  simp [extFrame]

lemma extFrame_frameAct {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (f : Fin (n + 1) → ℤ)
    (y : Fin (n + 2)) :
    extFrame (frameAct π f) y = extFrame f (π.symm y) - extFrame f (π.symm 0) := by
  cases y using Fin.cases with
  | zero => simp [extFrame_zero]
  | succ j => simp [extFrame_succ, frameAct]

lemma frameAct_one_and_mul (n : ℕ) (π₁ π₂ : Equiv.Perm (Fin (n + 2))) (f : Fin (n + 1) → ℤ) :
    frameAct 1 f = f ∧ frameAct (π₁ * π₂) f = frameAct π₁ (frameAct π₂ f) := by
  constructor
  · ext j
    dsimp [frameAct]
    have h1 : (1 : Equiv.Perm (Fin (n + 2))).symm j.succ = j.succ := rfl
    have h0 : (1 : Equiv.Perm (Fin (n + 2))).symm 0 = 0 := rfl
    rw [h1, h0, extFrame_succ, extFrame_zero]
    omega
  · ext j
    dsimp [frameAct]
    rw [extFrame_frameAct, extFrame_frameAct]
    have h1 : (π₁ * π₂).symm j.succ = π₂.symm (π₁.symm j.succ) := rfl
    have h2 : (π₁ * π₂).symm 0 = π₂.symm (π₁.symm 0) := rfl
    rw [h1, h2]
    omega

lemma frameAct_extendPerm (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (f : Fin (n + 1) → ℤ)
    (j : Fin (n + 1)) :
    frameAct (extendPerm π) f j = f (π.symm j) := by
  dsimp [frameAct]
  have h1 : (extendPerm π).symm j.succ = (π.symm j).succ := by
    change ((extendPerm π)⁻¹) j.succ = (π⁻¹ j).succ
    rw [extendPerm_inv, extendPerm_succ]
  have h2 : (extendPerm π).symm 0 = 0 := by
    change ((extendPerm π)⁻¹) 0 = 0
    rw [extendPerm_inv, extendPerm_zero]
  rw [h1, h2, extFrame_succ, extFrame_zero]
  omega

lemma frameComp_inl (n m : ℕ) (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (i : Fin (n + 1))
    (j : Fin (n + m + 1)) (x : Fin (n + 2)) (hx : x ≠ i.succ)
    (hj : j.succ = spliceEquiv n m i (Sum.inl ⟨x, hx⟩)) :
    frameComp f g i j = extFrame f x := by
  dsimp [frameComp]
  rw [hj, (spliceEquiv n m i).symm_apply_apply]

lemma frameComp_inr (n m : ℕ) (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (i : Fin (n + 1))
    (j : Fin (n + m + 1)) (y : Fin (m + 2)) (hy : y ≠ 0)
    (hj : j.succ = spliceEquiv n m i (Sum.inr ⟨y, hy⟩)) :
    frameComp f g i j = f i + extFrame g y := by
  dsimp [frameComp]
  rw [hj, (spliceEquiv n m i).symm_apply_apply]

lemma extFrame_frameComp (n m : ℕ) (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ)
    (i : Fin (n + 1)) (z : Fin (n + m + 2)) :
    extFrame (frameComp f g i) z =
      match (spliceEquiv n m i).symm z with
      | Sum.inl x => extFrame f x.1
      | Sum.inr y => f i + extFrame g y.1 := by
  cases z using Fin.cases with
  | zero =>
    rw [extFrame_zero, spliceEquiv_symm_zero]
    dsimp
    rw [extFrame_zero]
  | succ j =>
    rw [extFrame_succ]
    rfl

lemma frameComp_right_unit (n : ℕ) (f : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    frameComp f (fun _ : Fin 1 => (0 : ℤ)) i = f := by
  ext j
  by_cases hj : j = i
  · subst hj
    have hj_eq : j.succ = spliceEquiv n 0 j (Sum.inr ⟨1, by decide⟩) := by
      apply Fin.ext; simp [spliceEquiv]
    rw [frameComp_inr n 0 f _ j j 1 (by decide) hj_eq]
    simp [extFrame]
  · have hne : j.succ ≠ i.succ := fun h => hj (Fin.succ_inj.mp h)
    have hj_eq : j.succ = spliceEquiv n 0 i (Sum.inl ⟨j.succ, hne⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val]
      simp
    rw [frameComp_inl n 0 f _ i j j.succ hne hj_eq, extFrame_succ]

lemma frameComp_left_unit (m : ℕ) (g : Fin (m + 1) → ℤ) (j : Fin (m + 1)) :
    frameComp (fun _ : Fin 1 => (0 : ℤ)) g 0 (j.cast (by omega)) = g j := by
  have hj_eq : (j.cast (by omega) : Fin (0 + m + 1)).succ =
      spliceEquiv 0 m 0 (Sum.inr ⟨j.succ, Fin.succ_ne_zero j⟩) := by
    apply Fin.ext
    rw [spliceEquiv_inr_val]
    simp
  rw [frameComp_inr 0 m _ g 0 _ j.succ (Fin.succ_ne_zero j) hj_eq, extFrame_succ]
  simp

lemma fin_one_ne_zero (k : ℕ) : (1 : Fin (k + 2)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

lemma frameAct_rot_last (m : ℕ) (g : Fin (m + 1) → ℤ) :
    frameAct (rot (m + 1)) g (Fin.last m) = -g 0 := by
  dsimp [frameAct]
  have hs1 : (rot (m + 1)).symm (Fin.last m).succ = 0 := by
    apply Fin.ext
    change (stdCycle (m + 1) ⟨m + 1, by omega⟩).1 = 0
    rw [stdCycle_val]
    simp
  have hs0 : (rot (m + 1)).symm 0 = 1 := by
    apply Fin.ext
    change (stdCycle (m + 1) 0).1 = 1
    rw [stdCycle_val]
    simp
  have hg1 : extFrame g 1 = g 0 := extFrame_succ g 0
  erw [hs1, hs0]
  rw [extFrame_zero, hg1]
  omega

lemma frameComp_cyclic_zero (n m : ℕ) (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ)
    (j : Fin (n + m + 1)) :
    frameAct (rot (n + m + 1)) (frameComp f g 0) j =
      frameComp (frameAct (rot (m + 1)) g) (frameAct (rot (n + 1)) f)
        (Fin.last m) (j.cast (by omega)) := by
  dsimp [frameAct]
  change extFrame (frameComp f g 0) (stdCycle (n + m + 1) j.succ) -
      extFrame (frameComp f g 0) (stdCycle (n + m + 1) 0) = _
  have hstd0 : stdCycle (n + m + 1) 0 =
      spliceEquiv n m 0 (Sum.inr ⟨1, fin_one_ne_zero m⟩) := by
    apply Fin.ext
    rw [spliceEquiv_inr_val, stdCycle_val]
    simp
  rw [extFrame_frameComp, extFrame_frameComp, hstd0, (spliceEquiv n m 0).symm_apply_apply]
  dsimp
  have h0_val : extFrame g 1 = g 0 := extFrame_succ g 0
  rw [h0_val]
  by_cases hjm : j.1 < m
  · have hstdj : stdCycle (n + m + 1) j.succ =
        spliceEquiv n m 0 (Sum.inr ⟨⟨j.1 + 2, by omega⟩, by
          intro h; have := congrArg Fin.val h; simp at this⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inr_val, stdCycle_val]
      have hne : (j.succ).1 ≠ n + m + 1 := by simp; omega
      have hj_ne : j.1 ≠ n + m := by omega
      simp [hne, hj_ne]
    have hjR : (j.cast (by omega) : Fin (m + n + 1)).succ =
        spliceEquiv m n (Fin.last m) (Sum.inl ⟨⟨j.1 + 1, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val]
      simp [show j.1 + 1 ≤ m by omega]
    rw [hstdj]
    erw [(spliceEquiv n m 0).symm_apply_apply]
    dsimp
    rw [frameComp_inl m n _ _ (Fin.last m) _ ⟨j.1 + 1, by omega⟩ _ hjR]
    rw [show (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = (⟨j.1, by omega⟩ : Fin (m + 1)).succ from rfl,
      extFrame_succ]
    dsimp [frameAct]
    have hs1 : (rot (m + 1)).symm ⟨j.1 + 1, by omega⟩ = ⟨j.1 + 2, by omega⟩ := by
      apply Fin.ext
      change (stdCycle (m + 1) ⟨j.1 + 1, by omega⟩).1 = j.1 + 2
      rw [stdCycle_val]
      have hj_ne : j.1 ≠ m := by omega
      have hne : j.1 + 1 ≠ m + 1 := by omega
      simp [hne, hj_ne]
    have hs0 : (rot (m + 1)).symm 0 = 1 := by
      apply Fin.ext
      change (stdCycle (m + 1) 0).1 = 1
      rw [stdCycle_val]
      simp
    rw [hs1, hs0]
    have he1 : extFrame g ⟨j.1 + 2, by omega⟩ = g ⟨j.1 + 1, by omega⟩ := extFrame_succ g ⟨j.1 + 1, by omega⟩
    have he2 : extFrame g (1 : Fin (m + 2)) = g 0 := extFrame_succ g 0
    rw [he1, he2]
    have h_alg : ∀ x a b : ℤ, x + a - (x + b) = a - b := fun _ _ _ => by omega
    exact h_alg (f 0) _ (g 0)
  · by_cases hj_eq : j.1 = m
    · have hjR : (j.cast (by omega) : Fin (m + n + 1)).succ =
          spliceEquiv m n (Fin.last m) (Sum.inr ⟨1, fin_one_ne_zero n⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inr_val]
        simp [hj_eq]
      rw [frameComp_inr m n _ _ (Fin.last m) _ 1 (fin_one_ne_zero n) hjR]
      have hlast : frameAct (rot (m + 1)) g (Fin.last m) = -g 0 := frameAct_rot_last m g
      have hf1 : extFrame (frameAct (rot (n + 1)) f) 1 = extFrame f 2 - extFrame f 1 := by
        rw [extFrame_frameAct]
        have hs1 : (rot (n + 1)).symm 1 = 2 := by
          apply Fin.ext
          change (stdCycle (n + 1) 1).1 = (2 : Fin (n + 2)).1
          rw [stdCycle_val]
          by_cases hn : n = 0
          · subst hn; simp
          · simp [hn, Nat.mod_eq_of_lt (by omega : 2 < n + 2)]
        have hs0 : (rot (n + 1)).symm 0 = 1 := by
          apply Fin.ext
          change (stdCycle (n + 1) 0).1 = 1
          rw [stdCycle_val]
          simp
        rw [hs1, hs0]
      rw [hlast, hf1]
      have hf1' : extFrame f 1 = f 0 := extFrame_succ f 0
      by_cases hn : n = 0
      · subst hn
        have hstdj : stdCycle (0 + m + 1) j.succ = 0 := by
          apply Fin.ext
          rw [stdCycle_val]
          simp [hj_eq]
        rw [hstdj, spliceEquiv_symm_zero]
        dsimp
        rw [extFrame_zero, hf1']
        have h_alg : ∀ x a b : ℤ, x - (a + b) = -b + (x - a) := fun _ _ _ => by omega
        exact h_alg 0 (f 0) (g 0)
      · have hstdj : stdCycle (n + m + 1) j.succ =
            spliceEquiv n m 0 (Sum.inl ⟨⟨2, by omega⟩, by
              intro h; have hv := congrArg Fin.val h; simp at hv⟩) := by
          apply Fin.ext
          rw [spliceEquiv_inl_val, stdCycle_val]
          have hne : (j.succ).1 ≠ n + m + 1 := by simp; omega
          simp [hne, hj_eq]
          split_ifs <;> omega
        rw [hstdj]
        erw [(spliceEquiv n m 0).symm_apply_apply]
        dsimp
        have h2eq : (⟨2, by omega⟩ : Fin (n + 2)) = 2 := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 2 < n + 2)]
        rw [h2eq, hf1']
        have h_alg : ∀ x a b : ℤ, x - (a + b) = -b + (x - a) := fun _ _ _ => by omega
        exact h_alg _ (f 0) (g 0)
    · have hj_gt : m < j.1 := by omega
      have hjR : (j.cast (by omega) : Fin (m + n + 1)).succ =
          spliceEquiv m n (Fin.last m) (Sum.inr ⟨⟨j.1 + 1 - m, by omega⟩, by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inr_val]
        simp
        omega
      rw [frameComp_inr m n _ _ (Fin.last m) _ ⟨j.1 + 1 - m, by omega⟩ _ hjR]
      rw [frameAct_rot_last m g, extFrame_frameAct]
      have hs0 : (rot (n + 1)).symm 0 = 1 := by
        apply Fin.ext
        change (stdCycle (n + 1) 0).1 = 1
        rw [stdCycle_val]
        simp
      have hf1' : extFrame f 1 = f 0 := extFrame_succ f 0
      rw [hs0, hf1']
      by_cases hj_end : j.1 = n + m
      · have hstdj : stdCycle (n + m + 1) j.succ = 0 := by
          apply Fin.ext
          rw [stdCycle_val]
          simp [hj_end]
        have hs1 : (rot (n + 1)).symm ⟨j.1 + 1 - m, by omega⟩ = 0 := by
          apply Fin.ext
          change (stdCycle (n + 1) ⟨j.1 + 1 - m, by omega⟩).1 = 0
          rw [stdCycle_val]
          have heq : j.1 + 1 - m = n + 1 := by omega
          simp [heq]
        rw [hstdj]
        erw [spliceEquiv_symm_zero]
        dsimp
        rw [extFrame_zero, hs1, extFrame_zero]
        have h_alg : ∀ x a b : ℤ, x - (a + b) = -b + (x - a) := fun _ _ _ => by omega
        exact h_alg 0 (f 0) (g 0)
      · have hstdj : stdCycle (n + m + 1) j.succ =
            spliceEquiv n m 0 (Sum.inl ⟨⟨j.1 + 2 - m, by omega⟩, by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
          apply Fin.ext
          rw [spliceEquiv_inl_val, stdCycle_val]
          have hne : (j.succ).1 ≠ n + m + 1 := by simp; omega
          simp [hne]
          split_ifs <;> omega
        have hs1 : (rot (n + 1)).symm ⟨j.1 + 1 - m, by omega⟩ = ⟨j.1 + 2 - m, by omega⟩ := by
          apply Fin.ext
          change (stdCycle (n + 1) ⟨j.1 + 1 - m, by omega⟩).1 = j.1 + 2 - m
          rw [stdCycle_val]
          have hne : j.1 + 1 - m ≠ n + 1 := by omega
          simp [hne]
          omega
        rw [hstdj]
        erw [(spliceEquiv n m 0).symm_apply_apply]
        rw [hs1]
        dsimp
        have h_alg : ∀ x a b : ℤ, x - (a + b) = -b + (x - a) := fun _ _ _ => by omega
        exact h_alg _ (f 0) (g 0)

lemma frameComp_cyclic_succ (n m : ℕ) (f : Fin (n + 2) → ℤ) (g : Fin (m + 1) → ℤ)
    (j : Fin (n + 1)) (k : Fin ((n + 1) + m + 1)) :
    frameAct (rot ((n + 1) + m + 1)) (frameComp f g j.succ) k =
      frameComp (frameAct (rot (n + 2)) f) g j.castSucc k := by
  dsimp [frameAct]
  change extFrame (frameComp f g j.succ) (stdCycle ((n + 1) + m + 1) k.succ) -
      extFrame (frameComp f g j.succ) (stdCycle ((n + 1) + m + 1) 0) = _
  have hstd0 : stdCycle ((n + 1) + m + 1) 0 =
      spliceEquiv (n + 1) m j.succ (Sum.inl ⟨1, by
        intro h; have hv := congrArg Fin.val h; simp at hv⟩) := by
    apply Fin.ext
    rw [spliceEquiv_inl_val, stdCycle_val]
    simp
  rw [extFrame_frameComp, extFrame_frameComp, hstd0, (spliceEquiv (n + 1) m j.succ).symm_apply_apply]
  dsimp
  have hf1 : extFrame f 1 = f 0 := extFrame_succ f 0
  rw [hf1]
  have hs0_n : (rot (n + 2)).symm 0 = 1 := by
    apply Fin.ext
    change (stdCycle (n + 2) 0).1 = 1
    rw [stdCycle_val]
    simp
  have hj_lt := j.2
  by_cases hkj : k.1 < j.1
  · have hstdk : stdCycle ((n + 1) + m + 1) k.succ =
        spliceEquiv (n + 1) m j.succ (Sum.inl ⟨⟨k.1 + 2, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val, stdCycle_val]
      have hne : (k.succ).1 ≠ (n + 1) + m + 1 := by simp; omega
      simp [hne]
      split_ifs <;> omega
    let kR : Fin (n + 3) := ⟨k.1 + 1, by omega⟩
    have hkR : k.succ = spliceEquiv (n + 1) m j.castSucc (Sum.inl ⟨kR, by
        intro h; have hv := congrArg Fin.val h; dsimp [kR] at hv; simp at hv; omega⟩) := by
      apply Fin.ext
      rw [spliceEquiv_inl_val]
      simp [kR]
      omega
    rw [hstdk, (spliceEquiv (n + 1) m j.succ).symm_apply_apply]
    dsimp
    rw [frameComp_inl (n + 1) m _ g j.castSucc k kR _ hkR, extFrame_frameAct, hs0_n, hf1]
    have hsk : (rot (n + 2)).symm kR = ⟨k.1 + 2, by omega⟩ := by
      apply Fin.ext
      change (stdCycle (n + 2) kR).1 = k.1 + 2
      rw [stdCycle_val]
      have hk_ne : k.1 ≠ n + 1 := by omega
      have hne : kR.1 ≠ n + 2 := by dsimp [kR]; omega
      simp [hne, hk_ne, kR]
    rw [hsk]
  · by_cases hkmid : k.1 ≤ j.1 + m
    · have hstdk : stdCycle ((n + 1) + m + 1) k.succ =
          spliceEquiv (n + 1) m j.succ (Sum.inr ⟨⟨k.1 + 1 - j.1, by omega⟩, by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inr_val, stdCycle_val]
        have hne : (k.succ).1 ≠ (n + 1) + m + 1 := by simp; omega
        simp [hne]
        split_ifs <;> omega
      have hkR : k.succ = spliceEquiv (n + 1) m j.castSucc (Sum.inr ⟨⟨k.1 + 1 - j.1, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inr_val]
        simp
        omega
      rw [hstdk, (spliceEquiv (n + 1) m j.succ).symm_apply_apply]
      dsimp
      rw [frameComp_inr (n + 1) m _ g j.castSucc k ⟨k.1 + 1 - j.1, by omega⟩ _ hkR]
      dsimp [frameAct]
      have hsj : (rot (n + 2)).symm j.castSucc.succ = j.succ.succ := by
        apply Fin.ext
        change (stdCycle (n + 2) j.castSucc.succ).1 = j.succ.succ.1
        rw [stdCycle_val]
        have hj_ne : j.1 ≠ n + 1 := by omega
        have hne : (j.castSucc.succ).1 ≠ n + 2 := by simp; omega
        simp [hne, hj_ne]
      rw [hsj, hs0_n, extFrame_succ, hf1]
      have h_alg : ∀ (a b c : ℤ), a + b - c = a - c + b := fun _ _ _ => by omega
      exact h_alg _ _ _
    · have hkgt : j.1 + m < k.1 := by omega
      have hkR : k.succ = spliceEquiv (n + 1) m j.castSucc (Sum.inl ⟨⟨k.1 + 1 - m, by omega⟩, by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
        apply Fin.ext
        rw [spliceEquiv_inl_val]
        simp
        split_ifs <;> omega
      rw [frameComp_inl (n + 1) m _ g j.castSucc k ⟨k.1 + 1 - m, by omega⟩ _ hkR]
      rw [extFrame_frameAct, hs0_n, hf1]
      by_cases hkend : k.1 = (n + 1) + m
      · have hstdk : stdCycle ((n + 1) + m + 1) k.succ = 0 := by
          apply Fin.ext
          rw [stdCycle_val]
          simp [hkend]
        have hsk : (rot (n + 2)).symm ⟨k.1 + 1 - m, by omega⟩ = 0 := by
          apply Fin.ext
          change (stdCycle (n + 2) ⟨k.1 + 1 - m, by omega⟩).1 = 0
          rw [stdCycle_val]
          have heq : k.1 + 1 - m = n + 2 := by omega
          simp [heq]
        rw [hstdk, spliceEquiv_symm_zero]
        dsimp
        rw [extFrame_zero, hsk, extFrame_zero]
      · have hstdk : stdCycle ((n + 1) + m + 1) k.succ =
            spliceEquiv (n + 1) m j.succ (Sum.inl ⟨⟨k.1 + 2 - m, by omega⟩, by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega⟩) := by
          apply Fin.ext
          rw [spliceEquiv_inl_val, stdCycle_val]
          have hne : (k.succ).1 ≠ (n + 1) + m + 1 := by simp; omega
          simp [hne]
          split_ifs <;> omega
        have hsk : (rot (n + 2)).symm ⟨k.1 + 1 - m, by omega⟩ = ⟨k.1 + 2 - m, by omega⟩ := by
          apply Fin.ext
          change (stdCycle (n + 2) ⟨k.1 + 1 - m, by omega⟩).1 = k.1 + 2 - m
          rw [stdCycle_val]
          have hne : k.1 + 1 - m ≠ n + 2 := by omega
          simp [hne]
          omega
        rw [hstdk, (spliceEquiv (n + 1) m j.succ).symm_apply_apply, hsk]

end OMA.P_mo_314423

theorem OMA.solution : type_of% @OMA.S_mo_314423.main := by
  refine ⟨fun n => ⟨OMA.P_mo_314423.permToCycle_isFullCycle,
      OMA.P_mo_314423.permToCycle_injective,
      OMA.P_mo_314423.permToCycle_surjective,
      OMA.P_mo_314423.conjAct_extendPerm_permToCycle⟩,
    OMA.P_mo_314423.conjAct_isFullCycle,
    OMA.P_mo_314423.rot_pow_n_plus_one,
    OMA.P_mo_314423.cycleComp_isFullCycle,
    OMA.P_mo_314423.cycleComp_right_unit,
    OMA.P_mo_314423.cycleComp_left_unit,
    OMA.P_mo_314423.cycleComp_cyclic_zero,
    OMA.P_mo_314423.cycleComp_cyclic_succ,
    OMA.P_mo_314423.frameAct_one_and_mul,
    OMA.P_mo_314423.frameAct_extendPerm,
    OMA.P_mo_314423.frameComp_right_unit,
    OMA.P_mo_314423.frameComp_left_unit,
    OMA.P_mo_314423.frameComp_cyclic_zero,
    OMA.P_mo_314423.frameComp_cyclic_succ⟩
