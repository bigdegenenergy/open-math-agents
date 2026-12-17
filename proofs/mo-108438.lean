import OMAStatements.S_mo_108438
import Mathlib

open OMA.S_mo_108438

namespace OMA.P_mo_108438

theorem cons_mul {G : Type} [Group G] {k : ℕ} (x h : G) (σ : Fin (k + 1) → G) :
    (fun i => x * (Fin.cons h σ : Fin (k + 2) → G) i) =
      (Fin.cons (x * h) (fun i => x * σ i) : Fin (k + 2) → G) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem cons_succAbove {G : Type} {k : ℕ} (h : G) (σ : Fin (k + 2) → G) (i : Fin (k + 2)) :
    (Fin.cons h σ : Fin (k + 3) → G) ∘ (i.succ).succAbove =
      (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Fin.succ_succAbove_zero]
  · intro j
    simp [Fin.succ_succAbove_succ]

theorem cons_zero_succAbove {G : Type} {k : ℕ} (h : G) (σ : Fin (k + 2) → G) :
    (Fin.cons h σ : Fin (k + 3) → G) ∘ (0 : Fin (k + 3)).succAbove = σ := by
  funext j
  simp [Fin.succAbove_zero]

theorem exact_pos (G : Type) [Group G] [Fintype G] (K : Type) [CommRing K]
    (hu : IsUnit (Fintype.card G : K)) (k : ℕ) (f : BarCocycle G K (k + 1)) :
    ∃ g : BarCochain G K k, barCoboundary g = f.1 := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨⟨fun σ => (↑u⁻¹ : K) * ∑ h : G, f.1.1 (Fin.cons h σ : Fin (k + 2) → G), ?_⟩, ?_⟩
  · intro x σ
    simp only
    congr 1
    calc ∑ h : G, f.1.1 (Fin.cons h (fun i => x * σ i) : Fin (k + 2) → G)
        = ∑ h : G, f.1.1 (Fin.cons (x * h) (fun i => x * σ i) : Fin (k + 2) → G) :=
          (Equiv.sum_comp (Equiv.mulLeft x)
            (fun h => f.1.1 (Fin.cons h (fun i => x * σ i) : Fin (k + 2) → G))).symm
      _ = ∑ h : G, f.1.1 (Fin.cons h σ : Fin (k + 2) → G) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← cons_mul]
          exact f.1.2 x _
  · apply Subtype.ext
    funext σ
    have hc : ∀ h : G, f.1.1 σ = ∑ i : Fin (k + 2),
        (-1 : K) ^ (i : ℕ) * f.1.1 (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G) := by
      intro h
      have := congrFun f.2 (Fin.cons h σ : Fin (k + 3) → G)
      change ∑ j : Fin (k + 3), (-1 : K) ^ (j : ℕ) *
        f.1.1 ((Fin.cons h σ : Fin (k + 3) → G) ∘ j.succAbove) = 0 at this
      rw [Fin.sum_univ_succ] at this
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, cons_succAbove,
        cons_zero_succAbove] at this
      have hneg : ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) * -1 *
          f.1.1 (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G) =
          -∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) *
          f.1.1 (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hneg] at this
      linear_combination this
    change ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) *
      ((↑u⁻¹ : K) * ∑ h : G, f.1.1 (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G)) = f.1.1 σ
    have hswap : ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) *
        ((↑u⁻¹ : K) * ∑ h : G, f.1.1 (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G)) =
        (↑u⁻¹ : K) * ∑ h : G, ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) *
          f.1.1 (Fin.cons h (σ ∘ i.succAbove) : Fin (k + 2) → G) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [hswap, Finset.sum_congr rfl fun h _ => (hc h).symm, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]

def constCoc (G : Type) [Group G] (K : Type) [CommRing K] (c : K) : BarCocycle G K 0 :=
  ⟨⟨fun _ => c, fun _ _ => rfl⟩, by
    funext σ
    show ∑ i : Fin 2, (-1 : K) ^ (i : ℕ) * c = 0
    simp [Fin.sum_univ_two]⟩

theorem coc0_eq {G : Type} [Group G] {K : Type} [CommRing K] (f : BarCocycle G K 0)
    (σ : Fin 1 → G) : f.1.1 σ = f.1.1 (fun _ => 1) := by
  have := f.1.2 (σ 0) (fun _ => 1)
  have hσ : σ = fun _ => σ 0 * 1 := by
    funext i
    rw [Subsingleton.elim i 0, mul_one]
  exact (congrArg f.1.1 hσ).trans this

def e0 (G : Type) [Group G] (K : Type) [CommRing K] : BarCocycle G K 0 ≃+ K where
  toFun f := f.1.1 (fun _ => 1)
  invFun := constCoc G K
  left_inv f := Subtype.ext (Subtype.ext (funext fun σ => (coc0_eq f σ).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem part1b (n : ℕ) [NeZero n] (K : Type) [CommRing K] [Nontrivial K] (hn : 2 ≤ n) :
    ¬ ∃ (φ : BarCocycle (Multiplicative (ZMod n)) K 0 → (ZMod n → K)),
        Function.Bijective φ ∧
        (∀ (c : K) (x : BarCocycle (Multiplicative (ZMod n)) K 0)
           (cx : BarCocycle (Multiplicative (ZMod n)) K 0),
          (∀ σ, cx.1.1 σ = c * x.1.1 σ) → ∀ j, φ cx j = c * φ x j) := by
  rintro ⟨φ, hbij, hlin⟩
  haveI : Fact (1 < n) := ⟨hn⟩
  let x0 := constCoc (Multiplicative (ZMod n)) K 1
  have key : ∀ y, ∀ j, φ y j = y.1.1 (fun _ => 1) * φ x0 j := by
    intro y j
    refine hlin _ x0 y (fun σ => ?_) j
    rw [coc0_eq y σ]
    exact (mul_one _).symm
  obtain ⟨y0, hy0⟩ := hbij.2 (fun j => if j = 0 then 1 else 0)
  obtain ⟨y1, hy1⟩ := hbij.2 (fun j => if j = 1 then 1 else 0)
  have h01 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have h1 : (1 : K) = y0.1.1 (fun _ => 1) * φ x0 0 := by
    rw [← key y0 0, hy0]; simp
  have h2 : (0 : K) = y0.1.1 (fun _ => 1) * φ x0 1 := by
    rw [← key y0 1, hy0]; simp [h01]
  have h4 : (1 : K) = y1.1.1 (fun _ => 1) * φ x0 1 := by
    rw [← key y1 1, hy1]; simp
  apply one_ne_zero (α := K)
  linear_combination (-(y1.1.1 (fun _ => 1) * φ x0 1)) * h1.symm - h4.symm +
    (y1.1.1 (fun _ => 1) * φ x0 0) * h2.symm

def Sm (k : ℕ) : RepRingZ2Mod k → ℤ := Quot.lift (fun x => x.a + x.b) (fun _ _ h => h.1)

def Bz (k : ℕ) : RepRingZ2Mod k → ZMod (2 ^ k) :=
  Quot.lift (fun x => ((x.b : ℤ) : ZMod (2 ^ k))) (fun x y h => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact dvd_sub_comm.mp h.2)

theorem Bz_dvd {k : ℕ} {x y : RepRingZ2} (h : Bz k (Quot.mk _ x) = Bz k (Quot.mk _ y)) :
    (2 : ℤ) ^ k ∣ y.b - x.b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  push_cast at this
  exact this

theorem Bz_proj (k : ℕ) (q : RepRingZ2Mod (k + 1)) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (Bz (k + 1) q) =
      Bz k (repModProj k q) := by
  induction q using Quot.ind with
  | mk x => exact map_intCast _ _

theorem Sm_proj (k : ℕ) (q : RepRingZ2Mod (k + 1)) : Sm k (repModProj k q) = Sm (k + 1) q := by
  induction q using Quot.ind with
  | mk x => rfl

def toPad (f : RepRingZ2Hat) : Padic2Int :=
  ⟨fun k => Bz k (f.1 k), fun k => by rw [Bz_proj, f.2 k]⟩

theorem Sm_const (f : RepRingZ2Hat) (k : ℕ) : Sm k (f.1 k) = Sm 0 (f.1 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Sm_proj, f.2 k, ih]

def ofPair (p : ℤ × Padic2Int) : RepRingZ2Hat :=
  ⟨fun k => Quot.mk _ ⟨p.1 - ((p.2.1 k).val : ℤ), ((p.2.1 k).val : ℤ)⟩, fun k => by
    apply Quot.sound
    refine ⟨by ring, ?_⟩
    have h1 : ((((p.2.1 (k + 1)).val : ℤ)) : ZMod (2 ^ k)) =
        ((((p.2.1 k).val : ℤ)) : ZMod (2 ^ k)) := by
      rw [← p.2.2 k]
      simp [ZMod.castHom_apply, ZMod.natCast_val]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    push_cast at this
    exact dvd_sub_comm.mp this⟩

def isoHat : RepRingZ2Hat ≃+ (ℤ × Padic2Int) where
  toFun f := (Sm 0 (f.1 0), toPad f)
  invFun := ofPair
  left_inv f := by
    apply Subtype.ext
    funext k
    show Quot.mk _ ⟨Sm 0 (f.1 0) - ((Bz k (f.1 k)).val : ℤ), ((Bz k (f.1 k)).val : ℤ)⟩ = f.1 k
    rw [← Sm_const f k]
    generalize f.1 k = q
    induction q using Quot.ind with
    | mk x =>
      apply Quot.sound
      refine ⟨by show x.a + x.b - _ + _ = x.a + x.b; ring, ?_⟩
      have h : (((((x.b : ZMod (2 ^ k))).val : ℤ)) : ZMod (2 ^ k)) = (x.b : ZMod (2 ^ k)) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
      push_cast at this
      exact dvd_sub_comm.mp this
  right_inv p := by
    refine Prod.ext ?_ ?_
    · show p.1 - _ + _ = p.1
      ring
    · apply Subtype.ext
      funext k
      show ((((p.2.1 k).val : ℤ)) : ZMod (2 ^ k)) = p.2.1 k
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  map_add' f g := by
    refine Prod.ext ?_ ?_
    · show Sm 0 (f.1 0 + g.1 0) = Sm 0 (f.1 0) + Sm 0 (g.1 0)
      generalize f.1 0 = q1
      generalize g.1 0 = q2
      induction q1 using Quot.ind with
      | mk x =>
        induction q2 using Quot.ind with
        | mk y =>
          show (x.a + y.a) + (x.b + y.b) = (x.a + x.b) + (y.a + y.b)
          ring
    · apply Subtype.ext
      funext k
      show Bz k (f.1 k + g.1 k) = Bz k (f.1 k) + Bz k (g.1 k)
      generalize f.1 k = q1
      generalize g.1 k = q2
      induction q1 using Quot.ind with
      | mk x =>
        induction q2 using Quot.ind with
        | mk y =>
          show (((x.b + y.b : ℤ)) : ZMod (2 ^ k)) = (x.b : ZMod (2 ^ k)) + (y.b : ZMod (2 ^ k))
          push_cast
          rfl

theorem iota_inj : Function.Injective repCompletionMap := by
  intro x y h
  have hs : Sm 0 ((repCompletionMap x).1 0) = Sm 0 ((repCompletionMap y).1 0) := by rw [h]
  change x.a + x.b = y.a + y.b at hs
  have hb : ∀ k, (2 : ℤ) ^ k ∣ y.b - x.b := fun k => by
    have : Bz k ((repCompletionMap x).1 k) = Bz k ((repCompletionMap y).1 k) := by rw [h]
    exact Bz_dvd this
  have hk := hb (y.b - x.b).natAbs
  have h0 : y.b - x.b = 0 := by
    by_contra hne
    apply hne
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hk
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self
  obtain ⟨xa, xb⟩ := x
  obtain ⟨ya, yb⟩ := y
  simp only at hs h0
  have : xb = yb := by omega
  have : xa = ya := by omega
  subst_vars
  rfl

noncomputable def bitZ (s : Set ℕ) (i : ℕ) : ℤ := by
  classical exact if i ∈ s then 1 else 0

theorem bitZ_cases (s : Set ℕ) (i : ℕ) : bitZ s i = 0 ∨ bitZ s i = 1 := by
  unfold bitZ
  split_ifs <;> simp

theorem bitZ_one (s : Set ℕ) (i : ℕ) : bitZ s i = 1 ↔ i ∈ s := by
  unfold bitZ
  split_ifs with h <;> simp [h]

noncomputable def bs (s : Set ℕ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, bitZ s i * 2 ^ i

noncomputable def psi (s : Set ℕ) : RepRingZ2Hat :=
  ⟨fun k => Quot.mk _ ⟨-bs s k, bs s k⟩, fun k => by
    apply Quot.sound
    refine ⟨by ring, ?_⟩
    show (2 : ℤ) ^ k ∣ bs s (k + 1) - bs s k
    unfold bs
    rw [Finset.sum_range_succ]
    exact Dvd.intro_left (bitZ s k) (by ring)⟩

theorem psi_inj : Function.Injective psi := by
  intro s t h
  have hd : ∀ k, (2 : ℤ) ^ k ∣ bs t k - bs s k := fun k => by
    have : Bz k ((psi s).1 k) = Bz k ((psi t).1 k) := by rw [h]
    exact Bz_dvd this
  have hall : ∀ k, bs s k = bs t k ∧ bitZ s k = bitZ t k := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [bs], ?_⟩
      have h1 := hd 1
      simp [bs] at h1
      rcases bitZ_cases s 0 with h' | h' <;> rcases bitZ_cases t 0 with h'' | h'' <;>
        rw [h', h''] at h1 ⊢ <;> omega
    | succ k ih =>
      have hk : bs s (k + 1) = bs t (k + 1) := by
        unfold bs
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := ih.1
        unfold bs at this
        rw [this, ih.2]
      refine ⟨hk, ?_⟩
      have h2 := hd (k + 2)
      have e : bs t (k + 2) - bs s (k + 2) = (bitZ t (k + 1) - bitZ s (k + 1)) * 2 ^ (k + 1) := by
        have hk' := hk
        unfold bs at hk' ⊢
        rw [Finset.sum_range_succ (fun i => bitZ t i * 2 ^ i) (k + 1),
          Finset.sum_range_succ (fun i => bitZ s i * 2 ^ i) (k + 1), hk']
        ring
      have h3 : (2 : ℤ) ∣ bitZ t (k + 1) - bitZ s (k + 1) := by
        have h2' : (2 : ℤ) * 2 ^ (k + 1) ∣ (bitZ t (k + 1) - bitZ s (k + 1)) * 2 ^ (k + 1) := by
          rw [← e, ← pow_succ']
          exact h2
        exact (mul_dvd_mul_iff_right (pow_ne_zero (k + 1) (two_ne_zero : (2 : ℤ) ≠ 0))).mp h2'
      rcases bitZ_cases s (k + 1) with h' | h' <;> rcases bitZ_cases t (k + 1) with h'' | h'' <;>
        rw [h', h''] at h3 ⊢ <;> omega
  ext i
  rw [← bitZ_one, ← bitZ_one, (hall i).2]

theorem nobij : ¬ ∃ f : RepRingZ2 → RepRingZ2Hat, Function.Bijective f := by
  rintro ⟨f, hf⟩
  haveI : Countable RepRingZ2 := by
    refine Function.Injective.countable (f := fun x : RepRingZ2 => (x.a, x.b)) ?_
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  haveI : Countable RepRingZ2Hat := hf.2.countable
  haveI : Countable (Set ℕ) := psi_inj.countable
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective g hg

end OMA.P_mo_108438

open OMA.P_mo_108438

theorem OMA.solution : type_of% @OMA.S_mo_108438.main := by
  refine ⟨?_, ?_, ⟨isoHat⟩, iota_inj, ?_, nobij⟩
  · intro G _ _ K _ hu
    exact ⟨fun k f => exact_pos G K hu k f, ⟨e0 G K, fun _ => rfl⟩⟩
  · intro n _ K _ _ hn
    exact part1b n K hn
  · intro hs
    exact nobij ⟨_, ⟨iota_inj, hs⟩⟩
