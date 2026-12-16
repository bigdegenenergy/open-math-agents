import OMAStatements.S_mo_154556
import Mathlib

open OMA.S_mo_154556

namespace OMA.P_mo_154556

open Finset

theorem listProd_eq (l : List ℕ) : listProd l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listProd, ih]

theorem finSumNat_eq : ∀ {n : ℕ} (f : Fin n → ℕ), finSumNat f = ∑ k, f k
  | 0, _ => by simp [finSumNat]
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← finSumNat_eq (fun i : Fin n => f i.succ)]
    rfl

theorem ce_eq {n : ℕ} (c m : Fin n → ℕ) : corootEval c m = ∑ k, c k * m k := by
  unfold corootEval; rw [finSumNat_eq]

theorem ws_eq {n : ℕ} (m : Fin n → ℕ) : weightSum m = ∑ k, m k := by
  unfold weightSum; rw [finSumNat_eq]

theorem ce_mono {n : ℕ} (c : Fin n → ℕ) {m₁ m₂ : Fin n → ℕ} (h : ∀ i, m₁ i ≤ m₂ i) :
    corootEval c m₁ ≤ corootEval c m₂ := by
  rw [ce_eq, ce_eq]; exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (h k)

theorem ce_strict {n : ℕ} (c : Fin n → ℕ) {m₁ m₂ : Fin n → ℕ} (h : ∀ i, m₁ i ≤ m₂ i) (i : Fin n)
    (hi : m₁ i < m₂ i) (hc : 0 < c i) : corootEval c m₁ < corootEval c m₂ := by
  rw [ce_eq, ce_eq]
  exact Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_left _ (h k))
    ⟨i, Finset.mem_univ _, (Nat.mul_lt_mul_left hc).2 hi⟩

theorem ce_ge {n : ℕ} (c m : Fin n → ℕ) (i : Fin n) :
    corootEval c (fun _ => 1) + c i * m i ≤ corootEval c (fun k => m k + 1) := by
  rw [ce_eq, ce_eq]
  have h1 : ∑ k, c k * (m k + 1) = ∑ k, c k * 1 + ∑ k, c k * m k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have h2 : c i * m i ≤ ∑ k, c k * m k :=
    Finset.single_le_sum (f := fun k => c k * m k) (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem A_ge {n : ℕ} (c m : Fin n → ℕ) (i : Fin n) (w : ℕ) (hc : w ≤ c i) (hm : 1 ≤ m i) :
    corootEval c (fun _ => 1) + w ≤ corootEval c (fun k => m k + 1) := by
  have h1 := ce_ge c m i
  have h2 : w ≤ c i * m i := by nlinarith
  omega

theorem ce_single {n : ℕ} (c : Fin n → ℕ) (i : Fin n) :
    corootEval c (fun k => (if k = i then 1 else 0) + 1) = corootEval c (fun _ => 1) + c i := by
  rw [ce_eq, ce_eq]
  have h1 : ∑ k, c k * ((if k = i then 1 else 0) + 1) =
      ∑ k, c k * 1 + ∑ k, (if k = i then c k else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [h1, Finset.sum_ite_eq']; simp

theorem le_ce_one {n : ℕ} (c : Fin n → ℕ) (k : Fin n) : c k ≤ corootEval c (fun _ => 1) := by
  rw [ce_eq]
  have := Finset.single_le_sum (f := fun k => c k * 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  simpa using this

theorem lprod_mono {α : Type} (L : List α) (f g : α → ℕ) (h : ∀ c ∈ L, f c ≤ g c) :
    listProd (L.map f) ≤ listProd (L.map g) := by
  induction L with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun c hc => h c (by simp [hc]))

theorem lprod_pos {α : Type} (L : List α) (f : α → ℕ) (h : ∀ c ∈ L, 0 < f c) :
    0 < listProd (L.map f) := by
  induction L with
  | nil => exact Nat.one_pos
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    exact Nat.mul_pos (h a (by simp)) (ih fun c hc => h c (by simp [hc]))

theorem lprod_strict {α : Type} (L : List α) (f g : α → ℕ) (h : ∀ c ∈ L, f c ≤ g c)
    (hp : ∀ c ∈ L, 0 < f c) (c₀ : α) (hc₀ : c₀ ∈ L) (hlt : f c₀ < g c₀) :
    listProd (L.map f) < listProd (L.map g) := by
  induction L with
  | nil => simp at hc₀
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    have h1 := lprod_mono l f g (fun c hc => h c (by simp [hc]))
    have h2 := lprod_pos l f (fun c hc => hp c (by simp [hc]))
    have ha := h a (by simp)
    have hfa := hp a (by simp)
    rcases List.mem_cons.1 hc₀ with rfl | hc
    · nlinarith
    · have := ih (fun c hc => h c (by simp [hc])) (fun c hc => hp c (by simp [hc])) hc
      nlinarith

theorem lprod_incr {α : Type} (L : List α) (f g b : α → ℕ) (hfg : ∀ c ∈ L, f c ≤ g c)
    (hbf : ∀ c ∈ L, b c ≤ f c) (c₀ : α) (hc₀ : c₀ ∈ L) (hinc : f c₀ + 1 ≤ g c₀)
    (hb : b c₀ = 1) : listProd (L.map f) + listProd (L.map b) ≤ listProd (L.map g) := by
  induction L with
  | nil => simp at hc₀
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    have h1 := lprod_mono l f g (fun c hc => hfg c (by simp [hc]))
    have h2 := lprod_mono l b f (fun c hc => hbf c (by simp [hc]))
    have ha := hfg a (by simp)
    have hba := hbf a (by simp)
    rcases List.mem_cons.1 hc₀ with rfl | hc
    · rw [hb]; nlinarith
    · have := ih (fun c hc => hfg c (by simp [hc])) (fun c hc => hbf c (by simp [hc])) hc
      nlinarith

theorem lrange_prod (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem block_prod {α : Type} (n : ℕ) (r : ℕ → ℕ) (g : ℕ → ℕ → α) (F : α → ℕ) :
    (((List.range n).flatMap fun a => (List.range (r a)).map (g a)).map F).prod =
      ∏ a ∈ range n, ∏ d ∈ range (r a), F (g a d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]
    simp [List.map_map, lrange_prod]

def TT (N M : ℕ) (r : ℕ → ℕ) : Finset (ℕ × ℕ) := (range N ×ˢ range M).filter (fun p => p.2 < r p.1)

theorem mem_TT {N M : ℕ} {r : ℕ → ℕ} {a d : ℕ} : (a, d) ∈ TT N M r ↔ a < N ∧ d < M ∧ d < r a := by
  simp [TT, and_assoc]

theorem dprod_filter (n M : ℕ) (r : ℕ → ℕ) (hr : ∀ a < n, r a ≤ M) (G : ℕ → ℕ → ℕ) :
    ∏ a ∈ range n, ∏ d ∈ range (r a), G a d = ∏ p ∈ TT n M r, G p.1 p.2 := by
  unfold TT
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext d; simp only [Finset.mem_filter, Finset.mem_range]
  have := hr a (Finset.mem_range.1 ha); omega

theorem rep_block {α : Type} (N M : ℕ) (r : ℕ → ℕ) (hr : ∀ a < N, r a ≤ M) (g : ℕ → ℕ → α)
    (F : α → ℕ) :
    (((List.range N).flatMap fun a => (List.range (r a)).map (g a)).map F).prod =
      ∏ p ∈ TT N M r, F (g p.1 p.2) := by
  rw [block_prod, dprod_filter N M r hr (fun a d => F (g a d))]

theorem subratio {ι : Type} [DecidableEq ι] {T U : Finset ι} (hU : U ⊆ T) {A B : ι → ℕ}
    (hBA : ∀ x ∈ T, B x ≤ A x) {p q : ℕ}
    (h : p * ∏ x ∈ U, B x ≤ q * ∏ x ∈ U, A x) : p * ∏ x ∈ T, B x ≤ q * ∏ x ∈ T, A x := by
  rw [← Finset.prod_sdiff hU (f := B), ← Finset.prod_sdiff hU (f := A)]
  have h1 : ∏ x ∈ T \ U, B x ≤ ∏ x ∈ T \ U, A x :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun x hx => hBA x (Finset.mem_sdiff.1 hx).1
  calc p * ((∏ x ∈ T \ U, B x) * ∏ x ∈ U, B x)
        = (∏ x ∈ T \ U, B x) * (p * ∏ x ∈ U, B x) := by ring
    _ ≤ (∏ x ∈ T \ U, A x) * (q * ∏ x ∈ U, A x) := Nat.mul_le_mul h1 h
    _ = q * ((∏ x ∈ T \ U, A x) * ∏ x ∈ U, A x) := by ring

theorem subratio_eq {ι : Type} [DecidableEq ι] {T U : Finset ι} (hU : U ⊆ T) {A B : ι → ℕ}
    (hAB : ∀ x ∈ T, x ∉ U → A x = B x) {p q : ℕ}
    (h : q * ∏ x ∈ U, A x = p * ∏ x ∈ U, B x) : q * ∏ x ∈ T, A x = p * ∏ x ∈ T, B x := by
  rw [← Finset.prod_sdiff hU (f := A), ← Finset.prod_sdiff hU (f := B)]
  have h1 : ∏ x ∈ T \ U, A x = ∏ x ∈ T \ U, B x :=
    Finset.prod_congr rfl fun x hx => hAB x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
  calc q * ((∏ x ∈ T \ U, A x) * ∏ x ∈ U, A x)
        = (∏ x ∈ T \ U, A x) * (q * ∏ x ∈ U, A x) := by ring
    _ = (∏ x ∈ T \ U, B x) * (p * ∏ x ∈ U, B x) := by rw [h1, h]
    _ = p * ((∏ x ∈ T \ U, B x) * ∏ x ∈ U, B x) := by ring

theorem union_ratio {ι : Type} [DecidableEq ι] {U V : Finset ι} (hd : Disjoint U V)
    {A B : ι → ℕ} {p q p' q' : ℕ} (h1 : p * ∏ x ∈ U, B x ≤ q * ∏ x ∈ U, A x)
    (h2 : p' * ∏ x ∈ V, B x ≤ q' * ∏ x ∈ V, A x) :
    (p * p') * ∏ x ∈ U ∪ V, B x ≤ (q * q') * ∏ x ∈ U ∪ V, A x := by
  rw [Finset.prod_union hd, Finset.prod_union hd]
  calc p * p' * ((∏ x ∈ U, B x) * ∏ x ∈ V, B x)
        = (p * ∏ x ∈ U, B x) * (p' * ∏ x ∈ V, B x) := by ring
    _ ≤ (q * ∏ x ∈ U, A x) * (q' * ∏ x ∈ V, A x) := Nat.mul_le_mul h1 h2
    _ = q * q' * ((∏ x ∈ U, A x) * ∏ x ∈ V, A x) := by ring

theorem triv_ratio {ι : Type} (T : Finset ι) {A B : ι → ℕ} (hBA : ∀ x ∈ T, B x ≤ A x) :
    1 * ∏ x ∈ T, B x ≤ 1 * ∏ x ∈ T, A x := by
  simpa using Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hBA

theorem single_ratio {ι : Type} [DecidableEq ι] {T : Finset ι} {x : ι} (hx : x ∈ T) {A B : ι → ℕ}
    (hBA : ∀ y ∈ T, B y ≤ A y) {p q : ℕ} (h : p * B x ≤ q * A x) :
    p * ∏ y ∈ T, B y ≤ q * ∏ y ∈ T, A y :=
  subratio (U := {x}) (Finset.singleton_subset_iff.2 hx) hBA (by simpa using h)

theorem single_eq {ι : Type} [DecidableEq ι] {T : Finset ι} {x : ι} (hx : x ∈ T) {A B : ι → ℕ}
    (hAB : ∀ y ∈ T, y ≠ x → A y = B y) {p q : ℕ} (h : q * A x = p * B x) :
    q * ∏ y ∈ T, A y = p * ∏ y ∈ T, B y :=
  subratio_eq (U := {x}) (Finset.singleton_subset_iff.2 hx)
    (fun y hy hyx => hAB y hy (by simpa using hyx)) (by simpa using h)

theorem tele (s H : ℕ) :
    (s + 1 + H) * ∏ j ∈ range H, (s + 1 + j) = (s + 1) * ∏ j ∈ range H, (s + 2 + j) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (s + 1 + (H + 1)) * ((∏ j ∈ range H, (s + 1 + j)) * (s + 1 + H))
        = ((s + 1 + H) * ∏ j ∈ range H, (s + 1 + j)) * (s + 2 + H) := by ring
      _ = ((s + 1) * ∏ j ∈ range H, (s + 2 + j)) * (s + 2 + H) := by rw [ih]
      _ = (s + 1) * ((∏ j ∈ range H, (s + 2 + j)) * (s + 2 + H)) := by ring

theorem chain_inj {ι : Type} (B : ι → ℕ) (φ : ℕ → ι) (s H : ℕ)
    (hB : ∀ j < H, B (φ j) = s + 1 + j) : Set.InjOn φ ((range H : Finset ℕ) : Set ℕ) := by
  intro x hx y hy hxy
  have h1 := hB x (by simpa using hx)
  have h2 := hB y (by simpa using hy)
  rw [hxy] at h1; omega

theorem chain_lb {ι : Type} [DecidableEq ι] (A B : ι → ℕ) (φ : ℕ → ι) (s H p q : ℕ)
    (hp : p = s + 1 + H) (hq : q = s + 1)
    (hB : ∀ j < H, B (φ j) = s + 1 + j) (hA : ∀ j < H, s + 2 + j ≤ A (φ j)) :
    p * ∏ x ∈ (range H).image φ, B x ≤ q * ∏ x ∈ (range H).image φ, A x := by
  have inj := chain_inj B φ s H hB
  rw [Finset.prod_image inj, Finset.prod_image inj,
    Finset.prod_congr rfl (fun j hj => hB j (Finset.mem_range.1 hj)), hp, hq, tele]
  exact Nat.mul_le_mul_left _
    (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => hA j (Finset.mem_range.1 hj))

theorem chain_eq {ι : Type} [DecidableEq ι] (A B : ι → ℕ) (φ : ℕ → ι) (s H p q : ℕ)
    (hp : p = s + 1 + H) (hq : q = s + 1)
    (hB : ∀ j < H, B (φ j) = s + 1 + j) (hA : ∀ j < H, A (φ j) = s + 2 + j) :
    q * ∏ x ∈ (range H).image φ, A x = p * ∏ x ∈ (range H).image φ, B x := by
  have inj := chain_inj B φ s H hB
  rw [Finset.prod_image inj, Finset.prod_image inj,
    Finset.prod_congr rfl (fun j hj => hB j (Finset.mem_range.1 hj)),
    Finset.prod_congr rfl (fun j hj => hA j (Finset.mem_range.1 hj)), hp, hq, tele]

theorem combine3 {D1 D2 D3 N1 N2 N3 p1 p2 p3 q1 q2 q3 K : ℕ}
    (h1 : p1 * D1 ≤ q1 * N1) (h2 : p2 * D2 ≤ q2 * N2) (h3 : p3 * D3 ≤ q3 * N3)
    (hK : K * (q1 * q2 * q3) ≤ p1 * p2 * p3) (hq : 0 < q1 * q2 * q3) :
    K * (D1 * D2 * D3) ≤ N1 * N2 * N3 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have h' := Nat.mul_le_mul_right (D1 * D2 * D3) hK
  refine Nat.le_of_mul_le_mul_left ?_ hq
  calc q1 * q2 * q3 * (K * (D1 * D2 * D3)) = K * (q1 * q2 * q3) * (D1 * D2 * D3) := by ring
    _ ≤ p1 * p2 * p3 * (D1 * D2 * D3) := h'
    _ = p1 * D1 * (p2 * D2) * (p3 * D3) := by ring
    _ ≤ q1 * N1 * (q2 * N2) * (q3 * N3) := h
    _ = q1 * q2 * q3 * (N1 * N2 * N3) := by ring

theorem combine3_eq {D1 D2 D3 N1 N2 N3 p1 p2 p3 q1 q2 q3 K : ℕ}
    (h1 : q1 * N1 = p1 * D1) (h2 : q2 * N2 = p2 * D2) (h3 : q3 * N3 = p3 * D3)
    (hK : K * (q1 * q2 * q3) = p1 * p2 * p3) (hq : 0 < q1 * q2 * q3) :
    N1 * N2 * N3 = K * (D1 * D2 * D3) := by
  refine Nat.eq_of_mul_eq_mul_left hq ?_
  calc q1 * q2 * q3 * (N1 * N2 * N3) = (q1 * N1) * (q2 * N2) * (q3 * N3) := by ring
    _ = (p1 * D1) * (p2 * D2) * (p3 * D3) := by rw [h1, h2, h3]
    _ = (p1 * p2 * p3) * (D1 * D2 * D3) := by ring
    _ = (K * (q1 * q2 * q3)) * (D1 * D2 * D3) := by rw [hK]
    _ = q1 * q2 * q3 * (K * (D1 * D2 * D3)) := by ring

def ind (a b x : ℕ) : ℕ := if a ≤ x ∧ x < b then 1 else 0

theorem sum_ind (M a b : ℕ) : ∑ x ∈ range M, ind a b x = min M b - min M a := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ind
    split_ifs <;> omega

theorem ce_one_eq {n : ℕ} (c : Fin n → ℕ) (f : ℕ → ℕ) (hf : ∀ k : Fin n, c k = f k.1) :
    corootEval c (fun _ => 1) = ∑ x ∈ range n, f x := by
  rw [ce_eq, ← Fin.sum_univ_eq_sum_range f n]
  exact Finset.sum_congr rfl fun k _ => by rw [hf k, mul_one]

/-! Coroot generators matching the statement. -/

def gA (n a d : ℕ) : Fin n → ℕ := fun k => if a ≤ k.1 ∧ k.1 ≤ a + d then 1 else 0
def g1 (n a d : ℕ) : Fin n → ℕ := fun k => if a ≤ k.1 ∧ k.1 < a + 1 + d then 1 else 0
def gB2 (n a : ℕ) : Fin n → ℕ :=
  fun k => if k.1 = n - 1 then 1 else if a ≤ k.1 ∧ k.1 < n - 1 then 2 else 0
def gB3 (n a d : ℕ) : Fin n → ℕ := fun k =>
  if k.1 = n - 1 then 1
  else if a + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
  else if a ≤ k.1 ∧ k.1 < a + 1 + d then 1 else 0
def gC2 (n a : ℕ) : Fin n → ℕ := fun k => if a ≤ k.1 then 1 else 0
def gC3 (n a d : ℕ) : Fin n → ℕ := fun k =>
  if a + 1 + d ≤ k.1 then 2
  else if a ≤ k.1 ∧ k.1 < a + 1 + d then 1 else 0
def gD2 (n a : ℕ) : Fin n → ℕ :=
  fun k => if k.1 = n - 1 then 1 else if a ≤ k.1 ∧ k.1 < n - 2 then 1 else 0
def gD3 (n a d : ℕ) : Fin n → ℕ := fun k =>
  if k.1 = n - 1 ∨ k.1 = n - 2 then 1
  else if a + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
  else if a ≤ k.1 ∧ k.1 < a + 1 + d then 1 else 0

theorem htA (n a d : ℕ) (h : a + d < n) : corootEval (gA n a d) (fun _ => 1) = d + 1 := by
  rw [ce_one_eq _ (fun x => ind a (a + d + 1) x)
    (fun k => by simp only [gA, ind]; split_ifs <;> omega), sum_ind]
  omega

theorem ht1 (n a d : ℕ) (h : a + 1 + d ≤ n) : corootEval (g1 n a d) (fun _ => 1) = d + 1 := by
  rw [ce_one_eq _ (fun x => ind a (a + 1 + d) x)
    (fun k => by simp only [g1, ind]), sum_ind]
  omega

theorem htB2 (n a : ℕ) (h : a < n) :
    corootEval (gB2 n a) (fun _ => 1) = 2 * (n - 1 - a) + 1 := by
  rw [ce_one_eq _ (fun x => ind (n - 1) n x + 2 * ind a (n - 1) x)
    (fun k => by have := k.isLt; simp only [gB2, ind]; split_ifs <;> omega)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
  omega

theorem htB3 (n a d : ℕ) (h : a + 1 + d < n) :
    corootEval (gB3 n a d) (fun _ => 1) = 2 * n - 2 - 2 * a - d := by
  rw [ce_one_eq _ (fun x => ind (n - 1) n x + 2 * ind (a + 1 + d) (n - 1) x + ind a (a + 1 + d) x)
    (fun k => by have := k.isLt; simp only [gB3, ind]; split_ifs <;> omega)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
  omega

theorem htC2 (n a : ℕ) (h : a < n) : corootEval (gC2 n a) (fun _ => 1) = n - a := by
  rw [ce_one_eq _ (fun x => ind a n x)
    (fun k => by have := k.isLt; simp only [gC2, ind]; split_ifs <;> omega), sum_ind]
  omega

theorem htC3 (n a d : ℕ) (h : a + 1 + d < n) :
    corootEval (gC3 n a d) (fun _ => 1) = 2 * n - 2 * a - d - 1 := by
  rw [ce_one_eq _ (fun x => 2 * ind (a + 1 + d) n x + ind a (a + 1 + d) x)
    (fun k => by have := k.isLt; simp only [gC3, ind]; split_ifs <;> omega)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
  omega

theorem htD2 (n a : ℕ) (h : a + 1 < n) :
    corootEval (gD2 n a) (fun _ => 1) = n - 1 - a := by
  rw [ce_one_eq _ (fun x => ind (n - 1) n x + ind a (n - 2) x)
    (fun k => by have := k.isLt; simp only [gD2, ind]; split_ifs <;> omega)]
  simp only [Finset.sum_add_distrib, sum_ind]
  omega

theorem htD3 (n a d : ℕ) (h : a + 1 + d + 1 < n) :
    corootEval (gD3 n a d) (fun _ => 1) = 2 * n - 3 - 2 * a - d := by
  rw [ce_one_eq _ (fun x => ind (n - 2) n x + 2 * ind (a + 1 + d) (n - 2) x + ind a (a + 1 + d) x)
    (fun k => by have := k.isLt; simp only [gD3, ind]; split_ifs <;> omega)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
  omega


theorem repA (n : ℕ) (F : (Fin n → ℕ) → ℕ) :
    listProd ((posCorootsA n).map F) = ∏ p ∈ TT n n (fun a => n - a), F (gA n p.1 p.2) := by
  rw [listProd_eq]; exact rep_block n n (fun a => n - a) (fun a _ => Nat.sub_le n a) (gA n) F

theorem repB (n : ℕ) (F : (Fin n → ℕ) → ℕ) :
    listProd ((posCorootsB n).map F) =
      (∏ p ∈ TT n n (fun a => n - a - 1), F (g1 n p.1 p.2)) * (∏ a ∈ range n, F (gB2 n a)) *
        ∏ p ∈ TT n n (fun a => n - a - 1), F (gB3 n p.1 p.2) := by
  rw [listProd_eq]
  have e : posCorootsB n =
      ((List.range n).flatMap fun a => (List.range (n - a - 1)).map (g1 n a)) ++
      (List.range n).map (gB2 n) ++
      ((List.range n).flatMap fun a => (List.range (n - a - 1)).map (gB3 n a)) := rfl
  rw [e, List.map_append, List.map_append, List.prod_append, List.prod_append,
    rep_block n n (fun a => n - a - 1) (fun a _ => by omega) (g1 n) F,
    rep_block n n (fun a => n - a - 1) (fun a _ => by omega) (gB3 n) F, List.map_map, lrange_prod]
  try rfl

theorem repC (n : ℕ) (F : (Fin n → ℕ) → ℕ) :
    listProd ((posCorootsC n).map F) =
      (∏ p ∈ TT n n (fun a => n - a - 1), F (g1 n p.1 p.2)) * (∏ a ∈ range n, F (gC2 n a)) *
        ∏ p ∈ TT n n (fun a => n - a - 1), F (gC3 n p.1 p.2) := by
  rw [listProd_eq]
  have e : posCorootsC n =
      ((List.range n).flatMap fun a => (List.range (n - a - 1)).map (g1 n a)) ++
      (List.range n).map (gC2 n) ++
      ((List.range n).flatMap fun a => (List.range (n - a - 1)).map (gC3 n a)) := rfl
  rw [e, List.map_append, List.map_append, List.prod_append, List.prod_append,
    rep_block n n (fun a => n - a - 1) (fun a _ => by omega) (g1 n) F,
    rep_block n n (fun a => n - a - 1) (fun a _ => by omega) (gC3 n) F, List.map_map, lrange_prod]
  try rfl

theorem repD (n : ℕ) (F : (Fin n → ℕ) → ℕ) :
    listProd ((posCorootsD n).map F) =
      (∏ p ∈ TT n n (fun a => n - a - 1), F (g1 n p.1 p.2)) * (∏ a ∈ range (n - 1), F (gD2 n a)) *
        ∏ p ∈ TT (n - 1) n (fun a => n - 2 - a), F (gD3 n p.1 p.2) := by
  rw [listProd_eq]
  have e : posCorootsD n =
      ((List.range n).flatMap fun a => (List.range (n - a - 1)).map (g1 n a)) ++
      (List.range (n - 1)).map (gD2 n) ++
      ((List.range (n - 1)).flatMap fun a => (List.range (n - 2 - a)).map (gD3 n a)) := rfl
  rw [e, List.map_append, List.map_append, List.prod_append, List.prod_append,
    rep_block n n (fun a => n - a - 1) (fun a _ => by omega) (g1 n) F,
    rep_block (n - 1) n (fun a => n - 2 - a) (fun a _ => by omega) (gD3 n) F, List.map_map,
    lrange_prod]
  try rfl

theorem lbA (n : ℕ) (hn : 1 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i < n) (hm : 1 ≤ m ⟨i, hi⟩) :
    (n + 1) * weylDen (.A n hn) ≤ weylNum (.A n hn) m := by
  have eD : weylDen (.A n hn) =
      ∏ p ∈ TT n n (fun a => n - a), corootEval (gA n p.1 p.2) (fun _ => 1) :=
    repA n (fun c => corootEval c (fun _ => 1))
  have eN : weylNum (.A n hn) m =
      ∏ p ∈ TT n n (fun a => n - a), corootEval (gA n p.1 p.2) (fun k => m k + 1) :=
    repA n (fun c => corootEval c (fun k => m k + 1))
  rw [eD, eN]
  have key : (n + 1) * ∏ p ∈ TT n n (fun a => n - a), corootEval (gA n p.1 p.2) (fun _ => 1) ≤
      1 * ∏ p ∈ TT n n (fun a => n - a), corootEval (gA n p.1 p.2) (fun k => m k + 1) := by
    apply subratio (U := (range n).image (fun j => (min i (n - 1 - j), j)))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [mem_TT]; omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · apply chain_lb _ _ _ 0 n (n + 1) 1 (by omega) (by omega)
      · intro j hj
        show corootEval (gA n (min i (n - 1 - j)) j) (fun _ => 1) = 0 + 1 + j
        rw [htA n _ _ (by omega)]; omega
      · intro j hj
        show 0 + 2 + j ≤ corootEval (gA n (min i (n - 1 - j)) j) (fun k => m k + 1)
        have h1 := A_ge (gA n (min i (n - 1 - j)) j) m ⟨i, hi⟩ 1
          (by simp only [gA, Fin.val_mk]; split_ifs <;> omega) hm
        rw [htA n _ _ (by omega)] at h1; omega
  simpa using key

theorem attA (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : Fin n → ℕ, IsNontrivialWeight m ∧ weylNum (.A n hn) m = (n + 1) * weylDen (.A n hn) := by
  refine ⟨fun k => if k = ⟨0, hn⟩ then 1 else 0, ⟨⟨0, hn⟩, by simp⟩, ?_⟩
  have eD : weylDen (.A n hn) =
      ∏ p ∈ TT n n (fun a => n - a), corootEval (gA n p.1 p.2) (fun _ => 1) :=
    repA n (fun c => corootEval c (fun _ => 1))
  have eN : weylNum (.A n hn) (fun k => if k = ⟨0, hn⟩ then 1 else 0) =
      ∏ p ∈ TT n n (fun a => n - a),
        corootEval (gA n p.1 p.2) (fun k => (if k = ⟨0, hn⟩ then 1 else 0) + 1) :=
    repA n (fun c => corootEval c (fun k => (if k = ⟨0, hn⟩ then 1 else 0) + 1))
  rw [eD]; refine eN.trans ?_
  have key : 1 * ∏ p ∈ TT n n (fun a => n - a),
        corootEval (gA n p.1 p.2) (fun k => (if k = ⟨0, hn⟩ then 1 else 0) + 1) =
      (n + 1) * ∏ p ∈ TT n n (fun a => n - a), corootEval (gA n p.1 p.2) (fun _ => 1) := by
    apply subratio_eq (U := (range n).image (fun j => (0, j)))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [mem_TT]; omega
    · rintro ⟨a, d⟩ hx hxU
      simp only [mem_TT] at hx
      have ha : a ≠ 0 := by
        rintro rfl
        exact hxU (Finset.mem_image.2 ⟨d, Finset.mem_range.2 (by omega), rfl⟩)
      show corootEval (gA n a d) (fun k => (if k = ⟨0, hn⟩ then 1 else 0) + 1) =
        corootEval (gA n a d) (fun _ => 1)
      rw [ce_single]
      have : gA n a d ⟨0, hn⟩ = 0 := by simp only [gA, Fin.val_mk]; split_ifs <;> omega
      omega
    · apply chain_eq _ _ _ 0 n (n + 1) 1 (by omega) (by omega)
      · intro j hj
        show corootEval (gA n 0 j) (fun _ => 1) = 0 + 1 + j
        rw [htA n _ _ (by omega)]; omega
      · intro j hj
        show corootEval (gA n 0 j) (fun k => (if k = ⟨0, hn⟩ then 1 else 0) + 1) = 0 + 2 + j
        rw [ce_single, htA n _ _ (by omega)]
        have : gA n 0 j ⟨0, hn⟩ = 1 := by simp only [gA, Fin.val_mk]; split_ifs <;> omega
        omega
  simpa using key

theorem blk1_chain (n : ℕ) (m : Fin n → ℕ) (i : ℕ) (hi : i + 2 ≤ n) (hm : 1 ≤ m ⟨i, by omega⟩) :
    n * ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun _ => 1) ≤
      1 * ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun k => m k + 1) := by
  apply subratio (U := (range (n - 1)).image (fun j => (min i (n - 2 - j), j)))
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [mem_TT]; omega
  · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
  · apply chain_lb _ _ _ 0 (n - 1) n 1 (by omega) (by omega)
    · intro j hj
      show corootEval (g1 n (min i (n - 2 - j)) j) (fun _ => 1) = 0 + 1 + j
      rw [ht1 n _ _ (by omega)]; omega
    · intro j hj
      show 0 + 2 + j ≤ corootEval (g1 n (min i (n - 2 - j)) j) (fun k => m k + 1)
      have h1 := A_ge (g1 n (min i (n - 2 - j)) j) m ⟨i, by omega⟩ 1
        (by simp only [g1]; split_ifs <;> omega) hm
      rw [ht1 n _ _ (by omega)] at h1; omega

theorem row0_eq {N M : ℕ} {r : ℕ → ℕ} (A B : ℕ × ℕ → ℕ) (φ : ℕ → ℕ × ℕ) (s H p q : ℕ)
    (hp : p = s + 1 + H) (hq : q = s + 1)
    (hφ : ∀ j < H, φ j ∈ TT N M r) (hcov : ∀ d, (0, d) ∈ TT N M r → ∃ j < H, φ j = (0, d))
    (hoff : ∀ a d, (a, d) ∈ TT N M r → a ≠ 0 → A (a, d) = B (a, d))
    (hB : ∀ j < H, B (φ j) = s + 1 + j) (hA : ∀ j < H, A (φ j) = s + 2 + j) :
    q * ∏ x ∈ TT N M r, A x = p * ∏ x ∈ TT N M r, B x := by
  apply subratio_eq (U := (range H).image φ)
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx; exact hφ j hj
  · rintro ⟨a, d⟩ hx hxU
    apply hoff a d hx
    rintro rfl
    obtain ⟨j, hj, hjd⟩ := hcov d hx
    exact hxU (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, hjd⟩)
  · exact chain_eq A B φ s H p q hp hq hB hA

theorem blk1_e0 (n : ℕ) (h0 : 0 < n) :
    1 * ∏ p ∈ TT n n (fun a => n - a - 1),
        corootEval (g1 n p.1 p.2) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
      n * ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun _ => 1) := by
  refine row0_eq _ _ (fun j => (0, j)) 0 (n - 1) n 1 (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_TT]; omega
  · intro d hd; simp only [mem_TT] at hd; exact ⟨d, by omega, rfl⟩
  · intro a d _ ha
    show corootEval (g1 n a d) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
      corootEval (g1 n a d) (fun _ => 1)
    rw [ce_single]
    have : g1 n a d ⟨0, h0⟩ = 0 := by simp only [g1]; split_ifs <;> omega
    omega
  · intro j hj
    show corootEval (g1 n 0 j) (fun _ => 1) = 0 + 1 + j
    rw [ht1 n _ _ (by omega)]; omega
  · intro j hj
    show corootEval (g1 n 0 j) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) = 0 + 2 + j
    rw [ce_single, ht1 n _ _ (by omega)]
    have : g1 n 0 j ⟨0, h0⟩ = 1 := by simp only [g1]; split_ifs <;> omega
    omega

theorem denB (n : ℕ) (hn : 2 ≤ n) : weylDen (.B n hn) =
    (∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun _ => 1)) *
      (∏ a ∈ range n, corootEval (gB2 n a) (fun _ => 1)) *
        ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (gB3 n p.1 p.2) (fun _ => 1) :=
  repB n (fun c => corootEval c (fun _ => 1))

theorem numB (n : ℕ) (hn : 2 ≤ n) (m : Fin n → ℕ) : weylNum (.B n hn) m =
    (∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun k => m k + 1)) *
      (∏ a ∈ range n, corootEval (gB2 n a) (fun k => m k + 1)) *
        ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (gB3 n p.1 p.2) (fun k => m k + 1) :=
  repB n (fun c => corootEval c (fun k => m k + 1))

theorem lbB (n : ℕ) (hn : 2 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i + 2 ≤ n)
    (hm : 1 ≤ m ⟨i, by omega⟩) : (2 * n + 1) * weylDen (.B n hn) ≤ weylNum (.B n hn) m := by
  rw [denB, numB]
  refine combine3 (blk1_chain n m i hi hm) ?_ ?_ (p2 := 2 * n + 1) (q2 := 2 * n - 1)
    (p3 := 2 * n - 1) (q3 := n) ?_ ?_
  · apply single_ratio (x := 0) (Finset.mem_range.2 (by omega))
    · intro y _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · show (2 * n + 1) * corootEval (gB2 n 0) (fun _ => 1) ≤
        (2 * n - 1) * corootEval (gB2 n 0) (fun k => m k + 1)
      have h1 := A_ge (gB2 n 0) m ⟨i, by omega⟩ 2 (by simp only [gB2]; split_ifs <;> omega) hm
      rw [htB2 n 0 (by omega)] at h1 ⊢
      have e : 2 * (n - 1 - 0) + 1 = 2 * n - 1 := by omega
      rw [e] at h1 ⊢
      rw [Nat.mul_comm (2 * n + 1)]
      exact Nat.mul_le_mul_left _ (by omega)
  · apply subratio (U := (range (n - 1)).image (fun j => (0, n - 2 - j)))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [mem_TT]; omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · apply chain_lb _ _ _ (n - 1) (n - 1) (2 * n - 1) n (by omega) (by omega)
      · intro j hj
        show corootEval (gB3 n 0 (n - 2 - j)) (fun _ => 1) = n - 1 + 1 + j
        rw [htB3 n 0 _ (by omega)]; omega
      · intro j hj
        show n - 1 + 2 + j ≤ corootEval (gB3 n 0 (n - 2 - j)) (fun k => m k + 1)
        have h1 := A_ge (gB3 n 0 (n - 2 - j)) m ⟨i, by omega⟩ 1
          (by simp only [gB3]; split_ifs <;> omega) hm
        rw [htB3 n 0 _ (by omega)] at h1; omega
  · exact le_of_eq (by ring)
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (by omega)) (by omega)

theorem lbBs (n : ℕ) (hn : 3 ≤ n) (m : Fin n → ℕ) (hm : 1 ≤ m ⟨n - 1, by omega⟩) :
    (2 * n + 1) * weylDen (.B n (by omega)) ≤ weylNum (.B n (by omega)) m := by
  rw [denB, numB]
  refine combine3 (triv_ratio _ (fun x _ => ce_mono _ (fun k => Nat.le_add_left 1 (m k)))) ?_ ?_
    (p2 := 16 * n) (q2 := 3 * (2 * n - 1)) (p3 := 2 * n - 1) (q3 := 2) ?_ ?_
  · apply subratio (U := {n - 1, n - 2, 0})
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_singleton, Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega), Finset.prod_singleton]
      show 16 * n * (corootEval (gB2 n (n - 1)) (fun _ => 1) *
          (corootEval (gB2 n (n - 2)) (fun _ => 1) * corootEval (gB2 n 0) (fun _ => 1))) ≤
        3 * (2 * n - 1) * (corootEval (gB2 n (n - 1)) (fun k => m k + 1) *
          (corootEval (gB2 n (n - 2)) (fun k => m k + 1) * corootEval (gB2 n 0) (fun k => m k + 1)))
      have a1 := A_ge (gB2 n (n - 1)) m ⟨n - 1, by omega⟩ 1 (by simp [gB2]) hm
      have a2 := A_ge (gB2 n (n - 2)) m ⟨n - 1, by omega⟩ 1 (by simp [gB2]) hm
      have a3 := A_ge (gB2 n 0) m ⟨n - 1, by omega⟩ 1 (by simp [gB2]) hm
      rw [htB2 n _ (by omega)] at a1 a2 a3
      rw [htB2 n _ (by omega), htB2 n _ (by omega), htB2 n _ (by omega)]
      have e1 : 2 * (n - 1 - (n - 1)) + 1 = 1 := by omega
      have e2 : 2 * (n - 1 - (n - 2)) + 1 = 3 := by omega
      have e3 : 2 * (n - 1 - 0) + 1 = 2 * n - 1 := by omega
      rw [e1] at a1 ⊢; rw [e2] at a2 ⊢; rw [e3] at a3 ⊢
      calc 16 * n * (1 * (3 * (2 * n - 1))) = 3 * (2 * n - 1) * (2 * (4 * (2 * n))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (by omega)))
  · apply subratio (U := (range (2 * n - 3)).image
      (fun j => if j + 3 ≤ n then (n - 2 - j, j) else (0, 2 * n - 4 - j)))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      split_ifs <;> simp only [mem_TT] <;> omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · apply chain_lb _ _ _ 1 (2 * n - 3) (2 * n - 1) 2 (by omega) (by omega)
      · intro j hj
        split_ifs with hj3
        · show corootEval (gB3 n (n - 2 - j) j) (fun _ => 1) = 1 + 1 + j
          rw [htB3 n _ _ (by omega)]; omega
        · show corootEval (gB3 n 0 (2 * n - 4 - j)) (fun _ => 1) = 1 + 1 + j
          rw [htB3 n _ _ (by omega)]; omega
      · intro j hj
        split_ifs with hj3
        · show 1 + 2 + j ≤ corootEval (gB3 n (n - 2 - j) j) (fun k => m k + 1)
          have h1 := A_ge (gB3 n (n - 2 - j) j) m ⟨n - 1, by omega⟩ 1 (by simp [gB3]) hm
          rw [htB3 n _ _ (by omega)] at h1; omega
        · show 1 + 2 + j ≤ corootEval (gB3 n 0 (2 * n - 4 - j)) (fun k => m k + 1)
          have h1 := A_ge (gB3 n 0 (2 * n - 4 - j)) m ⟨n - 1, by omega⟩ 1 (by simp [gB3]) hm
          rw [htB3 n _ _ (by omega)] at h1; omega
  · have h6 : 6 * (2 * n + 1) ≤ 16 * n := by omega
    calc (2 * n + 1) * (1 * (3 * (2 * n - 1)) * 2) = (6 * (2 * n + 1)) * (2 * n - 1) := by ring
      _ ≤ (16 * n) * (2 * n - 1) := Nat.mul_le_mul_right _ h6
      _ = 1 * (16 * n) * (2 * n - 1) := by ring
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.mul_pos (by norm_num) (by omega))) (by norm_num)

theorem attB (n : ℕ) (hn : 3 ≤ n) :
    ∃ m : Fin n → ℕ, IsNontrivialWeight m ∧
      weylNum (.B n (by omega)) m = (2 * n + 1) * weylDen (.B n (by omega)) := by
  have h0 : 0 < n := by omega
  refine ⟨fun k => if k = ⟨0, h0⟩ then 1 else 0, ⟨⟨0, h0⟩, by simp⟩, ?_⟩
  rw [denB]; refine (numB n (by omega) _).trans ?_
  refine combine3_eq (blk1_e0 n h0) ?_ ?_ (p2 := 2 * n + 1) (q2 := 2 * n - 1)
    (p3 := 2 * n - 1) (q3 := n) ?_ ?_
  · apply single_eq (x := 0) (Finset.mem_range.2 h0)
    · intro y _ hy
      show corootEval (gB2 n y) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        corootEval (gB2 n y) (fun _ => 1)
      rw [ce_single]
      have : gB2 n y ⟨0, h0⟩ = 0 := by simp only [gB2]; split_ifs <;> omega
      omega
    · show (2 * n - 1) * corootEval (gB2 n 0) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        (2 * n + 1) * corootEval (gB2 n 0) (fun _ => 1)
      rw [ce_single, htB2 n 0 h0]
      have : gB2 n 0 ⟨0, h0⟩ = 2 := by simp only [gB2]; split_ifs <;> omega
      rw [this]
      have e : 2 * (n - 1 - 0) + 1 = 2 * n - 1 := by omega
      have e2 : 2 * n - 1 + 2 = 2 * n + 1 := by omega
      rw [e, e2, Nat.mul_comm]
  · refine row0_eq _ _ (fun j => (0, n - 2 - j)) (n - 1) (n - 1) (2 * n - 1) n (by omega) (by omega)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_TT]; omega
    · intro d hd; simp only [mem_TT] at hd
      exact ⟨n - 2 - d, by omega, Prod.ext rfl (by show n - 2 - (n - 2 - d) = d; omega)⟩
    · intro a d _ ha
      show corootEval (gB3 n a d) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        corootEval (gB3 n a d) (fun _ => 1)
      rw [ce_single]
      have : gB3 n a d ⟨0, h0⟩ = 0 := by simp only [gB3]; split_ifs <;> omega
      omega
    · intro j hj
      show corootEval (gB3 n 0 (n - 2 - j)) (fun _ => 1) = n - 1 + 1 + j
      rw [htB3 n _ _ (by omega)]; omega
    · intro j hj
      show corootEval (gB3 n 0 (n - 2 - j)) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        n - 1 + 2 + j
      rw [ce_single, htB3 n _ _ (by omega)]
      have : gB3 n 0 (n - 2 - j) ⟨0, h0⟩ = 1 := by simp only [gB3]; split_ifs <;> omega
      omega
  · ring
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (by omega)) (by omega)

theorem denC (n : ℕ) (hn : 3 ≤ n) : weylDen (.C n hn) =
    (∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun _ => 1)) *
      (∏ a ∈ range n, corootEval (gC2 n a) (fun _ => 1)) *
        ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (gC3 n p.1 p.2) (fun _ => 1) :=
  repC n (fun c => corootEval c (fun _ => 1))

theorem numC (n : ℕ) (hn : 3 ≤ n) (m : Fin n → ℕ) : weylNum (.C n hn) m =
    (∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun k => m k + 1)) *
      (∏ a ∈ range n, corootEval (gC2 n a) (fun k => m k + 1)) *
        ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (gC3 n p.1 p.2) (fun k => m k + 1) :=
  repC n (fun c => corootEval c (fun k => m k + 1))

theorem blkC3 (n : ℕ) (hn : 3 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i < n)
    (hm : 1 ≤ m ⟨i, hi⟩) :
    (2 * n) * ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (gC3 n p.1 p.2) (fun _ => 1) ≤
      (n + 1) * ∏ p ∈ TT n n (fun a => n - a - 1), corootEval (gC3 n p.1 p.2) (fun k => m k + 1) := by
  apply subratio (U := (range (n - 1)).image (fun j => (0, n - 2 - j)))
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [mem_TT]; omega
  · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
  · apply chain_lb _ _ _ n (n - 1) (2 * n) (n + 1) (by omega) (by omega)
    · intro j hj
      show corootEval (gC3 n 0 (n - 2 - j)) (fun _ => 1) = n + 1 + j
      rw [htC3 n 0 _ (by omega)]; omega
    · intro j hj
      show n + 2 + j ≤ corootEval (gC3 n 0 (n - 2 - j)) (fun k => m k + 1)
      have h1 := A_ge (gC3 n 0 (n - 2 - j)) m ⟨i, hi⟩ 1
        (by simp only [gC3]; split_ifs <;> omega) hm
      rw [htC3 n 0 _ (by omega)] at h1; omega

theorem lbC (n : ℕ) (hn : 3 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i + 2 ≤ n)
    (hm : 1 ≤ m ⟨i, by omega⟩) : (2 * n) * weylDen (.C n hn) ≤ weylNum (.C n hn) m := by
  rw [denC, numC]
  refine combine3 (blk1_chain n m i hi hm) ?_ (blkC3 n hn m i (by omega) hm) (p2 := n + 1) (q2 := n)
    ?_ ?_
  · apply single_ratio (x := 0) (Finset.mem_range.2 (by omega))
    · intro y _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · show (n + 1) * corootEval (gC2 n 0) (fun _ => 1) ≤ n * corootEval (gC2 n 0) (fun k => m k + 1)
      have h1 := A_ge (gC2 n 0) m ⟨i, by omega⟩ 1 (by simp only [gC2]; split_ifs <;> omega) hm
      rw [htC2 n 0 (by omega)] at h1 ⊢
      rw [Nat.sub_zero] at h1 ⊢
      rw [Nat.mul_comm (n + 1)]
      exact Nat.mul_le_mul_left _ (by omega)
  · exact le_of_eq (by ring)
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (by omega)) (by omega)

theorem lbCs (n : ℕ) (hn : 3 ≤ n) (m : Fin n → ℕ) (hm : 1 ≤ m ⟨n - 1, by omega⟩) :
    (2 * n) * weylDen (.C n hn) ≤ weylNum (.C n hn) m := by
  rw [denC, numC]
  refine combine3 (triv_ratio _ (fun x _ => ce_mono _ (fun k => Nat.le_add_left 1 (m k)))) ?_
    (blkC3 n hn m (n - 1) (by omega) hm) (p2 := n + 1) (q2 := 1) ?_ ?_
  · apply subratio (U := (range n).image (fun j => n - 1 - j))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Finset.mem_range]; omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · apply chain_lb _ _ _ 0 n (n + 1) 1 (by omega) (by omega)
      · intro j hj
        show corootEval (gC2 n (n - 1 - j)) (fun _ => 1) = 0 + 1 + j
        rw [htC2 n _ (by omega)]; omega
      · intro j hj
        show 0 + 2 + j ≤ corootEval (gC2 n (n - 1 - j)) (fun k => m k + 1)
        have h1 := A_ge (gC2 n (n - 1 - j)) m ⟨n - 1, by omega⟩ 1
          (by simp only [gC2]; split_ifs <;> omega) hm
        rw [htC2 n _ (by omega)] at h1; omega
  · exact le_of_eq (by ring)
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos Nat.one_pos) (by omega)

theorem attC (n : ℕ) (hn : 3 ≤ n) :
    ∃ m : Fin n → ℕ, IsNontrivialWeight m ∧
      weylNum (.C n hn) m = (2 * n) * weylDen (.C n hn) := by
  have h0 : 0 < n := by omega
  refine ⟨fun k => if k = ⟨0, h0⟩ then 1 else 0, ⟨⟨0, h0⟩, by simp⟩, ?_⟩
  rw [denC]; refine (numC n hn _).trans ?_
  refine combine3_eq (blk1_e0 n h0) ?_ ?_ (p2 := n + 1) (q2 := n)
    (p3 := 2 * n) (q3 := n + 1) ?_ ?_
  · apply single_eq (x := 0) (Finset.mem_range.2 h0)
    · intro y _ hy
      show corootEval (gC2 n y) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        corootEval (gC2 n y) (fun _ => 1)
      rw [ce_single]
      have : gC2 n y ⟨0, h0⟩ = 0 := by simp only [gC2]; split_ifs <;> omega
      omega
    · show n * corootEval (gC2 n 0) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        (n + 1) * corootEval (gC2 n 0) (fun _ => 1)
      rw [ce_single, htC2 n 0 h0]
      have : gC2 n 0 ⟨0, h0⟩ = 1 := by simp only [gC2]; split_ifs <;> omega
      rw [this, Nat.sub_zero]; ring
  · refine row0_eq _ _ (fun j => (0, n - 2 - j)) n (n - 1) (2 * n) (n + 1) (by omega) (by omega)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_TT]; omega
    · intro d hd; simp only [mem_TT] at hd
      exact ⟨n - 2 - d, by omega, Prod.ext rfl (by show n - 2 - (n - 2 - d) = d; omega)⟩
    · intro a d _ ha
      show corootEval (gC3 n a d) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        corootEval (gC3 n a d) (fun _ => 1)
      rw [ce_single]
      have : gC3 n a d ⟨0, h0⟩ = 0 := by simp only [gC3]; split_ifs <;> omega
      omega
    · intro j hj
      show corootEval (gC3 n 0 (n - 2 - j)) (fun _ => 1) = n + 1 + j
      rw [htC3 n _ _ (by omega)]; omega
    · intro j hj
      show corootEval (gC3 n 0 (n - 2 - j)) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        n + 2 + j
      rw [ce_single, htC3 n _ _ (by omega)]
      have : gC3 n 0 (n - 2 - j) ⟨0, h0⟩ = 1 := by simp only [gC3]; split_ifs <;> omega
      omega
  · ring
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (by omega)) (by omega)

theorem denD (n : ℕ) (hn : 4 ≤ n) : weylDen (.D n hn) =
    (∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun _ => 1)) *
      (∏ a ∈ range (n - 1), corootEval (gD2 n a) (fun _ => 1)) *
        ∏ p ∈ TT (n - 1) n (fun a => n - 2 - a), corootEval (gD3 n p.1 p.2) (fun _ => 1) :=
  repD n (fun c => corootEval c (fun _ => 1))

theorem numD (n : ℕ) (hn : 4 ≤ n) (m : Fin n → ℕ) : weylNum (.D n hn) m =
    (∏ p ∈ TT n n (fun a => n - a - 1), corootEval (g1 n p.1 p.2) (fun k => m k + 1)) *
      (∏ a ∈ range (n - 1), corootEval (gD2 n a) (fun k => m k + 1)) *
        ∏ p ∈ TT (n - 1) n (fun a => n - 2 - a), corootEval (gD3 n p.1 p.2) (fun k => m k + 1) :=
  repD n (fun c => corootEval c (fun k => m k + 1))

theorem chainD3_0 (n : ℕ) (hn : 4 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i < n)
    (hm : 1 ≤ m ⟨i, hi⟩) (hci : ∀ d, d + 3 ≤ n → 1 ≤ gD3 n 0 d ⟨i, hi⟩) :
    (2 * (n - 1)) * ∏ x ∈ (range (n - 2)).image (fun j => (0, n - 3 - j)),
        corootEval (gD3 n x.1 x.2) (fun _ => 1) ≤
      n * ∏ x ∈ (range (n - 2)).image (fun j => (0, n - 3 - j)),
        corootEval (gD3 n x.1 x.2) (fun k => m k + 1) := by
  apply chain_lb _ _ _ (n - 1) (n - 2) (2 * (n - 1)) n (by omega) (by omega)
  · intro j hj
    show corootEval (gD3 n 0 (n - 3 - j)) (fun _ => 1) = n - 1 + 1 + j
    rw [htD3 n 0 _ (by omega)]; omega
  · intro j hj
    show n - 1 + 2 + j ≤ corootEval (gD3 n 0 (n - 3 - j)) (fun k => m k + 1)
    have h1 := A_ge (gD3 n 0 (n - 3 - j)) m ⟨i, hi⟩ 1 (hci _ (by omega)) hm
    rw [htD3 n 0 _ (by omega)] at h1; omega

theorem lbD (n : ℕ) (hn : 4 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i + 3 ≤ n)
    (hm : 1 ≤ m ⟨i, by omega⟩) : (2 * n) * weylDen (.D n hn) ≤ weylNum (.D n hn) m := by
  rw [denD, numD]
  refine combine3 (blk1_chain n m i (by omega) hm) ?_ ?_ (p2 := n) (q2 := n - 1)
    (p3 := 2 * (n - 1)) (q3 := n) ?_ ?_
  · apply single_ratio (x := 0) (Finset.mem_range.2 (by omega))
    · intro y _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · show n * corootEval (gD2 n 0) (fun _ => 1) ≤ (n - 1) * corootEval (gD2 n 0) (fun k => m k + 1)
      have h1 := A_ge (gD2 n 0) m ⟨i, by omega⟩ 1 (by simp only [gD2]; split_ifs <;> omega) hm
      rw [htD2 n 0 (by omega)] at h1 ⊢
      rw [Nat.sub_zero] at h1 ⊢
      rw [Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ (by omega)
  · apply subratio (U := (range (n - 2)).image (fun j => (0, n - 3 - j)))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [mem_TT]; omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · exact chainD3_0 n hn m i (by omega) hm
        (fun d hd => by simp only [gD3]; split_ifs <;> omega)
  · exact le_of_eq (by ring)
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (by omega)) (by omega)

theorem blkD3_spin (n : ℕ) (hn : 4 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i = n - 2 ∨ i = n - 1)
    (hm : 1 ≤ m ⟨i, by omega⟩) :
    (2 * (n - 1) * (2 * (n - 2))) *
        ∏ p ∈ TT (n - 1) n (fun a => n - 2 - a), corootEval (gD3 n p.1 p.2) (fun _ => 1) ≤
      (n * (n - 1)) *
        ∏ p ∈ TT (n - 1) n (fun a => n - 2 - a), corootEval (gD3 n p.1 p.2) (fun k => m k + 1) := by
  apply subratio (U := (range (n - 2)).image (fun j => (0, n - 3 - j)) ∪
    (range (n - 3)).image (fun j => (1, n - 4 - j)))
  · apply Finset.union_subset
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [mem_TT]; omega
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [mem_TT]; omega
  · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
  · apply union_ratio
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [Finset.mem_image, Finset.mem_range] at hx0 hx1
      obtain ⟨j, -, rfl⟩ := hx0
      obtain ⟨j', -, h⟩ := hx1
      simp [Prod.ext_iff] at h
    · exact chainD3_0 n hn m i (by omega) hm
        (fun d hd => by simp only [gD3]; split_ifs <;> omega)
    · apply chain_lb _ _ _ (n - 2) (n - 3) (2 * (n - 2)) (n - 1) (by omega) (by omega)
      · intro j hj
        show corootEval (gD3 n 1 (n - 4 - j)) (fun _ => 1) = n - 2 + 1 + j
        rw [htD3 n 1 _ (by omega)]; omega
      · intro j hj
        show n - 2 + 2 + j ≤ corootEval (gD3 n 1 (n - 4 - j)) (fun k => m k + 1)
        have h1 := A_ge (gD3 n 1 (n - 4 - j)) m ⟨i, by omega⟩ 1
          (by simp only [gD3]; split_ifs <;> omega) hm
        rw [htD3 n 1 _ (by omega)] at h1; omega

theorem hKD (n : ℕ) (hn : 4 ≤ n) :
    2 * n * (1 * 1 * (n * (n - 1))) ≤ n * 1 * (2 * (n - 1) * (2 * (n - 2))) := by
  have hv : n ≤ 2 * (n - 2) := by omega
  calc 2 * n * (1 * 1 * (n * (n - 1))) = (n * (n - 1) * 2) * n := by ring
    _ ≤ (n * (n - 1) * 2) * (2 * (n - 2)) := Nat.mul_le_mul_left _ hv
    _ = n * 1 * (2 * (n - 1) * (2 * (n - 2))) := by ring

theorem lbDs (n : ℕ) (hn : 4 ≤ n) (m : Fin n → ℕ) (i : ℕ) (hi : i = n - 2 ∨ i = n - 1)
    (hm : 1 ≤ m ⟨i, by omega⟩) : (2 * n) * weylDen (.D n hn) ≤ weylNum (.D n hn) m := by
  rw [denD, numD]
  have h3 := blkD3_spin n hn m i hi hm
  have hq : 0 < 1 * 1 * (n * (n - 1)) := Nat.mul_pos Nat.one_pos (Nat.mul_pos (by omega) (by omega))
  rcases hi with rfl | rfl
  · exact combine3 (blk1_chain n m (n - 2) (by omega) hm)
      (triv_ratio _ (fun x _ => ce_mono _ (fun k => Nat.le_add_left 1 (m k)))) h3 (hKD n hn) hq
  · refine combine3 (triv_ratio _ (fun x _ => ce_mono _ (fun k => Nat.le_add_left 1 (m k)))) ?_ h3
      (p2 := n) (q2 := 1) (by have := hKD n hn; linarith) hq
    apply subratio (U := (range (n - 1)).image (fun j => n - 2 - j))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Finset.mem_range]; omega
    · intro x _; exact ce_mono _ (fun k => Nat.le_add_left 1 (m k))
    · apply chain_lb _ _ _ 0 (n - 1) n 1 (by omega) (by omega)
      · intro j hj
        show corootEval (gD2 n (n - 2 - j)) (fun _ => 1) = 0 + 1 + j
        rw [htD2 n _ (by omega)]; omega
      · intro j hj
        show 0 + 2 + j ≤ corootEval (gD2 n (n - 2 - j)) (fun k => m k + 1)
        have h1 := A_ge (gD2 n (n - 2 - j)) m ⟨n - 1, by omega⟩ 1
          (by simp only [gD2]; split_ifs <;> omega) hm
        rw [htD2 n _ (by omega)] at h1; omega

theorem attD (n : ℕ) (hn : 4 ≤ n) :
    ∃ m : Fin n → ℕ, IsNontrivialWeight m ∧
      weylNum (.D n hn) m = (2 * n) * weylDen (.D n hn) := by
  have h0 : 0 < n := by omega
  refine ⟨fun k => if k = ⟨0, h0⟩ then 1 else 0, ⟨⟨0, h0⟩, by simp⟩, ?_⟩
  rw [denD]; refine (numD n hn _).trans ?_
  refine combine3_eq (blk1_e0 n h0) ?_ ?_ (p2 := n) (q2 := n - 1)
    (p3 := 2 * (n - 1)) (q3 := n) ?_ ?_
  · apply single_eq (x := 0) (Finset.mem_range.2 (by omega))
    · intro y hy0 hy
      simp only [Finset.mem_range] at hy0
      show corootEval (gD2 n y) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        corootEval (gD2 n y) (fun _ => 1)
      rw [ce_single]
      have : gD2 n y ⟨0, h0⟩ = 0 := by simp only [gD2]; split_ifs <;> omega
      omega
    · show (n - 1) * corootEval (gD2 n 0) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        n * corootEval (gD2 n 0) (fun _ => 1)
      rw [ce_single, htD2 n 0 (by omega)]
      have : gD2 n 0 ⟨0, h0⟩ = 1 := by simp only [gD2]; split_ifs <;> omega
      rw [this, Nat.sub_zero]
      have e : n - 1 + 1 = n := by omega
      rw [e, Nat.mul_comm]
  · refine row0_eq _ _ (fun j => (0, n - 3 - j)) (n - 1) (n - 2) (2 * (n - 1)) n (by omega)
      (by omega) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_TT]; omega
    · intro d hd; simp only [mem_TT] at hd
      exact ⟨n - 3 - d, by omega, Prod.ext rfl (by show n - 3 - (n - 3 - d) = d; omega)⟩
    · intro a d _ ha
      show corootEval (gD3 n a d) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        corootEval (gD3 n a d) (fun _ => 1)
      rw [ce_single]
      have : gD3 n a d ⟨0, h0⟩ = 0 := by simp only [gD3]; split_ifs <;> omega
      omega
    · intro j hj
      show corootEval (gD3 n 0 (n - 3 - j)) (fun _ => 1) = n - 1 + 1 + j
      rw [htD3 n _ _ (by omega)]; omega
    · intro j hj
      show corootEval (gD3 n 0 (n - 3 - j)) (fun k => (if k = ⟨0, h0⟩ then 1 else 0) + 1) =
        n - 1 + 2 + j
      rw [ce_single, htD3 n _ _ (by omega)]
      have : gD3 n 0 (n - 3 - j) ⟨0, h0⟩ = 1 := by simp only [gD3]; split_ifs <;> omega
      omega
  · ring
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (by omega)) (by omega)

theorem posA (n : ℕ) : ∀ c ∈ posCorootsA n, 0 < corootEval c (fun _ => 1) := by
  intro c hc
  simp only [posCorootsA, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨a, ha, d, hd, rfl⟩ := hc
  refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨a, ha⟩)
  simp

theorem posB (n : ℕ) (hn : 2 ≤ n) : ∀ c ∈ posCorootsB n, 0 < corootEval c (fun _ => 1) := by
  intro c hc
  simp only [posCorootsB, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  rcases hc with (⟨a, ha, d, hd, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, d, hd, rfl⟩
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨a, ha⟩); simp <;> split_ifs <;> omega
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨n - 1, by omega⟩); simp
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨n - 1, by omega⟩); simp

theorem posC (n : ℕ) (hn : 3 ≤ n) : ∀ c ∈ posCorootsC n, 0 < corootEval c (fun _ => 1) := by
  intro c hc
  simp only [posCorootsC, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  rcases hc with (⟨a, ha, d, hd, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, d, hd, rfl⟩
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨a, ha⟩); simp <;> split_ifs <;> omega
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨a, ha⟩); simp <;> split_ifs <;> omega
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨a, ha⟩); simp <;> split_ifs <;> omega

theorem posD (n : ℕ) (hn : 4 ≤ n) : ∀ c ∈ posCorootsD n, 0 < corootEval c (fun _ => 1) := by
  intro c hc
  simp only [posCorootsD, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  rcases hc with (⟨a, ha, d, hd, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, d, hd, rfl⟩
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨a, ha⟩); simp <;> split_ifs <;> omega
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨n - 1, by omega⟩); simp
  · refine lt_of_lt_of_le ?_ (le_ce_one _ ⟨n - 1, by omega⟩); simp

theorem simpleA (n : ℕ) (i : Fin n) :
    ∃ c ∈ posCorootsA n, 0 < c i ∧ corootEval c (fun _ => 1) = 1 := by
  have := i.2
  exact ⟨gA n i.1 0, List.mem_flatMap.2 ⟨i.1, List.mem_range.2 i.2,
    List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩⟩, by simp [gA],
    by rw [htA n i.1 0 (by omega)]⟩

theorem simpleB (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∃ c ∈ posCorootsB n, 0 < c i ∧ corootEval c (fun _ => 1) = 1 := by
  have := i.2
  by_cases h : i.1 + 1 < n
  · exact ⟨g1 n i.1 0, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_flatMap.2 ⟨i.1, List.mem_range.2 i.2,
        List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩⟩)))), by simp [g1],
      by rw [ht1 n i.1 0 (by omega)]⟩
  · exact ⟨gB2 n (n - 1), List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨n - 1, List.mem_range.2 (by omega), rfl⟩)))),
      by simp only [gB2]; split_ifs <;> omega, by rw [htB2 n (n - 1) (by omega)]; omega⟩

theorem simpleC (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    ∃ c ∈ posCorootsC n, 0 < c i ∧ corootEval c (fun _ => 1) = 1 := by
  have := i.2
  by_cases h : i.1 + 1 < n
  · exact ⟨g1 n i.1 0, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_flatMap.2 ⟨i.1, List.mem_range.2 i.2,
        List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩⟩)))), by simp [g1],
      by rw [ht1 n i.1 0 (by omega)]⟩
  · exact ⟨gC2 n (n - 1), List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨n - 1, List.mem_range.2 (by omega), rfl⟩)))),
      by simp only [gC2]; split_ifs <;> omega, by rw [htC2 n (n - 1) (by omega)]; omega⟩

theorem simpleD (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    ∃ c ∈ posCorootsD n, 0 < c i ∧ corootEval c (fun _ => 1) = 1 := by
  have := i.2
  by_cases h : i.1 + 1 < n
  · exact ⟨g1 n i.1 0, List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_flatMap.2 ⟨i.1, List.mem_range.2 i.2,
        List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩⟩)))), by simp [g1],
      by rw [ht1 n i.1 0 (by omega)]⟩
  · exact ⟨gD2 n (n - 2), List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨n - 2, List.mem_range.2 (by omega), rfl⟩)))),
      by simp only [gD2]; split_ifs <;> omega, by rw [htD2 n (n - 2) (by omega)]; omega⟩

theorem numMono (X : CartanType) (m₁ m₂ : Fin X.rank → ℕ) (h : ∀ k, m₁ k ≤ m₂ k) :
    weylNum X m₁ ≤ weylNum X m₂ :=
  lprod_mono _ _ _ (fun c _ => ce_mono c (fun k => Nat.add_le_add_right (h k) 1))

theorem single_le {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (hi : 0 < m i) :
    ∀ k, (if k = i then 1 else 0) ≤ m k := by
  intro k; by_cases h : k = i
  · rw [if_pos h, h]; exact hi
  · rw [if_neg h]; exact Nat.zero_le _

theorem exB2 :
    4 * weylDen (.B 2 (le_refl 2)) ≤
      weylNum (.B 2 (le_refl 2)) (fun k => if k = ⟨1, by decide⟩ then 1 else 0) ∧
    weylNum (.B 2 (le_refl 2)) (fun k => if k = ⟨1, by decide⟩ then 1 else 0) =
      4 * weylDen (.B 2 (le_refl 2)) := by decide +kernel

theorem exG2 : (∀ c ∈ posCoroots .G2, 0 < corootEval c (fun _ => 1)) ∧
    (∀ i : Fin CartanType.G2.rank, ∃ c ∈ posCoroots .G2, 0 < c i ∧ corootEval c (fun _ => 1) = 1) ∧
    (∀ i : Fin CartanType.G2.rank,
      minNontrivialDim .G2 * weylDen .G2 ≤ weylNum .G2 (fun k => if k = i then 1 else 0)) ∧
    weylNum .G2 (fun k => if k = ⟨0, by decide⟩ then 1 else 0) =
      minNontrivialDim .G2 * weylDen .G2 := by decide +kernel

theorem exF4 : (∀ c ∈ posCoroots .F4, 0 < corootEval c (fun _ => 1)) ∧
    (∀ i : Fin CartanType.F4.rank, ∃ c ∈ posCoroots .F4, 0 < c i ∧ corootEval c (fun _ => 1) = 1) ∧
    (∀ i : Fin CartanType.F4.rank,
      minNontrivialDim .F4 * weylDen .F4 ≤ weylNum .F4 (fun k => if k = i then 1 else 0)) ∧
    weylNum .F4 (fun k => if k = ⟨3, by decide⟩ then 1 else 0) =
      minNontrivialDim .F4 * weylDen .F4 := by decide +kernel

theorem exE6 : (∀ c ∈ posCoroots .E6, 0 < corootEval c (fun _ => 1)) ∧
    (∀ i : Fin CartanType.E6.rank, ∃ c ∈ posCoroots .E6, 0 < c i ∧ corootEval c (fun _ => 1) = 1) ∧
    (∀ i : Fin CartanType.E6.rank,
      minNontrivialDim .E6 * weylDen .E6 ≤ weylNum .E6 (fun k => if k = i then 1 else 0)) ∧
    weylNum .E6 (fun k => if k = ⟨0, by decide⟩ then 1 else 0) =
      minNontrivialDim .E6 * weylDen .E6 := by decide +kernel

theorem exE7 : (∀ c ∈ posCoroots .E7, 0 < corootEval c (fun _ => 1)) ∧
    (∀ i : Fin CartanType.E7.rank, ∃ c ∈ posCoroots .E7, 0 < c i ∧ corootEval c (fun _ => 1) = 1) ∧
    (∀ i : Fin CartanType.E7.rank,
      minNontrivialDim .E7 * weylDen .E7 ≤ weylNum .E7 (fun k => if k = i then 1 else 0)) ∧
    weylNum .E7 (fun k => if k = ⟨6, by decide⟩ then 1 else 0) =
      minNontrivialDim .E7 * weylDen .E7 := by decide +kernel

theorem exE8 : (∀ c ∈ posCoroots .E8, 0 < corootEval c (fun _ => 1)) ∧
    (∀ i : Fin CartanType.E8.rank, ∃ c ∈ posCoroots .E8, 0 < c i ∧ corootEval c (fun _ => 1) = 1) ∧
    (∀ i : Fin CartanType.E8.rank,
      minNontrivialDim .E8 * weylDen .E8 ≤ weylNum .E8 (fun k => if k = i then 1 else 0)) ∧
    weylNum .E8 (fun k => if k = ⟨7, by decide⟩ then 1 else 0) =
      minNontrivialDim .E8 * weylDen .E8 := by decide +kernel

def Data (X : CartanType) : Prop :=
  (∀ c ∈ posCoroots X, 0 < corootEval c (fun _ => 1)) ∧
  (∀ i : Fin X.rank, ∃ c ∈ posCoroots X, 0 < c i ∧ corootEval c (fun _ => 1) = 1) ∧
  (∀ m : Fin X.rank → ℕ, IsNontrivialWeight m → minNontrivialDim X * weylDen X ≤ weylNum X m) ∧
  (∃ m : Fin X.rank → ℕ, IsNontrivialWeight m ∧ weylNum X m = minNontrivialDim X * weylDen X) ∧
  X.rank + 1 ≤ minNontrivialDim X

theorem dataX (X : CartanType) : Data X := by
  cases X with
  | A n hn =>
    exact ⟨posA n, simpleA n, fun m ⟨⟨i, hi⟩, hm⟩ => lbA n hn m i hi hm, attA n hn,
      by simp only [CartanType.rank, minNontrivialDim]; omega⟩
  | B n hn =>
    refine ⟨posB n hn, simpleB n hn, ?_, ?_,
      by simp only [CartanType.rank, minNontrivialDim]; split_ifs <;> omega⟩
    · rintro m ⟨⟨i, hi⟩, hm⟩
      change i < n at hi
      by_cases h1 : i + 2 ≤ n
      · exact le_trans (Nat.mul_le_mul_right _ (by simp only [minNontrivialDim]; split_ifs <;> omega))
          (lbB n hn m i h1 hm)
      · obtain rfl : i = n - 1 := by omega
        by_cases h2 : n = 2
        · subst h2
          show 4 * weylDen (.B 2 hn) ≤ weylNum (.B 2 hn) m
          exact exB2.1.trans (numMono _ _ _ (single_le m ⟨1, by show 1 < 2; omega⟩ hm))
        · exact le_trans (Nat.mul_le_mul_right _
            (by simp only [minNontrivialDim]; split_ifs <;> omega)) (lbBs n (by omega) m hm)
    · by_cases h2 : n = 2
      · subst h2; exact ⟨_, ⟨⟨1, by show 1 < 2; omega⟩, by simp⟩, exB2.2⟩
      · obtain ⟨m, hm, he⟩ := attB n (by omega)
        refine ⟨m, hm, he.trans ?_⟩
        simp only [minNontrivialDim, if_neg h2]
  | C n hn =>
    refine ⟨posC n hn, simpleC n hn, ?_, attC n hn,
      by simp only [CartanType.rank, minNontrivialDim]; omega⟩
    rintro m ⟨⟨i, hi⟩, hm⟩
    change i < n at hi
    by_cases h1 : i + 2 ≤ n
    · exact lbC n hn m i h1 hm
    · obtain rfl : i = n - 1 := by omega
      exact lbCs n hn m hm
  | D n hn =>
    refine ⟨posD n hn, simpleD n hn, ?_, attD n hn,
      by simp only [CartanType.rank, minNontrivialDim]; omega⟩
    rintro m ⟨⟨i, hi⟩, hm⟩
    change i < n at hi
    by_cases h1 : i + 3 ≤ n
    · exact lbD n hn m i h1 hm
    · exact lbDs n hn m i (by omega) hm
  | E6 =>
    obtain ⟨h1, h2, h3, h4⟩ := exE6
    exact ⟨h1, h2, fun m ⟨i, hi⟩ => (h3 i).trans (numMono _ _ _ (single_le m i hi)),
      ⟨_, ⟨⟨0, by decide⟩, by decide⟩, h4⟩, by decide⟩
  | E7 =>
    obtain ⟨h1, h2, h3, h4⟩ := exE7
    exact ⟨h1, h2, fun m ⟨i, hi⟩ => (h3 i).trans (numMono _ _ _ (single_le m i hi)),
      ⟨_, ⟨⟨6, by decide⟩, by decide⟩, h4⟩, by decide⟩
  | E8 =>
    obtain ⟨h1, h2, h3, h4⟩ := exE8
    exact ⟨h1, h2, fun m ⟨i, hi⟩ => (h3 i).trans (numMono _ _ _ (single_le m i hi)),
      ⟨_, ⟨⟨7, by decide⟩, by decide⟩, h4⟩, by decide⟩
  | F4 =>
    obtain ⟨h1, h2, h3, h4⟩ := exF4
    exact ⟨h1, h2, fun m ⟨i, hi⟩ => (h3 i).trans (numMono _ _ _ (single_le m i hi)),
      ⟨_, ⟨⟨3, by decide⟩, by decide⟩, h4⟩, by decide⟩
  | G2 =>
    obtain ⟨h1, h2, h3, h4⟩ := exG2
    exact ⟨h1, h2, fun m ⟨i, hi⟩ => (h3 i).trans (numMono _ _ _ (single_le m i hi)),
      ⟨_, ⟨⟨0, by decide⟩, by decide⟩, h4⟩, by decide⟩

theorem den_pos (X : CartanType) : 0 < weylDen X := lprod_pos _ _ (dataX X).1

theorem part1 (X : CartanType) :
    0 < weylDen X ∧
      (∀ m₁ m₂ : Fin X.rank → Nat, (∀ i, m₁ i ≤ m₂ i) → weylNum X m₁ ≤ weylNum X m₂) ∧
      (∀ m₁ m₂ : Fin X.rank → Nat,
        (∀ i, m₁ i ≤ m₂ i) → (∃ i, m₁ i < m₂ i) → weylNum X m₁ < weylNum X m₂) := by
  obtain ⟨hpos, hsimp, -, -, -⟩ := dataX X
  refine ⟨den_pos X, fun m₁ m₂ h => numMono X m₁ m₂ h, ?_⟩
  rintro m₁ m₂ h ⟨i, hi⟩
  obtain ⟨c₀, hc₀, hci, -⟩ := hsimp i
  exact lprod_strict _ _ _ (fun c _ => ce_mono c (fun k => Nat.add_le_add_right (h k) 1))
    (fun c hc => lt_of_lt_of_le (hpos c hc) (ce_mono c (fun k => Nat.le_add_left 1 (m₁ k)))) c₀ hc₀
    (ce_strict c₀ (fun k => Nat.add_le_add_right (h k) 1) i (Nat.add_lt_add_right hi 1) hci)

theorem wle {n : ℕ} (m : Fin n → ℕ) (k : Fin n) : m k ≤ weightSum m := by
  rw [ws_eq]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem part3 (X : CartanType) (m : Fin X.rank → ℕ) (hm : IsNontrivialWeight m) :
    (X.rank + weightSum m) * weylDen X ≤ weylNum X m := by
  obtain ⟨-, hsimp, hlb, -, hrk⟩ := dataX X
  have key : ∀ s (m : Fin X.rank → ℕ), weightSum m = s + 1 →
      (X.rank + (s + 1)) * weylDen X ≤ weylNum X m := by
    intro s
    induction s with
    | zero =>
      intro m hm
      have hnt : IsNontrivialWeight m := by
        by_contra hcon
        simp only [IsNontrivialWeight, not_exists, not_lt, Nat.le_zero] at hcon
        rw [ws_eq] at hm; simp [hcon] at hm
      calc (X.rank + (0 + 1)) * weylDen X ≤ minNontrivialDim X * weylDen X :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := hlb m hnt
    | succ s ih =>
      intro m hm
      obtain ⟨i, hi⟩ : ∃ i, 0 < m i := by
        by_contra hcon
        push Not at hcon
        rw [ws_eq] at hm
        have : ∑ k, m k = 0 := Finset.sum_eq_zero fun k _ => by have := hcon k; omega
        omega
      obtain ⟨m', hdec⟩ : ∃ m' : Fin X.rank → ℕ, ∀ k, m k = m' k + (if k = i then 1 else 0) :=
        ⟨fun k => if k = i then m k - 1 else m k, fun k => by
          by_cases h : k = i
          · subst h; simp only [if_true]; omega
          · simp only [h, if_false]; omega⟩
      have hws : weightSum m' = s + 1 := by
        rw [ws_eq] at hm ⊢
        have : ∑ k, m k = ∑ k, m' k + 1 := by
          rw [Finset.sum_congr rfl (fun k _ => hdec k), Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        omega
      have h1 := ih m' hws
      obtain ⟨c₀, hc₀, hci, hcb⟩ := hsimp i
      have hle : ∀ k, m' k + 1 ≤ m k + 1 := fun k => by
        have := hdec k; split_ifs at this <;> omega
      have hlt : m' i + 1 < m i + 1 := by have := hdec i; simp at this; omega
      have h2 := lprod_incr (posCoroots X) (fun c => corootEval c (fun k => m' k + 1))
        (fun c => corootEval c (fun k => m k + 1)) (fun c => corootEval c (fun _ => 1))
        (fun c _ => ce_mono c hle) (fun c _ => ce_mono c (fun k => Nat.le_add_left 1 (m' k))) c₀ hc₀
        (ce_strict c₀ hle i hlt hci) hcb
      calc (X.rank + (s + 1 + 1)) * weylDen X = (X.rank + (s + 1)) * weylDen X + weylDen X := by ring
        _ ≤ weylNum X m' + weylDen X := Nat.add_le_add_right h1 _
        _ ≤ weylNum X m := h2
  obtain ⟨i, hi⟩ := hm
  have h1 := wle m i
  have := key (weightSum m - 1) m (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

def code : CartanType → ℕ × ℕ
  | .A n _ => (0, n)
  | .B n _ => (1, n)
  | .C n _ => (2, n)
  | .D n _ => (3, n)
  | .E6 => (4, 0)
  | .E7 => (5, 0)
  | .E8 => (6, 0)
  | .F4 => (7, 0)
  | .G2 => (8, 0)

theorem code_inj : Function.Injective code := by
  intro X Y h
  cases X <;> cases Y <;> simp_all [code]

theorem fin_rank (N : ℕ) : {X : CartanType | X.rank ≤ N}.Finite := by
  refine Set.Finite.of_finite_image ?_ code_inj.injOn
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range 9 ×ˢ Finset.range (N + 1)))
  rintro _ ⟨X, hX, rfl⟩
  simp only [Set.mem_setOf_eq] at hX
  cases X <;> simp_all [code, CartanType.rank] <;> omega

def toPair (N : ℕ) (r : IrrepSpec) : CartanType × (Fin (N + 1) → ℕ) :=
  (r.cartan, fun k => if h : k.1 < r.cartan.rank then r.weight ⟨k.1, h⟩ else 0)

theorem fin_cx (N : ℕ) : {r : IrrepSpec | r.complexity ≤ N}.Finite := by
  refine Set.Finite.of_finite_image (f := toPair N) ?_ ?_
  · apply Set.Finite.subset ((fin_rank N).prod
      (Set.Finite.pi (t := fun _ : Fin (N + 1) => Set.Iic N) (fun _ => Set.finite_Iic N)))
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_setOf_eq, IrrepSpec.complexity] at hr
    refine ⟨?_, ?_⟩
    · show r.cartan.rank ≤ N; omega
    · intro k _
      show (if h : k.1 < r.cartan.rank then r.weight ⟨k.1, h⟩ else 0) ≤ N
      split_ifs with h
      · have := wle r.weight ⟨k.1, h⟩; omega
      · exact Nat.zero_le _
  · rintro ⟨X₁, w₁⟩ h₁ ⟨X₂, w₂⟩ h₂ h
    simp only [Set.mem_setOf_eq, IrrepSpec.complexity] at h₁ h₂
    simp only [toPair, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    congr 1
    funext k
    have := congrFun h ⟨k.1, by have := k.2; omega⟩
    simpa using this

theorem cx_le (r : IrrepSpec) (D : ℕ) (hnt : IsNontrivialWeight r.weight)
    (hle : weylNum r.cartan r.weight ≤ D * weylDen r.cartan) : r.complexity ≤ D := by
  have h1 := part3 r.cartan r.weight hnt
  exact Nat.le_of_mul_le_mul_right (h1.trans hle) (den_pos r.cartan)

theorem finE (D : ℕ) : {r : IrrepSpec | IsNontrivialWeight r.weight ∧
    weylNum r.cartan r.weight ≤ D * weylDen r.cartan}.Finite :=
  (fin_cx D).subset fun r ⟨hnt, hle⟩ => cx_le r D hnt hle

theorem finL (N : ℕ) : {r : IrrepSpec | IsNontrivialWeight r.weight ∧ r.complexity = N}.Finite :=
  (fin_cx N).subset fun r ⟨_, he⟩ => by show r.complexity ≤ N; omega

end OMA.P_mo_154556

open OMA.P_mo_154556

theorem OMA.solution : type_of% @OMA.S_mo_154556.main := by
  refine ⟨fun X => part1 X, fun X => ⟨(dataX X).2.2.1, (dataX X).2.2.2.1⟩, part3, ?_, ?_⟩
  · refine ⟨fun D => (finE D).toFinset.toList, ?_, ?_, ?_, ?_⟩
    · intro D r hr
      exact (Set.Finite.mem_toFinset (finE D)).1 (Finset.mem_toList.1 hr)
    · intro D r h1 h2
      exact Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩)
    · intro D; exact Finset.nodup_toList _
    · intro D₁ D₂ hD r hr
      obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset (finE D₁)).1 (Finset.mem_toList.1 hr)
      exact Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2
        ⟨h1, h2.trans (Nat.mul_le_mul_right _ hD)⟩)
  · refine ⟨fun N => (finL N).toFinset.toList, ?_, ?_, ?_, ?_⟩
    · intro N r hr
      exact (Set.Finite.mem_toFinset (finL N)).1 (Finset.mem_toList.1 hr)
    · intro N r h1 h2
      exact Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩)
    · intro N; exact Finset.nodup_toList _
    · intro D r h1 h2
      exact ⟨r.complexity, cx_le r D h1 h2,
        Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨h1, rfl⟩)⟩
