import OMAStatements.S_mo_506960

open OMA.S_mo_506960

namespace OMA.P_mo_506960

abbrev G := Multiplicative ℤ × Multiplicative ℤ

def mkG (a b : ℤ) : G := (Multiplicative.ofAdd a, Multiplicative.ofAdd b)

def e₁ : G := mkG 1 0
def e₂ : G := mkG 0 1

def S : Finset G := {e₁, e₁⁻¹, e₂, e₂⁻¹}

lemma mkG_mul (a₁ b₁ a₂ b₂ : ℤ) : mkG a₁ b₁ * mkG a₂ b₂ = mkG (a₁ + a₂) (b₁ + b₂) := rfl

lemma mkG_inv (a b : ℤ) : (mkG a b)⁻¹ = mkG (-a) (-b) := rfl

lemma mkG_zero : mkG 0 0 = 1 := rfl

lemma mkG_inj {a₁ b₁ a₂ b₂ : ℤ} (h : mkG a₁ b₁ = mkG a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  exact Prod.mk.inj h

lemma e₁_inv : e₁⁻¹ = mkG (-1) 0 := rfl
lemma e₂_inv : e₂⁻¹ = mkG 0 (-1) := rfl

lemma hS_one : (1 : G) ∉ S := by decide

lemma hS_sym : ∀ s ∈ S, s⁻¹ ∈ S := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl <;> simp

lemma hS_gen : Subgroup.closure (S : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : e₁ ∈ Subgroup.closure (S : Set G) := Subgroup.subset_closure (by simp [S])
  have h2 : e₂ ∈ Subgroup.closure (S : Set G) := Subgroup.subset_closure (by simp [S])
  have hg : g = e₁ ^ (Multiplicative.toAdd g.1) * e₂ ^ (Multiplicative.toAdd g.2) := by
    apply Prod.ext
    · simp [e₁, e₂, mkG, ← ofAdd_zsmul]
    · simp [e₁, e₂, mkG, ← ofAdd_zsmul]
  rw [hg]
  exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)

noncomputable def μ (g : G) : ℝ :=
  if g = e₁ then 9 / 20
  else if g = e₁⁻¹ then 1 / 20
  else if g = e₂ then 9 / 20
  else if g = e₂⁻¹ then 1 / 20
  else 0

lemma μ_e₁ : μ e₁ = 9 / 20 := by simp [μ]
lemma μ_e₁_inv : μ e₁⁻¹ = 1 / 20 := by
  have h1 : e₁⁻¹ ≠ e₁ := by decide
  simp [μ, h1]
lemma μ_e₂ : μ e₂ = 9 / 20 := by
  have h1 : e₂ ≠ e₁ := by decide
  have h2 : e₂ ≠ e₁⁻¹ := by decide
  simp [μ, h1, h2]
lemma μ_e₂_inv : μ e₂⁻¹ = 1 / 20 := by
  have h1 : e₂⁻¹ ≠ e₁ := by decide
  have h2 : e₂⁻¹ ≠ e₁⁻¹ := by decide
  have h3 : e₂⁻¹ ≠ e₂ := by decide
  simp [μ, h1, h2, h3]

lemma hμ_pos : ∀ s ∈ S, 0 < μ s := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · rw [μ_e₁]; norm_num
  · rw [μ_e₁_inv]; norm_num
  · rw [μ_e₂]; norm_num
  · rw [μ_e₂_inv]; norm_num

lemma hμ_supp : ∀ g, g ∉ S → μ g = 0 := by
  intro g hg
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
  rcases hg with ⟨h1, h2, h3, h4⟩
  simp [μ, h1, h2, h3, h4]

lemma hμ_sum : ∑ s ∈ S, μ s = 1 := by
  have h12 : e₁ ≠ e₁⁻¹ := by decide
  have h13 : e₁ ≠ e₂ := by decide
  have h14 : e₁ ≠ e₂⁻¹ := by decide
  have h23 : e₁⁻¹ ≠ e₂ := by decide
  have h24 : e₁⁻¹ ≠ e₂⁻¹ := by decide
  have h34 : e₂ ≠ e₂⁻¹ := by decide
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.sum_singleton, h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self]
  rw [μ_e₁, μ_e₁_inv, μ_e₂, μ_e₂_inv]
  norm_num

/-! ### Nonnegativity and exponential tilting upper bound -/

lemma walkProb_nonneg (n : ℕ) (g : G) : 0 ≤ walkProb S μ n g := by
  induction n generalizing g with
  | zero =>
    simp only [walkProb]
    split_ifs <;> norm_num
  | succ n ih =>
    simp only [walkProb]
    exact Finset.sum_nonneg fun s hs => mul_nonneg (ih _) (le_of_lt (hμ_pos s hs))

noncomputable def box (n : ℕ) : Finset G :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).image
    (fun p => mkG p.1 p.2)

lemma mem_box_iff (n : ℕ) (g : G) :
    g ∈ box n ↔ -(n : ℤ) ≤ Multiplicative.toAdd g.1 ∧ Multiplicative.toAdd g.1 ≤ (n : ℤ) ∧
                -(n : ℤ) ≤ Multiplicative.toAdd g.2 ∧ Multiplicative.toAdd g.2 ≤ (n : ℤ) := by
  simp only [box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
    exact ⟨ha1, ha2, hb1, hb2⟩
  · rintro ⟨ha1, ha2, hb1, hb2⟩
    refine ⟨Multiplicative.toAdd g.1, Multiplicative.toAdd g.2, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ?_⟩
    exact Prod.ext rfl rfl

lemma walkProb_eq_zero_of_not_mem_box (n : ℕ) (g : G) (hg : g ∉ box n) :
    walkProb S μ n g = 0 := by
  induction n generalizing g with
  | zero =>
    simp only [walkProb]
    split_ifs with h
    · exfalso; apply hg; subst h; rw [mem_box_iff]; simp
    · rfl
  | succ n ih =>
    simp only [walkProb]
    apply Finset.sum_eq_zero
    intro s hs
    have hsub : g * s⁻¹ ∉ box n := by
      intro hmem
      apply hg
      rw [mem_box_iff] at hmem ⊢
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · simp only [e₁_inv, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd] at hmem
        omega
      · simp only [inv_inv, e₁, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd] at hmem
        omega
      · simp only [e₂_inv, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd] at hmem
        omega
      · simp only [inv_inv, e₂, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd] at hmem
        omega
    rw [ih (g * s⁻¹) hsub, zero_mul]

noncomputable def wt (r s : ℝ) (g : G) : ℝ :=
  r ^ (Multiplicative.toAdd g.1) * s ^ (Multiplicative.toAdd g.2)

lemma wt_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (g : G) : 0 < wt r s g :=
  mul_pos (zpow_pos hr _) (zpow_pos hs _)

lemma wt_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (g h : G) :
    wt r s (g * h) = wt r s g * wt r s h := by
  simp only [wt, Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add₀ hr, zpow_add₀ hs]
  ring

lemma wt_inv {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (g : G) :
    wt r s g⁻¹ = (wt r s g)⁻¹ := by
  simp only [wt, Prod.fst_inv, Prod.snd_inv, toAdd_inv, zpow_neg, mul_inv]

lemma sum_wt_walkProb {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    ∑ g ∈ box n, wt r s g * walkProb S μ n g = (∑ u ∈ S, μ u * wt r s u) ^ n := by
  induction n with
  | zero =>
    have hbox0 : box 0 = {1} := by
      ext g
      rw [mem_box_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨ha1, ha2, hb1, hb2⟩
        have h1 : Multiplicative.toAdd g.1 = 0 := by omega
        have h2 : Multiplicative.toAdd g.2 = 0 := by omega
        apply Prod.ext
        · exact Multiplicative.toAdd.injective h1
        · exact Multiplicative.toAdd.injective h2
      · rintro rfl; simp
    rw [hbox0, Finset.sum_singleton, pow_zero]
    simp [wt, walkProb]
  | succ n ih =>
    simp only [walkProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [pow_succ']
    rw [← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hsplit : ∀ g ∈ box (n + 1),
        wt r s g * (walkProb S μ n (g * u⁻¹) * μ u) =
        (μ u * wt r s u) * (wt r s (g * u⁻¹) * walkProb S μ n (g * u⁻¹)) := by
      intro g _
      have h1 : wt r s g = wt r s (g * u⁻¹) * wt r s u := by
        rw [← wt_mul (ne_of_gt hr) (ne_of_gt hs), inv_mul_cancel_right]
      rw [h1]; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    congr 1
    have hsub : (box n).image (fun g => g * u) ⊆ box (n + 1) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
      rw [mem_box_iff] at hh ⊢
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp only [e₁, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd]; omega
      · simp only [e₁_inv, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd]; omega
      · simp only [e₂, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd]; omega
      · simp only [e₂_inv, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd]; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ hxy => mul_right_cancel hxy)]
      apply Finset.sum_congr rfl
      intro h _
      simp only [mul_inv_cancel_right]
    · intro g _ hgnot
      have : g * u⁻¹ ∉ box n := by
        intro hmem
        apply hgnot
        exact Finset.mem_image.mpr ⟨g * u⁻¹, hmem, inv_mul_cancel_right g u⟩
      rw [walkProb_eq_zero_of_not_mem_box n (g * u⁻¹) this, mul_zero]

lemma walkProb_le_tilted {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) (g : G) :
    walkProb S μ n g ≤ (wt r s g)⁻¹ * (∑ u ∈ S, μ u * wt r s u) ^ n := by
  by_cases hg : g ∈ box n
  · have hle : wt r s g * walkProb S μ n g ≤ ∑ h ∈ box n, wt r s h * walkProb S μ n h :=
      Finset.single_le_sum (fun h _ => mul_nonneg (le_of_lt (wt_pos hr hs h)) (walkProb_nonneg n h)) hg
    rw [sum_wt_walkProb hr hs n] at hle
    have hw : 0 < wt r s g := wt_pos hr hs g
    rw [inv_mul_eq_div, le_div_iff₀' hw]
    exact hle
  · rw [walkProb_eq_zero_of_not_mem_box n g hg]
    apply mul_nonneg (inv_nonneg.mpr (le_of_lt (wt_pos hr hs g)))
    apply pow_nonneg
    exact Finset.sum_nonneg fun u hu => mul_nonneg (le_of_lt (hμ_pos u hu)) (le_of_lt (wt_pos hr hs u))

lemma phi_eval (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∑ u ∈ S, μ u * wt r s u = (9 / 20) * r + (1 / 20) * r⁻¹ + (9 / 20) * s + (1 / 20) * s⁻¹ := by
  have h12 : e₁ ≠ e₁⁻¹ := by decide
  have h13 : e₁ ≠ e₂ := by decide
  have h14 : e₁ ≠ e₂⁻¹ := by decide
  have h23 : e₁⁻¹ ≠ e₂ := by decide
  have h24 : e₁⁻¹ ≠ e₂⁻¹ := by decide
  have h34 : e₂ ≠ e₂⁻¹ := by decide
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.sum_singleton, h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self]
  rw [μ_e₁, μ_e₁_inv, μ_e₂, μ_e₂_inv, e₁_inv, e₂_inv]
  simp only [wt, e₁, e₂, mkG, toAdd_ofAdd, zpow_one, zpow_zero, zpow_neg_one,
    mul_one, one_mul]
  ring

lemma phi_4_3_1_3 : ∑ u ∈ S, μ u * wt (4 / 3) (1 / 3) u = 15 / 16 := by
  rw [phi_eval (4 / 3) (1 / 3) (by norm_num) (by norm_num)]
  norm_num

lemma phi_1_3_4_3 : ∑ u ∈ S, μ u * wt (1 / 3) (4 / 3) u = 15 / 16 := by
  rw [phi_eval (1 / 3) (4 / 3) (by norm_num) (by norm_num)]
  norm_num

lemma h_trans : ∀ g : G, Summable (fun n => walkProb S μ n g) := by
  intro g
  refine Summable.of_nonneg_of_le (fun n => walkProb_nonneg n g) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (15 / 16 : ℝ) < 1)).mul_left
      (wt (4 / 3) (1 / 3) g)⁻¹)
  have h := walkProb_le_tilted (by norm_num : (0 : ℝ) < 4 / 3)
    (by norm_num : (0 : ℝ) < 1 / 3) n g
  rwa [phi_4_3_1_3] at h

lemma greenFun_le_horiz (a b : ℕ) :
    greenFun S μ 1 (mkG a b) ≤ 16 * (3 / 4 : ℝ) ^ a * (3 : ℝ) ^ b := by
  simp only [greenFun, inv_one, one_mul]
  have hle : ∀ n : ℕ, walkProb S μ n (mkG a b) ≤
      (wt (4 / 3) (1 / 3) (mkG a b))⁻¹ * (15 / 16 : ℝ) ^ n := by
    intro n
    have h := walkProb_le_tilted (by norm_num : (0 : ℝ) < 4 / 3)
      (by norm_num : (0 : ℝ) < 1 / 3) n (mkG a b)
    rwa [phi_4_3_1_3] at h
  have hsum := Summable.tsum_le_tsum hle (h_trans (mkG a b))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (15 / 16 : ℝ) < 1)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (15 / 16 : ℝ) < 1)] at hsum
  have hw : (wt (4 / 3) (1 / 3) (mkG a b))⁻¹ = (3 / 4 : ℝ) ^ a * (3 : ℝ) ^ b := by
    simp only [wt, mkG, toAdd_ofAdd, zpow_natCast, mul_inv, ← inv_pow]
    norm_num
  rw [hw] at hsum
  linarith

lemma greenFun_le_vert (a b : ℕ) :
    greenFun S μ 1 (mkG a b) ≤ 16 * (3 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by
  simp only [greenFun, inv_one, one_mul]
  have hle : ∀ n : ℕ, walkProb S μ n (mkG a b) ≤
      (wt (1 / 3) (4 / 3) (mkG a b))⁻¹ * (15 / 16 : ℝ) ^ n := by
    intro n
    have h := walkProb_le_tilted (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (0 : ℝ) < 4 / 3) n (mkG a b)
    rwa [phi_1_3_4_3] at h
  have hsum := Summable.tsum_le_tsum hle (h_trans (mkG a b))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (15 / 16 : ℝ) < 1)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (15 / 16 : ℝ) < 1)] at hsum
  have hw : (wt (1 / 3) (4 / 3) (mkG a b))⁻¹ = (3 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by
    simp only [wt, mkG, toAdd_ofAdd, zpow_natCast, mul_inv, ← inv_pow]
    norm_num
  rw [hw] at hsum
  linarith

/-! ### Lower bounds on the Green function -/

lemma walkProb_ge_choose (n : ℕ) :
    ∀ a b : ℕ, a + b = n → (Nat.choose n a : ℝ) * (9 / 20 : ℝ) ^ n ≤ walkProb S μ n (mkG a b) := by
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [walkProb, mkG_zero]
  | succ n ih =>
    intro a b hab
    have hsum_ge : ∀ s ∈ S, walkProb S μ n (mkG a b * s⁻¹) * μ s ≤ walkProb S μ (n + 1) (mkG a b) := by
      intro s hs
      simp only [walkProb]
      exact Finset.single_le_sum (f := fun u => walkProb S μ n (mkG a b * u⁻¹) * μ u)
        (fun u hu => mul_nonneg (walkProb_nonneg n _) (le_of_lt (hμ_pos u hu))) hs
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        have h1 : mkG (0 : ℕ) (b + 1 : ℕ) * e₂⁻¹ = mkG (0 : ℕ) b := by
          simp only [e₂_inv, mkG_mul]; congr 1 <;> omega
        have h2 := hsum_ge e₂ (by simp [S])
        rw [h1, μ_e₂] at h2
        have h3 := ih 0 b (by omega)
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h3 ⊢
        calc (9 / 20 : ℝ) ^ (n + 1) = (9 / 20 : ℝ) ^ n * (9 / 20) := by ring
          _ ≤ walkProb S μ n (mkG 0 b) * (9 / 20) := by linarith
          _ ≤ walkProb S μ (n + 1) (mkG 0 (b + 1 : ℕ)) := h2
    | succ a =>
      cases b with
      | zero =>
        have h1 : mkG (a + 1 : ℕ) (0 : ℕ) * e₁⁻¹ = mkG a (0 : ℕ) := by
          simp only [e₁_inv, mkG_mul]; congr 1 <;> omega
        have h2 := hsum_ge e₁ (by simp [S])
        rw [h1, μ_e₁] at h2
        have h3 := ih a 0 (by omega)
        have ha_eq : a = n := by omega
        subst ha_eq
        simp only [Nat.choose_self, Nat.cast_one, one_mul] at h3 ⊢
        calc (9 / 20 : ℝ) ^ (a + 1) = (9 / 20 : ℝ) ^ a * (9 / 20) := by ring
          _ ≤ walkProb S μ a (mkG a 0) * (9 / 20) := by linarith
          _ ≤ walkProb S μ (a + 1) (mkG (a + 1 : ℕ) 0) := h2
      | succ b =>
        have h1 : mkG (a + 1 : ℕ) (b + 1 : ℕ) * e₁⁻¹ = mkG a (b + 1 : ℕ) := by
          simp only [e₁_inv, mkG_mul]; congr 1 <;> omega
        have h2 : mkG (a + 1 : ℕ) (b + 1 : ℕ) * e₂⁻¹ = mkG (a + 1 : ℕ) b := by
          simp only [e₂_inv, mkG_mul]; congr 1 <;> omega
        have hpair : walkProb S μ n (mkG (a + 1 : ℕ) (b + 1 : ℕ) * e₁⁻¹) * μ e₁ +
                     walkProb S μ n (mkG (a + 1 : ℕ) (b + 1 : ℕ) * e₂⁻¹) * μ e₂ ≤
                     walkProb S μ (n + 1) (mkG (a + 1 : ℕ) (b + 1 : ℕ)) := by
          simp only [walkProb]
          have hsub : ({e₁, e₂} : Finset G) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [S]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun u => walkProb S μ n (mkG (a + 1 : ℕ) (b + 1 : ℕ) * u⁻¹) * μ u) hsub
            (fun u hu _ => mul_nonneg (walkProb_nonneg n _) (le_of_lt (hμ_pos u hu)))
          have hne : e₁ ≠ e₂ := by decide
          rw [Finset.sum_pair hne] at hle
          exact hle
        rw [h1, h2, μ_e₁, μ_e₂] at hpair
        have ih1 := ih a (b + 1) (by omega)
        have ih2 := ih (a + 1) b (by omega)
        rw [Nat.choose_succ_succ, Nat.cast_add]
        calc ((Nat.choose n a : ℝ) + (Nat.choose n (a + 1) : ℝ)) * (9 / 20 : ℝ) ^ (n + 1)
            = ((Nat.choose n a : ℝ) * (9 / 20 : ℝ) ^ n) * (9 / 20) +
              ((Nat.choose n (a + 1) : ℝ) * (9 / 20 : ℝ) ^ n) * (9 / 20) := by ring
          _ ≤ walkProb S μ n (mkG a (b + 1 : ℕ)) * (9 / 20) +
              walkProb S μ n (mkG (a + 1 : ℕ) b) * (9 / 20) := by linarith
          _ ≤ walkProb S μ (n + 1) (mkG (a + 1 : ℕ) (b + 1 : ℕ)) := hpair

lemma greenFun_ge_choose (a b : ℕ) :
    (Nat.choose (a + b) a : ℝ) * (9 / 20 : ℝ) ^ (a + b) ≤ greenFun S μ 1 (mkG a b) := by
  simp only [greenFun, inv_one, one_mul]
  exact le_trans (walkProb_ge_choose (a + b) a b rfl)
    ((h_trans (mkG a b)).le_tsum (a + b) (fun k _ => walkProb_nonneg k _))

lemma greenFun_ge_pow (a b : ℕ) :
    (9 / 20 : ℝ) ^ (a + b) ≤ greenFun S μ 1 (mkG a b) := by
  have hc : (1 : ℝ) ≤ (Nat.choose (a + b) a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hp : 0 ≤ (9 / 20 : ℝ) ^ (a + b) := by positivity
  calc (9 / 20 : ℝ) ^ (a + b) = 1 * (9 / 20 : ℝ) ^ (a + b) := (one_mul _).symm
    _ ≤ (Nat.choose (a + b) a : ℝ) * (9 / 20 : ℝ) ^ (a + b) := mul_le_mul_of_nonneg_right hc hp
    _ ≤ greenFun S μ 1 (mkG a b) := greenFun_ge_choose a b

lemma greenFun_pos (a b : ℕ) : 0 < greenFun S μ 1 (mkG a b) :=
  lt_of_lt_of_le (by positivity) (greenFun_ge_pow a b)

lemma four_pow_le_choose (d : ℕ) : (4 : ℕ) ^ d ≤ (2 * d + 1) * Nat.choose (2 * d) d := by
  have h1 : ∑ k ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) k = 2 ^ (2 * d) :=
    Nat.sum_range_choose (2 * d)
  have h2 : 2 ^ (2 * d) = 4 ^ d := by rw [pow_mul]; norm_num
  rw [← h2, ← h1]
  calc ∑ k ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) k
      ≤ ∑ _k ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) d :=
        Finset.sum_le_sum fun k _ => by
          simpa [Nat.mul_div_cancel_left d (by norm_num : 0 < 2)] using
            Nat.choose_le_middle k (2 * d)
    _ = (2 * d + 1) * Nat.choose (2 * d) d := by simp

lemma greenFun_diag_ge (d : ℕ) :
    (81 / 100 : ℝ) ^ d / (2 * (d : ℝ) + 1) ≤ greenFun S μ 1 (mkG d d) := by
  have hpos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hc : (4 : ℝ) ^ d ≤ (2 * (d : ℝ) + 1) * (Nat.choose (2 * d) d : ℝ) := by
    exact_mod_cast four_pow_le_choose d
  have hge := greenFun_ge_choose d d
  have hdd : d + d = 2 * d := by omega
  rw [hdd] at hge
  have h81 : (81 / 100 : ℝ) ^ d = (4 : ℝ) ^ d * (9 / 20 : ℝ) ^ (2 * d) := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [h81]
  calc (4 : ℝ) ^ d * (9 / 20 : ℝ) ^ (2 * d)
      ≤ ((2 * (d : ℝ) + 1) * (Nat.choose (2 * d) d : ℝ)) * (9 / 20 : ℝ) ^ (2 * d) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((Nat.choose (2 * d) d : ℝ) * (9 / 20 : ℝ) ^ (2 * d)) * (2 * (d : ℝ) + 1) := by ring
    _ ≤ greenFun S μ 1 (mkG d d) * (2 * (d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hge (le_of_lt hpos)

/-! ### Construction of the zigzag geodesic ray -/

def dSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => dSeq k + 1000 * (dSeq k + 1000 * (dSeq k + 1) + 1)

def hLen (k : ℕ) : ℕ := 1000 * (dSeq k + 1)
def aSeq (k : ℕ) : ℕ := dSeq k + hLen k
def vLen (k : ℕ) : ℕ := 1000 * (aSeq k + 1)
def tSeq (k : ℕ) : ℕ := 2 * dSeq k

lemma dSeq_succ (k : ℕ) : dSeq (k + 1) = dSeq k + vLen k := rfl

lemma hLen_le_vLen (k : ℕ) : hLen k ≤ vLen k := by
  simp only [hLen, vLen, aSeq]; omega

lemma hLen_pos (k : ℕ) : 0 < hLen k := by
  simp only [hLen]; omega

lemma vLen_pos (k : ℕ) : 0 < vLen k := by
  simp only [vLen]; omega

lemma dSeq_lt_succ (k : ℕ) : dSeq k < dSeq (k + 1) := by
  rw [dSeq_succ]; have := vLen_pos k; omega

lemma dSeq_strictMono : StrictMono dSeq :=
  strictMono_nat_of_lt_succ dSeq_lt_succ

lemma tSeq_strictMono : StrictMono tSeq :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left (dSeq_strictMono h) (by norm_num)

lemma le_dSeq (k : ℕ) : k ≤ dSeq k := dSeq_strictMono.id_le k

lemma le_tSeq (k : ℕ) : k ≤ tSeq k := by
  have := le_dSeq k; simp only [tSeq]; omega

lemma exists_stage (n : ℕ) : ∃ k : ℕ, n < tSeq (k + 1) :=
  ⟨n, lt_of_le_of_lt (le_tSeq n) (tSeq_strictMono (Nat.lt_succ_self n))⟩

noncomputable def stage (n : ℕ) : ℕ := Nat.find (exists_stage n)

lemma stage_eq {n k : ℕ} (h1 : tSeq k ≤ n) (h2 : n < tSeq (k + 1)) : stage n = k := by
  have hle : stage n ≤ k := Nat.find_min' (exists_stage n) h2
  have hge : k ≤ stage n := by
    by_contra hlt
    push_neg at hlt
    have hspec : n < tSeq (stage n + 1) := Nat.find_spec (exists_stage n)
    have hmono : tSeq (stage n + 1) ≤ tSeq k := tSeq_strictMono.monotone (by omega)
    omega
  omega

noncomputable def dir (n : ℕ) : Bool :=
  let k := stage n
  if n < tSeq k + hLen k then true
  else if n < tSeq k + hLen k + vLen k then false
  else true

noncomputable def step (n : ℕ) : G := if dir n then e₁ else e₂

noncomputable def γ : ℕ → G
  | 0 => 1
  | n + 1 => γ n * step n

lemma step_mem_S (n : ℕ) : step n ∈ S := by
  simp only [step]
  split_ifs <;> simp [S]

lemma dir_phase1 {k i : ℕ} (h1 : tSeq k ≤ i) (h2 : i < tSeq k + hLen k) : dir i = true := by
  have h3 : i < tSeq (k + 1) := by
    have := hLen_le_vLen k
    simp only [tSeq, dSeq_succ] at *; omega
  simp only [dir, stage_eq h1 h3, h2, ↓reduceIte]

lemma dir_phase2 {k i : ℕ} (h1 : tSeq k + hLen k ≤ i) (h2 : i < tSeq k + hLen k + vLen k) :
    dir i = false := by
  have h1' : tSeq k ≤ i := by omega
  have h3 : i < tSeq (k + 1) := by
    have := hLen_le_vLen k
    simp only [tSeq, dSeq_succ] at *; omega
  have hnot : ¬ (i < tSeq k + hLen k) := by omega
  simp only [dir, stage_eq h1' h3, hnot, h2, ↓reduceIte]

lemma dir_phase3 {k i : ℕ} (h1 : tSeq k + hLen k + vLen k ≤ i) (h2 : i < tSeq (k + 1)) :
    dir i = true := by
  have h1' : tSeq k ≤ i := by omega
  have hnot1 : ¬ (i < tSeq k + hLen k) := by omega
  have hnot2 : ¬ (i < tSeq k + hLen k + vLen k) := by omega
  simp only [dir, stage_eq h1' h2, hnot1, hnot2, ↓reduceIte]

lemma γ_add_right {m len : ℕ} (hdir : ∀ i, m ≤ i → i < m + len → dir i = true) :
    γ (m + len) = γ m * mkG len 0 := by
  induction len with
  | zero => simp [mkG_zero]
  | succ len ih =>
    rw [← Nat.add_assoc, γ]
    rw [ih (fun i h1 h2 => hdir i h1 (by omega))]
    have hd : dir (m + len) = true := hdir (m + len) (by omega) (by omega)
    simp only [step, hd, ↓reduceIte, e₁, mul_assoc, mkG_mul, add_zero, Nat.cast_add, Nat.cast_one]

lemma γ_add_up {m len : ℕ} (hdir : ∀ i, m ≤ i → i < m + len → dir i = false) :
    γ (m + len) = γ m * mkG 0 len := by
  induction len with
  | zero => simp [mkG_zero]
  | succ len ih =>
    rw [← Nat.add_assoc, γ]
    rw [ih (fun i h1 h2 => hdir i h1 (by omega))]
    have hd : dir (m + len) = false := hdir (m + len) (by omega) (by omega)
    simp only [step, hd, Bool.false_eq_true, ↓reduceIte, e₂, mul_assoc, mkG_mul, zero_add,
      Nat.cast_add, Nat.cast_one]

lemma γ_tSeq (k : ℕ) : γ (tSeq k) = mkG (dSeq k) (dSeq k) := by
  induction k with
  | zero => simp [tSeq, dSeq, γ, mkG_zero]
  | succ k ih =>
    have hp1 : γ (tSeq k + hLen k) = mkG (aSeq k) (dSeq k) := by
      rw [γ_add_right (fun i h1 h2 => dir_phase1 h1 h2), ih, mkG_mul]
      simp [aSeq]
    have hp2 : γ (tSeq k + hLen k + vLen k) = mkG (aSeq k) (dSeq (k + 1)) := by
      rw [γ_add_up (fun i h1 h2 => dir_phase2 h1 h2), hp1, mkG_mul]
      simp [dSeq_succ]
    have hrem : tSeq (k + 1) = (tSeq k + hLen k + vLen k) + (vLen k - hLen k) := by
      have := hLen_le_vLen k
      simp only [tSeq, dSeq_succ]; omega
    rw [hrem, γ_add_right (fun i h1 h2 => dir_phase3 h1 (by omega)), hp2, mkG_mul]
    have hle := hLen_le_vLen k
    have h1 : (aSeq k : ℤ) + ((vLen k - hLen k : ℕ) : ℤ) = (dSeq (k + 1) : ℤ) := by
      simp only [aSeq, dSeq_succ]; omega
    rw [h1, add_zero]

lemma γ_phase1_end (k : ℕ) : γ (tSeq k + hLen k) = mkG (aSeq k) (dSeq k) := by
  rw [γ_add_right (fun i h1 h2 => dir_phase1 h1 h2), γ_tSeq k, mkG_mul]
  simp [aSeq]

lemma γ_phase2_end (k : ℕ) : γ (tSeq k + hLen k + vLen k) = mkG (aSeq k) (dSeq (k + 1)) := by
  rw [γ_add_up (fun i h1 h2 => dir_phase2 h1 h2), γ_phase1_end k, mkG_mul]
  simp [dSeq_succ]

lemma γ_nonneg_coords (n : ℕ) : ∃ a b : ℕ, γ n = mkG a b ∧ a + b = n := by
  induction n with
  | zero => exact ⟨0, 0, rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨a, b, hγ, hab⟩
    rw [γ, hγ]
    simp only [step]
    split_ifs
    · refine ⟨a + 1, b, ?_, by omega⟩
      simp [e₁, mkG_mul]
    · refine ⟨a, b + 1, ?_, by omega⟩
      simp [e₂, mkG_mul]

lemma γ_mono_coords {m n : ℕ} (h : m ≤ n) :
    Multiplicative.toAdd (γ m).1 ≤ Multiplicative.toAdd (γ n).1 ∧
    Multiplicative.toAdd (γ m).2 ≤ Multiplicative.toAdd (γ n).2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step n _ ih =>
    rw [γ]
    simp only [step]
    split_ifs
    · simp only [e₁, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd]; omega
    · simp only [e₂, Prod.fst_mul, Prod.snd_mul, toAdd_mul, mkG, toAdd_ofAdd]; omega

lemma γ_coord_sum (n : ℕ) :
    Multiplicative.toAdd (γ n).1 + Multiplicative.toAdd (γ n).2 = (n : ℤ) := by
  rcases γ_nonneg_coords n with ⟨a, b, hγ, hab⟩
  rw [hγ]; simp [mkG]; omega

lemma l1_le_word_length (x : G) (w : List G) (hw : ∀ s ∈ w, s ∈ S) :
    (Multiplicative.toAdd (x * w.prod).1 - Multiplicative.toAdd x.1).natAbs +
    (Multiplicative.toAdd (x * w.prod).2 - Multiplicative.toAdd x.2).natAbs ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons s ws ih =>
    simp only [List.prod_cons, ← mul_assoc, List.length_cons]
    have hs : s ∈ S := hw s (List.mem_cons_self)
    have ih' := ih (x * s) (fun u hu => hw u (List.mem_cons_of_mem s hu))
    have hstep : (Multiplicative.toAdd (x * s).1 - Multiplicative.toAdd x.1).natAbs +
                 (Multiplicative.toAdd (x * s).2 - Multiplicative.toAdd x.2).natAbs ≤ 1 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;>
        simp [e₁, e₁_inv, e₂, e₂_inv, mkG]
    omega

lemma exists_word_γ {m n : ℕ} (h : m ≤ n) :
    ∃ w : List G, w.length = n - m ∧ (∀ s ∈ w, s ∈ S) ∧ γ m * w.prod = γ n := by
  induction h with
  | refl => exact ⟨[], by simp, by simp, by simp⟩
  | @step n hmn ih =>
    have hmn' : m ≤ n := hmn
    rcases ih with ⟨w, hlen, hw, hprod⟩
    refine ⟨w ++ [step n], ?_, ?_, ?_⟩
    · simp [hlen]; omega
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with h1 | rfl
      · exact hw s h1
      · exact step_mem_S n
    · rw [List.prod_append, List.prod_singleton, ← mul_assoc, hprod, γ]

lemma exists_word_γ_rev {m n : ℕ} (h : m ≤ n) :
    ∃ w : List G, w.length = n - m ∧ (∀ s ∈ w, s ∈ S) ∧ γ n * w.prod = γ m := by
  rcases exists_word_γ h with ⟨w, hlen, hw, hprod⟩
  refine ⟨w.reverse.map Inv.inv, by simp [hlen], ?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨u, hu, rfl⟩
    exact hS_sym u (hw u (List.mem_reverse.mp hu))
  · have hinv : (w.reverse.map Inv.inv).prod = w.prod⁻¹ := by
      clear hlen hw hprod
      induction w with
      | nil => simp
      | cons a ws ihw =>
        rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ihw, List.prod_cons, mul_inv_rev]
    rw [hinv, ← hprod, mul_inv_cancel_right]

lemma hγ : IsGeodesicRay S γ := by
  refine ⟨rfl, fun m n => ?_⟩
  have hle : wordDist S (γ m) (γ n) ≤ Nat.dist m n := by
    apply Nat.sInf_le
    rcases le_total m n with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact exists_word_γ h
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact exists_word_γ_rev h
  have hge : Nat.dist m n ≤ wordDist S (γ m) (γ n) := by
    have hne : {k : ℕ | ∃ w : List G, w.length = k ∧ (∀ s ∈ w, s ∈ S) ∧ γ m * w.prod = γ n}.Nonempty := by
      rcases le_total m n with h | h
      · exact ⟨n - m, exists_word_γ h⟩
      · exact ⟨m - n, exists_word_γ_rev h⟩
    apply le_csInf hne
    rintro k ⟨w, rfl, hw, hprod⟩
    have hl1 := l1_le_word_length (γ m) w hw
    rw [hprod] at hl1
    rcases le_total m n with h | h
    · have hm := γ_mono_coords h
      have hs1 := γ_coord_sum m
      have hs2 := γ_coord_sum n
      rw [Nat.dist_eq_sub_of_le h]
      omega
    · have hm := γ_mono_coords h
      have hs1 := γ_coord_sum m
      have hs2 := γ_coord_sum n
      rw [Nat.dist_eq_sub_of_le_right h]
      omega
  omega

/-! ### Telescoping Martin kernel products -/

lemma greenFun_shift (x g : G) : greenFun S μ x (g * x) = greenFun S μ 1 g := by
  simp only [greenFun, inv_one, one_mul]
  have h : x⁻¹ * (g * x) = g := by
    rw [mul_comm g x, inv_mul_cancel_left]
  rw [h]

lemma martinKernel_step (i : ℕ) :
    martinKernel S μ (step i) (γ (i + 1)) = greenFun S μ 1 (γ i) / greenFun S μ 1 (γ (i + 1)) := by
  simp only [martinKernel, γ, greenFun_shift]

lemma greenFun_γ_pos (i : ℕ) : 0 < greenFun S μ 1 (γ i) := by
  rcases γ_nonneg_coords i with ⟨a, b, hγ, _⟩
  rw [hγ]
  exact greenFun_pos a b

lemma prod_martinKernel_Ico {m n : ℕ} (h : m ≤ n) :
    ∏ i ∈ Finset.Ico m n, martinKernel S μ (step i) (γ (i + 1)) =
    greenFun S μ 1 (γ m) / greenFun S μ 1 (γ n) := by
  induction h with
  | refl =>
    simp [div_self (ne_of_gt (greenFun_γ_pos m))]
  | @step n hmn ih =>
    rw [Finset.prod_Ico_succ_top hmn, ih, martinKernel_step n]
    have hpos : greenFun S μ 1 (γ n) ≠ 0 := ne_of_gt (greenFun_γ_pos n)
    field_simp [hpos]

/-! ### Quantitative ratio bounds -/

lemma pow_40_39_1000 : (59049 : ℝ) ≤ (40 / 39 : ℝ) ^ 1000 := by
  have h1 : (3 : ℝ) ≤ (40 / 39 : ℝ) ^ 100 := by
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 39) 100
    have h40 : (1 : ℝ) + 1 / 39 = 40 / 39 := by norm_num
    rw [h40] at hbern
    linarith
  have h2 : (3 : ℝ) ^ 10 ≤ ((40 / 39 : ℝ) ^ 100) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) h1 10
  rw [← pow_mul] at h2
  norm_num at h2 ⊢
  exact h2

lemma ratio_phase1 (k : ℕ) :
    (13 / 10 : ℝ) ^ hLen k ≤ greenFun S μ 1 (γ (tSeq k)) / greenFun S μ 1 (γ (tSeq k + hLen k)) := by
  rw [γ_tSeq k, γ_phase1_end k]
  rw [le_div_iff₀ (greenFun_pos (aSeq k) (dSeq k))]
  have hlo : (9 / 20 : ℝ) ^ (dSeq k + dSeq k) ≤ greenFun S μ 1 (mkG (dSeq k) (dSeq k)) :=
    greenFun_ge_pow (dSeq k) (dSeq k)
  have hhi : greenFun S μ 1 (mkG (aSeq k) (dSeq k)) ≤
      16 * (3 / 4 : ℝ) ^ (aSeq k) * (3 : ℝ) ^ (dSeq k) :=
    greenFun_le_horiz (aSeq k) (dSeq k)
  have hpow : (16 : ℝ) * (100 / 9 : ℝ) ^ dSeq k ≤ (40 / 39 : ℝ) ^ hLen k := by
    calc (16 : ℝ) * (100 / 9 : ℝ) ^ dSeq k
        ≤ (59049 : ℝ) * (59049 : ℝ) ^ dSeq k := by
          apply mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by positivity) (by norm_num)
      _ = (59049 : ℝ) ^ (dSeq k + 1) := by rw [pow_succ']
      _ ≤ ((40 / 39 : ℝ) ^ 1000) ^ (dSeq k + 1) :=
          pow_le_pow_left₀ (by norm_num) pow_40_39_1000 _
      _ = (40 / 39 : ℝ) ^ hLen k := by rw [← pow_mul]; rfl
  have hkey : (13 / 10 : ℝ) ^ hLen k * (16 * (3 / 4 : ℝ) ^ (aSeq k) * (3 : ℝ) ^ (dSeq k)) ≤
      (9 / 20 : ℝ) ^ (dSeq k + dSeq k) := by
    have ha : aSeq k = dSeq k + hLen k := rfl
    rw [ha, pow_add]
    have hmul := mul_le_mul_of_nonneg_right hpow
      (by positivity : (0 : ℝ) ≤ (9 / 100 : ℝ) ^ dSeq k * (39 / 40 : ℝ) ^ hLen k)
    have hsimp1 : (16 * (100 / 9 : ℝ) ^ dSeq k) * ((9 / 100 : ℝ) ^ dSeq k * (39 / 40 : ℝ) ^ hLen k) =
        16 * (39 / 40 : ℝ) ^ hLen k := by
      rw [show (16 * (100 / 9 : ℝ) ^ dSeq k) * ((9 / 100 : ℝ) ^ dSeq k * (39 / 40 : ℝ) ^ hLen k) =
          16 * (((100 / 9 : ℝ) * (9 / 100)) ^ dSeq k) * (39 / 40 : ℝ) ^ hLen k by
            rw [mul_pow]; ring]
      norm_num
    have hsimp2 : (40 / 39 : ℝ) ^ hLen k * ((9 / 100 : ℝ) ^ dSeq k * (39 / 40 : ℝ) ^ hLen k) =
        (9 / 100 : ℝ) ^ dSeq k := by
      rw [show (40 / 39 : ℝ) ^ hLen k * ((9 / 100 : ℝ) ^ dSeq k * (39 / 40 : ℝ) ^ hLen k) =
          (9 / 100 : ℝ) ^ dSeq k * (((40 / 39 : ℝ) * (39 / 40)) ^ hLen k) by
            rw [mul_pow]; ring]
      norm_num
    rw [hsimp1, hsimp2] at hmul
    have hlhs : (13 / 10 : ℝ) ^ hLen k * (16 * ((3 / 4 : ℝ) ^ dSeq k * (3 / 4 : ℝ) ^ hLen k) * (3 : ℝ) ^ dSeq k) =
        (9 / 4 : ℝ) ^ dSeq k * (16 * (39 / 40 : ℝ) ^ hLen k) := by
      have h39 : (13 / 10 : ℝ) * (3 / 4) = 39 / 40 := by norm_num
      have h94 : (3 / 4 : ℝ) * 3 = 9 / 4 := by norm_num
      rw [← h39, ← h94, mul_pow, mul_pow]
      ring
    have hrhs : (9 / 20 : ℝ) ^ (dSeq k + dSeq k) = (9 / 4 : ℝ) ^ dSeq k * (9 / 100 : ℝ) ^ dSeq k := by
      rw [← mul_pow, pow_add, ← mul_pow]
      norm_num
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  calc (13 / 10 : ℝ) ^ hLen k * greenFun S μ 1 (mkG (aSeq k) (dSeq k))
      ≤ (13 / 10 : ℝ) ^ hLen k * (16 * (3 / 4 : ℝ) ^ (aSeq k) * (3 : ℝ) ^ (dSeq k)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
    _ ≤ (9 / 20 : ℝ) ^ (dSeq k + dSeq k) := hkey
    _ ≤ greenFun S μ 1 (mkG (dSeq k) (dSeq k)) := hlo

lemma ratio_phase2 (k : ℕ) :
    (13 / 10 : ℝ) ^ vLen k ≤
    greenFun S μ 1 (γ (tSeq k + hLen k)) / greenFun S μ 1 (γ (tSeq k + hLen k + vLen k)) := by
  rw [γ_phase1_end k, γ_phase2_end k]
  rw [le_div_iff₀ (greenFun_pos (aSeq k) (dSeq (k + 1)))]
  have hlo : (9 / 20 : ℝ) ^ (aSeq k + aSeq k) ≤ greenFun S μ 1 (mkG (aSeq k) (dSeq k)) := by
    have h1 := greenFun_ge_pow (aSeq k) (dSeq k)
    have hle : aSeq k + dSeq k ≤ aSeq k + aSeq k := by simp only [aSeq]; omega
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) h1
  have hhi : greenFun S μ 1 (mkG (aSeq k) (dSeq (k + 1))) ≤
      16 * (3 : ℝ) ^ (aSeq k) * (3 / 4 : ℝ) ^ (vLen k) := by
    have h1 := greenFun_le_vert (aSeq k) (dSeq (k + 1))
    have hle : vLen k ≤ dSeq (k + 1) := by rw [dSeq_succ]; omega
    have h2 : (3 / 4 : ℝ) ^ (dSeq (k + 1)) ≤ (3 / 4 : ℝ) ^ (vLen k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    calc greenFun S μ 1 (mkG (aSeq k) (dSeq (k + 1)))
        ≤ 16 * (3 : ℝ) ^ (aSeq k) * (3 / 4 : ℝ) ^ (dSeq (k + 1)) := h1
      _ ≤ 16 * (3 : ℝ) ^ (aSeq k) * (3 / 4 : ℝ) ^ (vLen k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpow : (16 : ℝ) * (400 / 27 : ℝ) ^ aSeq k ≤ (40 / 39 : ℝ) ^ vLen k := by
    calc (16 : ℝ) * (400 / 27 : ℝ) ^ aSeq k
        ≤ (59049 : ℝ) * (59049 : ℝ) ^ aSeq k := by
          apply mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by positivity) (by norm_num)
      _ = (59049 : ℝ) ^ (aSeq k + 1) := by rw [pow_succ']
      _ ≤ ((40 / 39 : ℝ) ^ 1000) ^ (aSeq k + 1) :=
          pow_le_pow_left₀ (by norm_num) pow_40_39_1000 _
      _ = (40 / 39 : ℝ) ^ vLen k := by rw [← pow_mul]; rfl
  have hkey : (13 / 10 : ℝ) ^ vLen k * (16 * (3 : ℝ) ^ (aSeq k) * (3 / 4 : ℝ) ^ (vLen k)) ≤
      (9 / 20 : ℝ) ^ (aSeq k + aSeq k) := by
    have hmul := mul_le_mul_of_nonneg_right hpow
      (by positivity : (0 : ℝ) ≤ (27 / 400 : ℝ) ^ aSeq k * (39 / 40 : ℝ) ^ vLen k)
    have hsimp1 : (16 * (400 / 27 : ℝ) ^ aSeq k) * ((27 / 400 : ℝ) ^ aSeq k * (39 / 40 : ℝ) ^ vLen k) =
        16 * (39 / 40 : ℝ) ^ vLen k := by
      rw [show (16 * (400 / 27 : ℝ) ^ aSeq k) * ((27 / 400 : ℝ) ^ aSeq k * (39 / 40 : ℝ) ^ vLen k) =
          16 * (((400 / 27 : ℝ) * (27 / 400)) ^ aSeq k) * (39 / 40 : ℝ) ^ vLen k by
            rw [mul_pow]; ring]
      norm_num
    have hsimp2 : (40 / 39 : ℝ) ^ vLen k * ((27 / 400 : ℝ) ^ aSeq k * (39 / 40 : ℝ) ^ vLen k) =
        (27 / 400 : ℝ) ^ aSeq k := by
      rw [show (40 / 39 : ℝ) ^ vLen k * ((27 / 400 : ℝ) ^ aSeq k * (39 / 40 : ℝ) ^ vLen k) =
          (27 / 400 : ℝ) ^ aSeq k * (((40 / 39 : ℝ) * (39 / 40)) ^ vLen k) by
            rw [mul_pow]; ring]
      norm_num
    rw [hsimp1, hsimp2] at hmul
    have hlhs : (13 / 10 : ℝ) ^ vLen k * (16 * (3 : ℝ) ^ (aSeq k) * (3 / 4 : ℝ) ^ (vLen k)) =
        (3 : ℝ) ^ aSeq k * (16 * (39 / 40 : ℝ) ^ vLen k) := by
      have h39 : (13 / 10 : ℝ) * (3 / 4) = 39 / 40 := by norm_num
      rw [← h39, mul_pow]; ring
    have hrhs : (9 / 20 : ℝ) ^ (aSeq k + aSeq k) = (3 : ℝ) ^ aSeq k * (27 / 400 : ℝ) ^ aSeq k := by
      rw [← mul_pow, pow_add, ← mul_pow]; norm_num
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  calc (13 / 10 : ℝ) ^ vLen k * greenFun S μ 1 (mkG (aSeq k) (dSeq (k + 1)))
      ≤ (13 / 10 : ℝ) ^ vLen k * (16 * (3 : ℝ) ^ (aSeq k) * (3 / 4 : ℝ) ^ (vLen k)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
    _ ≤ (9 / 20 : ℝ) ^ (aSeq k + aSeq k) := hkey
    _ ≤ greenFun S μ 1 (mkG (aSeq k) (dSeq k)) := hlo

/-! ### Exponential beats linear -/

lemma quad_le_pow (m : ℕ) :
    (m : ℝ) * ((m : ℝ) - 1) / 2 * (17 / 64 : ℝ) ^ 2 ≤ (81 / 64 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hbern : (1 : ℝ) + (m : ℝ) * (17 / 64) ≤ (81 / 64 : ℝ) ^ m := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 17 / 64) m
      have h81 : (1 : ℝ) + 17 / 64 = 81 / 64 := by norm_num
      rw [h81] at h
      exact h
    have hstep : (81 / 64 : ℝ) ^ (m + 1) = (81 / 64 : ℝ) ^ m + (17 / 64) * (81 / 64 : ℝ) ^ m := by
      rw [pow_succ]; ring
    rw [hstep]
    push_cast
    nlinarith

end OMA.P_mo_506960

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506960.main) := by
  intro hmain
  open OMA.P_mo_506960 in
  have hconv := hmain G S hS_one hS_sym hS_gen μ hμ_pos hμ_supp hμ_sum h_trans γ hγ
  rcases hconv e₁ with ⟨L₁, hL₁⟩
  rcases hconv e₂ with ⟨L₂, hL₂⟩
  have hL₁_ge : (13 / 10 : ℝ) ≤ L₁ := by
    by_contra hlt
    push_neg at hlt
    have hev := hL₁.eventually (gt_mem_nhds hlt)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    have hprod_lt : ∏ i ∈ Finset.Ico (tSeq N) (tSeq N + hLen N),
        martinKernel S μ (step i) (γ (i + 1)) < (13 / 10 : ℝ) ^ hLen N := by
      have hne : (Finset.Ico (tSeq N) (tSeq N + hLen N)).Nonempty :=
        Finset.nonempty_Ico.mpr (by have := hLen_pos N; omega)
      calc ∏ i ∈ Finset.Ico (tSeq N) (tSeq N + hLen N), martinKernel S μ (step i) (γ (i + 1))
          < ∏ _i ∈ Finset.Ico (tSeq N) (tSeq N + hLen N), (13 / 10 : ℝ) := by
            apply Finset.prod_lt_prod_of_nonempty
            · intro i hi
              rw [Finset.mem_Ico] at hi
              rw [martinKernel_step i]
              exact div_pos (greenFun_γ_pos i) (greenFun_γ_pos (i + 1))
            · intro i hi
              rw [Finset.mem_Ico] at hi
              have hd : dir i = true := dir_phase1 hi.1 hi.2
              simp only [step, hd, ↓reduceIte]
              exact hN (i + 1) (by have := le_tSeq N; omega)
            · exact hne
        _ = (13 / 10 : ℝ) ^ hLen N := by simp [div_pow]
    rw [prod_martinKernel_Ico (Nat.le_add_right _ _)] at hprod_lt
    linarith [ratio_phase1 N]
  have hL₂_ge : (13 / 10 : ℝ) ≤ L₂ := by
    by_contra hlt
    push_neg at hlt
    have hev := hL₂.eventually (gt_mem_nhds hlt)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    have hprod_lt : ∏ i ∈ Finset.Ico (tSeq N + hLen N) (tSeq N + hLen N + vLen N),
        martinKernel S μ (step i) (γ (i + 1)) < (13 / 10 : ℝ) ^ vLen N := by
      have hne : (Finset.Ico (tSeq N + hLen N) (tSeq N + hLen N + vLen N)).Nonempty :=
        Finset.nonempty_Ico.mpr (by have := vLen_pos N; omega)
      calc ∏ i ∈ Finset.Ico (tSeq N + hLen N) (tSeq N + hLen N + vLen N),
            martinKernel S μ (step i) (γ (i + 1))
          < ∏ _i ∈ Finset.Ico (tSeq N + hLen N) (tSeq N + hLen N + vLen N), (13 / 10 : ℝ) := by
            apply Finset.prod_lt_prod_of_nonempty
            · intro i hi
              rw [Finset.mem_Ico] at hi
              rw [martinKernel_step i]
              exact div_pos (greenFun_γ_pos i) (greenFun_γ_pos (i + 1))
            · intro i hi
              rw [Finset.mem_Ico] at hi
              have hd : dir i = false := dir_phase2 hi.1 hi.2
              simp only [step, hd, Bool.false_eq_true, ↓reduceIte]
              exact hN (i + 1) (by have := le_tSeq N; omega)
            · exact hne
        _ = (13 / 10 : ℝ) ^ vLen N := by simp [div_pow]
    rw [prod_martinKernel_Ico (Nat.le_add_right _ _)] at hprod_lt
    linarith [ratio_phase2 N]
  have hev1 := hL₁.eventually (lt_mem_nhds (by linarith : (5 / 4 : ℝ) < L₁))
  have hev2 := hL₂.eventually (lt_mem_nhds (by linarith : (5 / 4 : ℝ) < L₂))
  rw [Filter.eventually_atTop] at hev1 hev2
  rcases hev1 with ⟨N₁, hN₁⟩
  rcases hev2 with ⟨N₂, hN₂⟩
  set K₀ := max N₁ N₂
  set C : ℝ := greenFun S μ 1 (γ (tSeq K₀)) * (25 / 16 : ℝ) ^ dSeq K₀
  have hbound : ∀ k : ℕ, K₀ ≤ k → (81 / 64 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1) ≤ C := by
    intro k hk
    have ht : tSeq K₀ ≤ tSeq k := tSeq_strictMono.monotone hk
    have hprod_ge : (5 / 4 : ℝ) ^ (tSeq k - tSeq K₀) ≤
        ∏ i ∈ Finset.Ico (tSeq K₀) (tSeq k), martinKernel S μ (step i) (γ (i + 1)) := by
      calc (5 / 4 : ℝ) ^ (tSeq k - tSeq K₀)
          = ∏ _i ∈ Finset.Ico (tSeq K₀) (tSeq k), (5 / 4 : ℝ) := by simp [div_pow]
        _ ≤ ∏ i ∈ Finset.Ico (tSeq K₀) (tSeq k), martinKernel S μ (step i) (γ (i + 1)) := by
            apply Finset.prod_le_prod (fun _ _ => by norm_num)
            intro i hi
            rw [Finset.mem_Ico] at hi
            have hiN₁ : N₁ ≤ i + 1 := by have := le_tSeq K₀; omega
            have hiN₂ : N₂ ≤ i + 1 := by have := le_tSeq K₀; omega
            simp only [step]
            split_ifs
            · exact le_of_lt (hN₁ (i + 1) hiN₁)
            · exact le_of_lt (hN₂ (i + 1) hiN₂)
    rw [prod_martinKernel_Ico ht] at hprod_ge
    rw [le_div_iff₀ (greenFun_γ_pos (tSeq k))] at hprod_ge
    have h25 : (5 / 4 : ℝ) ^ (tSeq k - tSeq K₀) = (25 / 16 : ℝ) ^ (dSeq k - dSeq K₀) := by
      have hd : tSeq k - tSeq K₀ = 2 * (dSeq k - dSeq K₀) := by
        simp only [tSeq]; omega
      rw [hd, pow_mul]; norm_num
    rw [h25] at hprod_ge
    have hdiag : (81 / 100 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1) ≤ greenFun S μ 1 (γ (tSeq k)) := by
      rw [γ_tSeq k]; exact greenFun_diag_ge (dSeq k)
    have hmul1 : (25 / 16 : ℝ) ^ (dSeq k - dSeq K₀) *
        ((81 / 100 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1)) ≤ greenFun S μ 1 (γ (tSeq K₀)) :=
      le_trans (mul_le_mul_of_nonneg_left hdiag (by positivity)) hprod_ge
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : (0 : ℝ) ≤ (25 / 16 : ℝ) ^ dSeq K₀)
    have hcomb : (25 / 16 : ℝ) ^ (dSeq k - dSeq K₀) *
        ((81 / 100 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1)) * (25 / 16 : ℝ) ^ dSeq K₀ =
        (81 / 64 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1) := by
      have hdk : dSeq K₀ ≤ dSeq k := dSeq_strictMono.monotone hk
      have hpow : (25 / 16 : ℝ) ^ (dSeq k - dSeq K₀) * (25 / 16 : ℝ) ^ dSeq K₀ =
          (25 / 16 : ℝ) ^ dSeq k := by
        rw [← pow_add, Nat.sub_add_cancel hdk]
      have h81 : (25 / 16 : ℝ) ^ dSeq k * (81 / 100 : ℝ) ^ dSeq k = (81 / 64 : ℝ) ^ dSeq k := by
        rw [← mul_pow]; norm_num
      calc (25 / 16 : ℝ) ^ (dSeq k - dSeq K₀) *
            ((81 / 100 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1)) * (25 / 16 : ℝ) ^ dSeq K₀
          = ((25 / 16 : ℝ) ^ (dSeq k - dSeq K₀) * (25 / 16 : ℝ) ^ dSeq K₀) *
            (81 / 100 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1) := by ring
        _ = (81 / 64 : ℝ) ^ dSeq k / (2 * (dSeq k : ℝ) + 1) := by rw [hpow, h81]
    rw [hcomb] at hmul2
    exact hmul2
  obtain ⟨M, hM⟩ := exists_nat_gt (max (0 : ℝ) (100 * C + 10))
  set k := max K₀ (max M 10)
  have hbk := hbound k (le_max_left _ _)
  have hpos : (0 : ℝ) < 2 * (dSeq k : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos] at hbk
  have hquad := quad_le_pow (dSeq k)
  have hdk_ge : (100 * C + 10 : ℝ) < (dSeq k : ℝ) := by
    have h1 : M ≤ dSeq k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_dSeq k)
    have h2 : (M : ℝ) ≤ (dSeq k : ℝ) := by exact_mod_cast h1
    linarith [le_max_right (0 : ℝ) (100 * C + 10)]
  have hdk_10 : (10 : ℝ) ≤ (dSeq k : ℝ) := by
    have h1 : 10 ≤ dSeq k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_dSeq k)
    exact_mod_cast h1
  have hC_pos : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (le_of_lt (greenFun_γ_pos (tSeq K₀))) (by positivity)
  nlinarith
