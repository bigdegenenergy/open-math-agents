import OMAStatements.S_mo_440243

open OMA.S_mo_440243

namespace OMA.P_mo_440243

open Matrix TopologicalSpace CategoryTheory AlgebraicTopology unitInterval

section Lattice

noncomputable def matOfCoords (c1 c2 c3 c4 : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a : ℝ := c1 + (c3 : ℝ) / 2
  let b : ℝ := c2 + (c4 : ℝ) / 2
  let c : ℝ := (c3 : ℝ) / 2
  let d : ℝ := ((c3 : ℝ) + (c4 : ℝ)) / 2
  !![a + b * Real.sqrt 2, Real.sqrt 3 * (c + d * Real.sqrt 2);
     Real.sqrt 3 * (c - d * Real.sqrt 2), a - b * Real.sqrt 2]

lemma det_matOfCoords (c1 c2 c3 c4 : ℤ)
    (h : (2 * c1 + c3) ^ 2 - 2 * (2 * c2 + c4) ^ 2 - 3 * c3 ^ 2 + 6 * (c3 + c4) ^ 2 = 4) :
    (matOfCoords c1 c2 c3 c4).det = 1 := by
  unfold matOfCoords
  rw [Matrix.det_fin_two_of]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR : ((2 * (c1 : ℝ) + c3) ^ 2 - 2 * (2 * (c2 : ℝ) + c4) ^ 2 - 3 * (c3 : ℝ) ^ 2 +
      6 * ((c3 : ℝ) + c4) ^ 2) = 4 := by exact_mod_cast h
  have expand :
      ((c1 : ℝ) + (c3 : ℝ) / 2 + ((c2 : ℝ) + (c4 : ℝ) / 2) * Real.sqrt 2) *
          ((c1 : ℝ) + (c3 : ℝ) / 2 - ((c2 : ℝ) + (c4 : ℝ) / 2) * Real.sqrt 2) -
        Real.sqrt 3 * ((c3 : ℝ) / 2 + ((c3 : ℝ) + c4) / 2 * Real.sqrt 2) *
          (Real.sqrt 3 * ((c3 : ℝ) / 2 - ((c3 : ℝ) + c4) / 2 * Real.sqrt 2)) =
        (((2 * (c1 : ℝ) + c3) ^ 2 - (2 * (c2 : ℝ) + c4) ^ 2 * Real.sqrt 2 ^ 2 -
          (c3 : ℝ) ^ 2 * Real.sqrt 3 ^ 2 +
          ((c3 : ℝ) + c4) ^ 2 * Real.sqrt 3 ^ 2 * Real.sqrt 2 ^ 2)) / 4 := by ring
  rw [expand, h2, h3]
  linarith

noncomputable def slOfCoords (c1 c2 c3 c4 : ℤ)
    (h : (2 * c1 + c3) ^ 2 - 2 * (2 * c2 + c4) ^ 2 - 3 * c3 ^ 2 + 6 * (c3 + c4) ^ 2 = 4) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨matOfCoords c1 c2 c3 c4, det_matOfCoords c1 c2 c3 c4 h⟩

noncomputable def a1 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  slOfCoords 0 0 0 1 (by norm_num)

noncomputable def a2 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  slOfCoords 0 1 0 (-1) (by norm_num)

noncomputable def b1 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  slOfCoords 0 0 1 0 (by norm_num)

noncomputable def b2 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  slOfCoords 0 1 1 (-2) (by norm_num)

noncomputable def Gamma : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  Subgroup.closure {a1, a2, b1, b2}

def inOmax (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ c1 c2 c3 c4 : ℤ, M = matOfCoords c1 c2 c3 c4

lemma one_inOmax : inOmax (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨1, 0, 0, 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matOfCoords]

lemma mul_matOfCoords (x1 x2 x3 x4 y1 y2 y3 y4 : ℤ) :
    matOfCoords x1 x2 x3 x4 * matOfCoords y1 y2 y3 y4 =
      matOfCoords
        (x1 * y1 + 2 * x2 * y2 - x2 * y3 + x3 * y2 - x3 * y3 - x3 * y4 + 2 * x4 * y2 - 2 * x4 * y3 - x4 * y4)
        (x1 * y2 + x2 * y1 + x2 * y3 + x2 * y4 - x3 * y4 - x4 * y2 + x4 * y3)
        (x1 * y3 + 2 * x2 * y3 + 2 * x2 * y4 + x3 * y1 - 2 * x3 * y2 + x3 * y3 - x3 * y4 - 2 * x4 * y2 + x4 * y3)
        (x1 * y4 - x2 * y3 - 2 * x2 * y4 + x3 * y2 + x3 * y4 + x4 * y1 + 2 * x4 * y2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, matOfCoords, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      ring_nf
      simp only [h2, h3]
      ring

lemma mul_inOmax {M N : Matrix (Fin 2) (Fin 2) ℝ} (hM : inOmax M) (hN : inOmax N) :
    inOmax (M * N) := by
  rcases hM with ⟨x1, x2, x3, x4, rfl⟩
  rcases hN with ⟨y1, y2, y3, y4, rfl⟩
  exact ⟨_, _, _, _, mul_matOfCoords x1 x2 x3 x4 y1 y2 y3 y4⟩

lemma inv_inOmax {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hg : inOmax g.1) :
    inOmax (g⁻¹).1 := by
  rcases hg with ⟨c1, c2, c3, c4, h⟩
  refine ⟨c1 + c3, -c2, -c3, -c4, ?_⟩
  have hinv : (g⁻¹).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  rw [hinv, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matOfCoords, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add, Int.cast_neg] <;> ring

lemma gamma_mem_inOmax {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hg : g ∈ Gamma) :
    inOmax g.1 := by
  refine Subgroup.closure_induction (p := fun x _ => inOmax x.1) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, 1, rfl⟩
    · exact ⟨0, 1, 0, -1, rfl⟩
    · exact ⟨0, 0, 1, 0, rfl⟩
    · exact ⟨0, 1, 1, -2, rfl⟩
  · simpa using one_inOmax
  · intro x y _ _ hx hy
    simpa using mul_inOmax hx hy
  · intro x _ hx
    exact inv_inOmax hx

noncomputable def coordsOfMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  ![(M 0 0 + M 1 1) / 2 - (M 0 1 + M 1 0) / (2 * Real.sqrt 3),
    (M 0 0 - M 1 1) / (2 * Real.sqrt 2) -
      ((M 0 1 - M 1 0) / (2 * Real.sqrt 2 * Real.sqrt 3) - (M 0 1 + M 1 0) / (2 * Real.sqrt 3)),
    (M 0 1 + M 1 0) / Real.sqrt 3,
    (M 0 1 - M 1 0) / (Real.sqrt 2 * Real.sqrt 3) - (M 0 1 + M 1 0) / Real.sqrt 3]

lemma continuous_coordsOfMat : Continuous coordsOfMat := by
  unfold coordsOfMat
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

lemma coordsOfMat_matOfCoords (c1 c2 c3 c4 : ℤ) :
    coordsOfMat (matOfCoords c1 c2 c3 c4) = fun i => (![c1, c2, c3, c4] i : ℝ) := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [coordsOfMat, matOfCoords] <;> field_simp <;> ring

lemma discreteTopology_Gamma : DiscreteTopology Gamma := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rcases gamma_mem_inOmax x.2 with ⟨c1, c2, c3, c4, hx⟩
  let cx : Fin 4 → ℤ := ![c1, c2, c3, c4]
  let f : Gamma → Fin 4 → ℝ := fun y => coordsOfMat y.1.1
  have hf : Continuous f :=
    continuous_coordsOfMat.comp (continuous_subtype_val.comp continuous_subtype_val)
  let U : Set (Fin 4 → ℝ) := Set.pi Set.univ fun i => Metric.ball ((cx i : ℝ)) (1 / 2)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => Metric.isOpen_ball
  have hpre : f ⁻¹' U = {x} := by
    ext y
    simp only [Set.mem_preimage, U, Set.mem_pi, Set.mem_univ, forall_true_left,
      Metric.mem_ball, Real.dist_eq, Set.mem_singleton_iff]
    constructor
    · intro hy
      rcases gamma_mem_inOmax y.2 with ⟨d1, d2, d3, d4, hyeq⟩
      have hcy : f y = fun i => (![d1, d2, d3, d4] i : ℝ) := by
        dsimp [f]; rw [hyeq, coordsOfMat_matOfCoords]
      have h_eq : (d1, d2, d3, d4) = (c1, c2, c3, c4) := by
        have step : ∀ i : Fin 4, (![d1, d2, d3, d4] i : ℤ) = cx i := by
          intro i
          have hi := hy i
          rw [hcy] at hi
          have hsub : |((![d1, d2, d3, d4] i - cx i : ℤ) : ℝ)| < 1 / 2 := by
            simpa [Int.cast_sub] using hi
          have hzero : (![d1, d2, d3, d4] i - cx i : ℤ) = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ |((![d1, d2, d3, d4] i - cx i : ℤ) : ℝ)| := by
              exact_mod_cast Int.one_le_abs hne
            linarith
          exact sub_eq_zero.mp hzero
        have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3
        dsimp [cx] at s0 s1 s2 s3
        simp [s0, s1, s2, s3]
      rcases Prod.mk.inj h_eq with ⟨rfl, h234⟩
      rcases Prod.mk.inj h234 with ⟨rfl, h34⟩
      rcases Prod.mk.inj h34 with ⟨rfl, rfl⟩
      apply Subtype.ext
      apply Subtype.ext
      rw [hyeq, hx]
    · rintro rfl i
      have hcx : f y i = (cx i : ℝ) := by
        dsimp [f]; rw [hx, coordsOfMat_matOfCoords]
      rw [hcx, sub_self, abs_zero]
      norm_num
  rw [← hpre]
  exact hU_open.preimage hf

def frobSq (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2

lemma frobSq_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobSq M := by
  unfold frobSq; positivity

lemma frobSq_inv_sl (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    frobSq (M⁻¹).1 = frobSq M.1 := by
  have hinv : (M⁻¹).1 = !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
  rw [hinv]
  simp only [frobSq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma frobSq_mul_decomp (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1) :
    ∃ l1 l2 x y : ℝ,
      x ^ 2 + y ^ 2 = 1 ∧ 1 ≤ l1 ∧ 0 < l2 ∧ l2 ≤ 1 ∧ l1 + l2 = frobSq M ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
        frobSq (S * M) =
          l1 * ((S 0 0 * x + S 0 1 * y) ^ 2 + (S 1 0 * x + S 1 1 * y) ^ 2) +
          l2 * ((S 0 0 * (-y) + S 0 1 * x) ^ 2 + (S 1 0 * (-y) + S 1 1 * x) ^ 2) := by
  set p := M 0 0 ^ 2 + M 0 1 ^ 2
  set q := M 0 0 * M 1 0 + M 0 1 * M 1 1
  set r := M 1 0 ^ 2 + M 1 1 ^ 2
  have hpr : p * r - q ^ 2 = 1 := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact hdet
    dsimp [p, q, r]
    nlinarith
  have hp_pos : 0 < p := by
    by_contra hp0
    have h0 : p = 0 := le_antisymm (not_lt.mp hp0) (by positivity)
    rw [h0] at hpr
    nlinarith [sq_nonneg q]
  have hr_pos : 0 < r := by
    by_contra hr0
    have h0 : r = 0 := le_antisymm (not_lt.mp hr0) (by positivity)
    rw [h0] at hpr
    nlinarith [sq_nonneg q]
  have hfrob : p + r = frobSq M := by simp [p, r, frobSq]; ring
  have hdecomp : ∀ l1 l2 x y : ℝ,
      x ^ 2 + y ^ 2 = 1 →
      p = l1 * x ^ 2 + l2 * y ^ 2 →
      q = (l1 - l2) * x * y →
      r = l1 * y ^ 2 + l2 * x ^ 2 →
      ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
      frobSq (S * M) =
        l1 * ((S 0 0 * x + S 0 1 * y) ^ 2 + (S 1 0 * x + S 1 1 * y) ^ 2) +
        l2 * ((S 0 0 * (-y) + S 0 1 * x) ^ 2 + (S 1 0 * (-y) + S 1 1 * x) ^ 2) := by
    intro l1 l2 x y hxy hp_eq hq_eq hr_eq S
    have step :
        frobSq (S * M) =
          S 0 0 ^ 2 * p + 2 * S 0 0 * S 0 1 * q + S 0 1 ^ 2 * r +
          (S 1 0 ^ 2 * p + 2 * S 1 0 * S 1 1 * q + S 1 1 ^ 2 * r) := by
      simp only [frobSq, Matrix.mul_apply, Fin.sum_univ_two, p, q, r]
      ring
    rw [step, hp_eq, hq_eq, hr_eq]
    ring
  by_cases hq : q = 0
  · have hpr1 : p * r = 1 := by rw [hq] at hpr; linarith
    by_cases hge : r ≤ p
    · refine ⟨p, r, 1, 0, by norm_num, ?_, hr_pos, ?_, hfrob,
        hdecomp p r 1 0 (by norm_num) (by ring) (by rw [hq]; ring) (by ring)⟩
      · nlinarith
      · nlinarith
    · refine ⟨r, p, 0, 1, by norm_num, ?_, hp_pos, ?_, by rw [add_comm, hfrob],
        hdecomp r p 0 1 (by norm_num) (by ring) (by rw [hq]; ring) (by ring)⟩
      · nlinarith
      · nlinarith
  · set Δ := (p - r) ^ 2 + 4 * q ^ 2
    have hΔ_pos : 0 < Δ := by positivity
    set d := Real.sqrt Δ
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ_pos
    have hd2 : d ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    set l1 := (p + r + d) / 2
    set l2 := (p + r - d) / 2
    have hl_sum : l1 + l2 = p + r := by ring
    have hl_diff : l1 - l2 = d := by ring
    have hl_prod : l1 * l2 = 1 := by
      have : l1 * l2 = ((p + r) ^ 2 - d ^ 2) / 4 := by ring
      rw [this, hd2]
      dsimp [Δ]
      linarith
    have hl1_gt_hl2 : l2 < l1 := by linarith
    have hl2_pos : 0 < l2 := by
      by_contra hle
      have hle' : l2 ≤ 0 := not_lt.mp hle
      have hl1_pos : 0 < l1 := by linarith
      nlinarith
    have hl1_ge : 1 ≤ l1 := by nlinarith
    have hl2_le : l2 ≤ 1 := by nlinarith
    have hq_sq : q ^ 2 = (l1 - p) * (p - l2) := by
      have : (l1 - p) * (p - l2) = ((d - (p - r)) * (d + (p - r))) / 4 := by
        dsimp [l1, l2]; ring
      rw [this]
      have h4 : (d - (p - r)) * (d + (p - r)) = d ^ 2 - (p - r) ^ 2 := by ring
      rw [h4, hd2]
      dsimp [Δ]; ring
    have hlp_pos : 0 < l1 - p := by
      have hq2 : 0 < q ^ 2 := sq_pos_iff.mpr hq
      have hlt : (p - r) ^ 2 < d ^ 2 := by rw [hd2]; dsimp [Δ]; linarith
      have hd_gt : p - r < d := by nlinarith
      dsimp [l1]; linarith
    set u := q
    set v := l1 - p
    have huv_pos : 0 < u ^ 2 + v ^ 2 := by positivity
    set N := Real.sqrt (u ^ 2 + v ^ 2)
    have hN2 : N ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv_pos.le
    have huv_eq : u ^ 2 + v ^ 2 = (l1 - p) * (l1 - l2) := by
      dsimp [u, v]
      rw [hq_sq]
      ring
    set x := u / N
    set y := v / N
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have : x ^ 2 + y ^ 2 = (u ^ 2 + v ^ 2) / N ^ 2 := by dsimp [x, y]; ring
      rw [this, hN2, div_self huv_pos.ne']
    have hp_eq : p = l1 * x ^ 2 + l2 * y ^ 2 := by
      have hnum : l1 * u ^ 2 + l2 * v ^ 2 = p * (u ^ 2 + v ^ 2) := by
        dsimp [u, v]
        rw [hq_sq]
        ring
      have : l1 * x ^ 2 + l2 * y ^ 2 = (l1 * u ^ 2 + l2 * v ^ 2) / N ^ 2 := by
        dsimp [x, y]; ring
      rw [this, hnum, hN2, mul_div_cancel_right₀ _ huv_pos.ne']
    have hq_eq : q = (l1 - l2) * x * y := by
      have : (l1 - l2) * x * y = ((l1 - l2) * u * v) / N ^ 2 := by dsimp [x, y]; ring
      rw [this, hN2, huv_eq]
      dsimp [u, v]
      field_simp [show l1 - p ≠ 0 by linarith, show l1 - l2 ≠ 0 by linarith]
    have hr_eq : r = l1 * y ^ 2 + l2 * x ^ 2 := by
      have : l1 * y ^ 2 + l2 * x ^ 2 = l1 + l2 - (l1 * x ^ 2 + l2 * y ^ 2) := by
        linear_combination (l1 + l2) * hxy
      rw [this, ← hp_eq, hl_sum]
      ring
    exact ⟨l1, l2, x, y, hxy, hl1_ge, hl2_pos, hl2_le, by rw [hl_sum, hfrob],
      hdecomp l1 l2 x y hxy hp_eq hq_eq hr_eq⟩

noncomputable def gens6 : Fin 6 → Matrix.SpecialLinearGroup (Fin 2) ℝ
  | 0 => a1
  | 1 => a2
  | 2 => b1
  | 3 => b1⁻¹
  | 4 => b2
  | 5 => b2⁻¹

lemma gens6_mem_Gamma (i : Fin 6) : gens6 i ∈ Gamma := by
  match i with
  | 0 => exact Subgroup.subset_closure (by simp [gens6])
  | 1 => exact Subgroup.subset_closure (by simp [gens6])
  | 2 => exact Subgroup.subset_closure (by simp [gens6])
  | 3 => exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [gens6]))
  | 4 => exact Subgroup.subset_closure (by simp [gens6])
  | 5 => exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [gens6]))

lemma gens6_quad_0 (x y : ℝ) :
    ((gens6 0)⁻¹.1 0 0 * x + (gens6 0)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 0)⁻¹.1 1 0 * x + (gens6 0)⁻¹.1 1 1 * y) ^ 2 =
      2 * (x ^ 2 + y ^ 2) + 2 * Real.sqrt 3 * (x * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (gens6 0)⁻¹.1 = !![a1.1 1 1, -a1.1 0 1; -a1.1 1 0, a1.1 0 0] :=
    congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl a1)
  have hm : a1.1 = matOfCoords 0 0 0 1 := rfl
  rw [hinv, hm]
  simp [matOfCoords]
  ring_nf; simp only [h2, h3]; ring

lemma gens6_quad_1 (x y : ℝ) :
    ((gens6 1)⁻¹.1 0 0 * x + (gens6 1)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 1)⁻¹.1 1 0 * x + (gens6 1)⁻¹.1 1 1 * y) ^ 2 =
      2 * (x ^ 2 + y ^ 2) - 2 * Real.sqrt 3 * (x * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (gens6 1)⁻¹.1 = !![a2.1 1 1, -a2.1 0 1; -a2.1 1 0, a2.1 0 0] :=
    congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl a2)
  have hm : a2.1 = matOfCoords 0 1 0 (-1) := rfl
  rw [hinv, hm]
  simp [matOfCoords]
  ring_nf; simp only [h2, h3]; ring

lemma gens6_quad_2 (x y : ℝ) :
    ((gens6 2)⁻¹.1 0 0 * x + (gens6 2)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 2)⁻¹.1 1 0 * x + (gens6 2)⁻¹.1 1 1 * y) ^ 2 =
      (5 - 3 * Real.sqrt 2) / 2 * x ^ 2 + (5 + 3 * Real.sqrt 2) / 2 * y ^ 2 -
        Real.sqrt 3 * (x * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (gens6 2)⁻¹.1 = !![b1.1 1 1, -b1.1 0 1; -b1.1 1 0, b1.1 0 0] :=
    congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl b1)
  have hm : b1.1 = matOfCoords 0 0 1 0 := rfl
  rw [hinv, hm]
  simp [matOfCoords]
  ring_nf; simp only [h2, h3]; ring

lemma gens6_quad_3 (x y : ℝ) :
    ((gens6 3)⁻¹.1 0 0 * x + (gens6 3)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 3)⁻¹.1 1 0 * x + (gens6 3)⁻¹.1 1 1 * y) ^ 2 =
      (5 - 3 * Real.sqrt 2) / 2 * x ^ 2 + (5 + 3 * Real.sqrt 2) / 2 * y ^ 2 +
        Real.sqrt 3 * (x * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (gens6 3)⁻¹ = b1 := inv_inv b1
  have hm : b1.1 = matOfCoords 0 0 1 0 := rfl
  rw [hinv, hm]
  simp [matOfCoords]
  ring_nf; simp only [h2, h3]; ring

lemma gens6_quad_4 (x y : ℝ) :
    ((gens6 4)⁻¹.1 0 0 * x + (gens6 4)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 4)⁻¹.1 1 0 * x + (gens6 4)⁻¹.1 1 1 * y) ^ 2 =
      (5 + 3 * Real.sqrt 2) / 2 * x ^ 2 + (5 - 3 * Real.sqrt 2) / 2 * y ^ 2 -
        Real.sqrt 3 * (x * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (gens6 4)⁻¹.1 = !![b2.1 1 1, -b2.1 0 1; -b2.1 1 0, b2.1 0 0] :=
    congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl b2)
  have hm : b2.1 = matOfCoords 0 1 1 (-2) := rfl
  rw [hinv, hm]
  simp [matOfCoords]
  ring_nf; simp only [h2, h3]; ring

lemma gens6_quad_5 (x y : ℝ) :
    ((gens6 5)⁻¹.1 0 0 * x + (gens6 5)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 5)⁻¹.1 1 0 * x + (gens6 5)⁻¹.1 1 1 * y) ^ 2 =
      (5 + 3 * Real.sqrt 2) / 2 * x ^ 2 + (5 - 3 * Real.sqrt 2) / 2 * y ^ 2 +
        Real.sqrt 3 * (x * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (gens6 5)⁻¹ = b2 := inv_inv b2
  have hm : b2.1 = matOfCoords 0 1 1 (-2) := rfl
  rw [hinv, hm]
  simp [matOfCoords]
  ring_nf; simp only [h2, h3]; ring

lemma gens6_frobSq_le (i : Fin 6) : frobSq (gens6 i)⁻¹.1 ≤ 5 := by
  have hsum : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      frobSq M = ((M 0 0 * 1 + M 0 1 * 0) ^ 2 + (M 1 0 * 1 + M 1 1 * 0) ^ 2) +
                 ((M 0 0 * 0 + M 0 1 * 1) ^ 2 + (M 1 0 * 0 + M 1 1 * 1) ^ 2) := fun M => by
    unfold frobSq; ring
  rw [hsum]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gens6_quad_0, gens6_quad_0]; norm_num
  · rw [gens6_quad_1, gens6_quad_1]; norm_num
  · rw [gens6_quad_2, gens6_quad_2]; linarith
  · rw [gens6_quad_3, gens6_quad_3]; linarith
  · rw [gens6_quad_4, gens6_quad_4]; linarith
  · rw [gens6_quad_5, gens6_quad_5]; linarith

lemma sphere_contraction (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ i : Fin 6,
      ((gens6 i)⁻¹.1 0 0 * x + (gens6 i)⁻¹.1 0 1 * y) ^ 2 +
        ((gens6 i)⁻¹.1 1 0 * x + (gens6 i)⁻¹.1 1 1 * y) ^ 2 ≤ 49 / 50 := by
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  by_cases hxy_big : 3 / 10 ≤ |x * y|
  · by_cases hneg : x * y ≤ 0
    · refine ⟨0, ?_⟩
      rw [gens6_quad_0, hxy]
      have h_abs : |x * y| = -(x * y) := abs_of_nonpos hneg
      have h1 : 2 * Real.sqrt 3 * (x * y) ≤ -2 * (17 / 10) * (3 / 10) := by nlinarith
      linarith
    · refine ⟨1, ?_⟩
      rw [gens6_quad_1, hxy]
      have h_abs : |x * y| = x * y := abs_of_nonneg (le_of_not_ge hneg)
      have h1 : 2 * (17 / 10) * (3 / 10) ≤ 2 * Real.sqrt 3 * (x * y) := by nlinarith
      linarith
  · have hxy_small : |x * y| < 3 / 10 := lt_of_not_ge hxy_big
    have hxy_sq : (x * y) ^ 2 < 9 / 100 := by
      have := sq_abs (x * y)
      nlinarith [abs_nonneg (x * y)]
    have hdiff_sq : 16 / 25 ≤ (x ^ 2 - y ^ 2) ^ 2 := by
      have : (x ^ 2 - y ^ 2) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 - 4 * (x * y) ^ 2 := by ring
      rw [this, hxy]
      linarith
    by_cases hge : y ^ 2 ≤ x ^ 2
    · have hdiff : 4 / 5 ≤ x ^ 2 - y ^ 2 := by nlinarith
      have hy2 : y ^ 2 ≤ 1 / 10 := by linarith
      have hx2 : x ^ 2 = 1 - y ^ 2 := by linarith
      have h1 : (7 / 5) * (1 / 2 - y ^ 2) ≤ Real.sqrt 2 * (1 / 2 - y ^ 2) := by nlinarith
      by_cases hpos : 0 ≤ x * y
      · refine ⟨2, ?_⟩
        rw [gens6_quad_2, hx2]
        have h2' : 0 ≤ Real.sqrt 3 * (x * y) := by nlinarith
        linarith
      · refine ⟨3, ?_⟩
        rw [gens6_quad_3, hx2]
        have h2' : Real.sqrt 3 * (x * y) ≤ 0 := by nlinarith
        linarith
    · have hdiff : 4 / 5 ≤ y ^ 2 - x ^ 2 := by nlinarith
      have hx2 : x ^ 2 ≤ 1 / 10 := by linarith
      have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
      have h1 : (7 / 5) * (1 / 2 - x ^ 2) ≤ Real.sqrt 2 * (1 / 2 - x ^ 2) := by nlinarith
      by_cases hpos : 0 ≤ x * y
      · refine ⟨4, ?_⟩
        rw [gens6_quad_4, hy2]
        have h2' : 0 ≤ Real.sqrt 3 * (x * y) := by nlinarith
        linarith
      · refine ⟨5, ?_⟩
        rw [gens6_quad_5, hy2]
        have h2' : Real.sqrt 3 * (x * y) ≤ 0 := by nlinarith
        linarith

lemma frobSq_reduction (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hM : 300 ≤ frobSq M.1) :
    ∃ i : Fin 6, frobSq ((gens6 i)⁻¹ * M).1 < frobSq M.1 - 1 / 10 := by
  obtain ⟨l1, l2, x, y, hxy, hl1, hl2_pos, hl2_le, hsum, hform⟩ :=
    frobSq_mul_decomp M.1 M.2
  have hl1_big : 299 ≤ l1 := by linarith
  obtain ⟨i, hi⟩ := sphere_contraction x y hxy
  refine ⟨i, ?_⟩
  have hm := hform (gens6 i)⁻¹.1
  have hS_frob : frobSq (gens6 i)⁻¹.1 ≤ 5 := gens6_frobSq_le i
  have h_orth :
      ((gens6 i)⁻¹.1 0 0 * (-y) + (gens6 i)⁻¹.1 0 1 * x) ^ 2 +
        ((gens6 i)⁻¹.1 1 0 * (-y) + (gens6 i)⁻¹.1 1 1 * x) ^ 2 ≤ frobSq (gens6 i)⁻¹.1 := by
    have hcs1 : ((gens6 i)⁻¹.1 0 0 * (-y) + (gens6 i)⁻¹.1 0 1 * x) ^ 2 ≤
        ((gens6 i)⁻¹.1 0 0 ^ 2 + (gens6 i)⁻¹.1 0 1 ^ 2) * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg ((gens6 i)⁻¹.1 0 0 * x + (gens6 i)⁻¹.1 0 1 * y)]
    have hcs2 : ((gens6 i)⁻¹.1 1 0 * (-y) + (gens6 i)⁻¹.1 1 1 * x) ^ 2 ≤
        ((gens6 i)⁻¹.1 1 0 ^ 2 + (gens6 i)⁻¹.1 1 1 ^ 2) * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg ((gens6 i)⁻¹.1 1 0 * x + (gens6 i)⁻¹.1 1 1 * y)]
    rw [hxy, mul_one] at hcs1 hcs2
    unfold frobSq
    linarith
  have h1 : ((gens6 i)⁻¹.1 0 0 * (-y) + (gens6 i)⁻¹.1 0 1 * x) ^ 2 +
      ((gens6 i)⁻¹.1 1 0 * (-y) + (gens6 i)⁻¹.1 1 1 * x) ^ 2 ≤ 5 := le_trans h_orth hS_frob
  have hmul : ((gens6 i)⁻¹ * M).1 = (gens6 i)⁻¹.1 * M.1 := rfl
  rw [hmul, hm]
  have hm1 : l1 * (((gens6 i)⁻¹.1 0 0 * x + (gens6 i)⁻¹.1 0 1 * y) ^ 2 +
      ((gens6 i)⁻¹.1 1 0 * x + (gens6 i)⁻¹.1 1 1 * y) ^ 2) ≤ l1 * (49 / 50) :=
    mul_le_mul_of_nonneg_left hi (by linarith)
  have hm2 : l2 * (((gens6 i)⁻¹.1 0 0 * (-y) + (gens6 i)⁻¹.1 0 1 * x) ^ 2 +
      ((gens6 i)⁻¹.1 1 0 * (-y) + (gens6 i)⁻¹.1 1 1 * x) ^ 2) ≤ l2 * 5 :=
    mul_le_mul_of_nonneg_left h1 hl2_pos.le
  linarith

lemma exists_coset_rep_frobSq_le (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ γ ∈ Gamma, frobSq (γ⁻¹ * M).1 ≤ 300 := by
  classical
  let S : Set ℕ := { n : ℕ | ∃ γ ∈ Gamma, n = Nat.floor (10 * frobSq (γ⁻¹ * M).1) }
  have hne : S.Nonempty := ⟨Nat.floor (10 * frobSq (1⁻¹ * M).1), 1, Gamma.one_mem, rfl⟩
  let n0 := Nat.find hne
  obtain ⟨γ0, hγ0, hn0⟩ := Nat.find_spec hne
  refine ⟨γ0, hγ0, ?_⟩
  by_contra hlt
  have h20 : 300 ≤ frobSq (γ0⁻¹ * M).1 := le_of_not_ge hlt
  obtain ⟨i, hi⟩ := frobSq_reduction (γ0⁻¹ * M) h20
  let γ1 := γ0 * gens6 i
  have hγ1 : γ1 ∈ Gamma := Gamma.mul_mem hγ0 (gens6_mem_Gamma i)
  have h_eq : γ1⁻¹ * M = (gens6 i)⁻¹ * (γ0⁻¹ * M) := by
    simp only [γ1, _root_.mul_inv_rev, mul_assoc]
  have hlt10 : 10 * frobSq (γ1⁻¹ * M).1 < 10 * frobSq (γ0⁻¹ * M).1 - 1 := by
    rw [h_eq]; linarith
  have hnn : 0 ≤ 10 * frobSq (γ1⁻¹ * M).1 := by
    have := frobSq_nonneg (γ1⁻¹ * M).1; linarith
  have hfl : Nat.floor (10 * frobSq (γ1⁻¹ * M).1) < n0 := by
    dsimp only [n0]
    rw [hn0]
    have hle : (Nat.floor (10 * frobSq (γ1⁻¹ * M).1) : ℝ) ≤ 10 * frobSq (γ1⁻¹ * M).1 :=
      Nat.floor_le hnn
    have hlt' : 10 * frobSq (γ0⁻¹ * M).1 - 1 < (Nat.floor (10 * frobSq (γ0⁻¹ * M).1) : ℝ) := by
      have := Nat.lt_floor_add_one (10 * frobSq (γ0⁻¹ * M).1)
      linarith
    have hcast : (Nat.floor (10 * frobSq (γ1⁻¹ * M).1) : ℝ) <
        (Nat.floor (10 * frobSq (γ0⁻¹ * M).1) : ℝ) := by linarith
    exact_mod_cast hcast
  exact Nat.find_min hne hfl ⟨γ1, hγ1, rfl⟩

lemma compactSpace_quotient_Gamma :
    CompactSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma) := by
  let K : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ) := { M | frobSq M.1 ≤ 300 }
  have hK_compact : IsCompact K := by
    let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      { A | ∀ i j, A i j ∈ Set.Icc (-18 : ℝ) 18 }
    have hB_compact : IsCompact B := by
      have hpi : B = Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-18 : ℝ) 18)) := by
        ext A
        exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
      rw [hpi]
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hK_closed : IsClosed K := by
      refine isClosed_le ?_ continuous_const
      unfold frobSq
      fun_prop
    have hK_sub : ((↑) : Matrix.SpecialLinearGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' K ⊆ B := by
      rintro _ ⟨M, hM, rfl⟩ i j
      have hsq : M.1 i j ^ 2 ≤ 300 := by
        have hM' : M.1 0 0 ^ 2 + M.1 0 1 ^ 2 + M.1 1 0 ^ 2 + M.1 1 1 ^ 2 ≤ 300 := hM
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          nlinarith [sq_nonneg (M.1 0 0), sq_nonneg (M.1 0 1),
            sq_nonneg (M.1 1 0), sq_nonneg (M.1 1 1)]
      have habs : |M.1 i j| ≤ 18 := by
        nlinarith [sq_abs (M.1 i j), abs_nonneg (M.1 i j)]
      exact abs_le.mp habs
    have h_emb := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)
    rw [← Set.preimage_image_eq K Subtype.val_injective]
    exact h_emb.isCompact_preimage
      (hB_compact.of_isClosed_subset (h_emb.isClosed_iff_image_isClosed.mp hK_closed) hK_sub)
  have h_univ : QuotientGroup.mk '' K =
      (Set.univ : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma)) := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    induction q using Quotient.inductionOn' with
    | h M =>
      obtain ⟨γ, hγ, hle⟩ := exists_coset_rep_frobSq_le M⁻¹
      refine ⟨M * γ, ?_, ?_⟩
      · change frobSq (M * γ).1 ≤ 300
        rw [← frobSq_inv_sl (M * γ), _root_.mul_inv_rev]
        exact hle
      · rw [QuotientGroup.eq]
        simpa [mul_assoc] using hγ
  refine ⟨?_⟩
  rw [← h_univ]
  exact hK_compact.image QuotientGroup.continuous_mk

end Lattice

section FundamentalGroupSL2

noncomputable def rot (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]
    ring_nf
    exact Real.cos_sq_add_sin_sq θ⟩

lemma rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_two_pi : rot (2 * Real.pi) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_pi : rot Real.pi = -1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma continuous_rot : Continuous rot := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

noncomputable def zLoop : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 where
  toFun t := rot (2 * Real.pi * t)
  continuous_toFun := continuous_rot.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp [rot_zero]
  target' := by simp [rot_two_pi]

noncomputable def zGen : FundamentalGroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 :=
  FundamentalGroup.fromPath ⟦zLoop⟧

lemma sl2_col0_pos (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < M.1 0 0 ^ 2 + M.1 1 0 ^ 2 := by
  by_contra hle
  have h0 : M.1 0 0 ^ 2 + M.1 1 0 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  have hm00 : M.1 0 0 = 0 := by nlinarith [sq_nonneg (M.1 1 0)]
  have hm10 : M.1 1 0 = 0 := by nlinarith [sq_nonneg (M.1 0 0)]
  have hdet := M.2
  rw [Matrix.det_fin_two, hm00, hm10] at hdet
  norm_num at hdet

noncomputable def projCircle (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Circle :=
  let r : ℝ := Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2)
  ⟨⟨M.1 0 0 / r, M.1 1 0 / r⟩, by
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sl2_col0_pos M)
    have hr2 : r ^ 2 = M.1 0 0 ^ 2 + M.1 1 0 ^ 2 := Real.sq_sqrt (sl2_col0_pos M).le
    change (⟨M.1 0 0 / r, M.1 1 0 / r⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
    have hsum : M.1 0 0 / r * (M.1 0 0 / r) + M.1 1 0 / r * (M.1 1 0 / r) = 1 := by
      have : M.1 0 0 / r * (M.1 0 0 / r) + M.1 1 0 / r * (M.1 1 0 / r) =
          (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) / r ^ 2 := by ring
      rw [this, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
    rw [hsum, Real.sqrt_one]⟩

lemma projCircle_one : projCircle 1 = 1 := by
  apply Subtype.ext
  apply Complex.ext <;> simp [projCircle]

lemma projCircle_rot (θ : ℝ) : projCircle (rot θ) = Circle.exp θ := by
  apply Subtype.ext
  apply Complex.ext
  · simp [projCircle, rot, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_sq_add_sin_sq]
  · simp [projCircle, rot, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]

lemma continuous_projCircle : Continuous projCircle := by
  have hr_ne : ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) ≠ 0 :=
    fun M => (Real.sqrt_pos.mpr (sl2_col0_pos M)).ne'
  have h00 : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
  have h10 : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 0 :=
    (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
  have hr : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) :=
    Continuous.sqrt ((h00.pow 2).add (h10.pow 2))
  refine Continuous.subtype_mk ?_ _
  exact Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (h00.div hr hr_ne) (h10.div hr hr_ne))

noncomputable def iwasawaForward (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Circle × ℝ × ℝ :=
  let r : ℝ := Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2)
  (projCircle M, Real.log r, (M.1 0 0 * M.1 0 1 + M.1 1 0 * M.1 1 1) / r ^ 2)

noncomputable def iwasawaBackward (p : Circle × ℝ × ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  let c : ℝ := (p.1 : ℂ).re
  let s : ℝ := (p.1 : ℂ).im
  let et : ℝ := Real.exp p.2.1
  let emt : ℝ := Real.exp (-p.2.1)
  let u : ℝ := p.2.2
  ⟨!![c * et, c * et * u - s * emt; s * et, s * et * u + c * emt], by
    rw [Matrix.det_fin_two_of]
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (p.1 : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
      nlinarith
    have he : et * emt = 1 := by
      dsimp [et, emt]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith⟩

lemma iwasawaHomeo_left_inv (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    iwasawaBackward (iwasawaForward M) = M := by
  have hr_pos : 0 < Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) :=
    Real.sqrt_pos.mpr (sl2_col0_pos M)
  have hr2 : Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) ^ 2 = M.1 0 0 ^ 2 + M.1 1 0 ^ 2 :=
    Real.sq_sqrt (sl2_col0_pos M).le
  have hexp : Real.exp (Real.log (Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2))) =
      Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) := Real.exp_log hr_pos
  have hem : Real.exp (-Real.log (Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2))) =
      (Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2))⁻¹ := by
    rw [Real.exp_neg, hexp]
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact M.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [iwasawaBackward, iwasawaForward, projCircle, hexp, hem, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · field_simp [hr_pos.ne']
  · field_simp [hr_pos.ne']
    linear_combination M.1 0 1 * hr2.symm + M.1 1 0 * hdet
  · field_simp [hr_pos.ne']
  · field_simp [hr_pos.ne']
    linear_combination M.1 1 1 * hr2.symm - M.1 0 0 * hdet

lemma iwasawaHomeo_right_inv (p : Circle × ℝ × ℝ) :
    iwasawaForward (iwasawaBackward p) = p := by
  rcases p with ⟨z, t, u⟩
  have hcs : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have het_pos : 0 < Real.exp t := Real.exp_pos t
  have hr_eq : Real.sqrt (((z : ℂ).re * Real.exp t) ^ 2 + ((z : ℂ).im * Real.exp t) ^ 2) =
      Real.exp t := by
    have : ((z : ℂ).re * Real.exp t) ^ 2 + ((z : ℂ).im * Real.exp t) ^ 2 = Real.exp t ^ 2 := by
      linear_combination (Real.exp t ^ 2) * hcs
    rw [this, Real.sqrt_sq het_pos.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Subtype.ext
    apply Complex.ext
    · simp only [iwasawaForward, iwasawaBackward, projCircle, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hr_eq, mul_div_cancel_right₀ _ het_pos.ne']
    · simp only [iwasawaForward, iwasawaBackward, projCircle, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hr_eq, mul_div_cancel_right₀ _ het_pos.ne']
  · dsimp [iwasawaForward, iwasawaBackward]
    rw [hr_eq, Real.log_exp]
  · dsimp [iwasawaForward, iwasawaBackward]
    rw [hr_eq]
    have hnum :
        ((z : ℂ).re * Real.exp t) * ((z : ℂ).re * Real.exp t * u - (z : ℂ).im * Real.exp (-t)) +
          ((z : ℂ).im * Real.exp t) * ((z : ℂ).im * Real.exp t * u + (z : ℂ).re * Real.exp (-t)) =
          Real.exp t ^ 2 * u := by
      linear_combination (Real.exp t ^ 2 * u) * hcs
    rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 het_pos.ne')]

noncomputable def iwasawaHomeo : Matrix.SpecialLinearGroup (Fin 2) ℝ ≃ₜ Circle × ℝ × ℝ where
  toFun := iwasawaForward
  invFun := iwasawaBackward
  left_inv := iwasawaHomeo_left_inv
  right_inv := iwasawaHomeo_right_inv
  continuous_toFun := by
    have h00 : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 0 :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    have h01 : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 0 1 :=
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
    have h10 : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 0 :=
      (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
    have h11 : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ => M.1 1 1 :=
      (continuous_apply 1).comp ((continuous_apply 1).comp continuous_subtype_val)
    have hr_ne : ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) ≠ 0 :=
      fun M => (Real.sqrt_pos.mpr (sl2_col0_pos M)).ne'
    have hr : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
        Real.sqrt (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) :=
      Continuous.sqrt ((h00.pow 2).add (h10.pow 2))
    refine continuous_projCircle.prodMk (Continuous.prodMk ?_ ?_)
    · exact hr.log hr_ne
    · exact ((h00.mul h01).add (h10.mul h11)).div (hr.pow 2) fun M => pow_ne_zero 2 (hr_ne M)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    have hc : Continuous fun p : Circle × ℝ × ℝ => (p.1 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    have hs : Continuous fun p : Circle × ℝ × ℝ => (p.1 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    have het : Continuous fun p : Circle × ℝ × ℝ => Real.exp p.2.1 :=
      Real.continuous_exp.comp (continuous_fst.comp continuous_snd)
    have hemt : Continuous fun p : Circle × ℝ × ℝ => Real.exp (-p.2.1) :=
      Real.continuous_exp.comp (continuous_fst.comp continuous_snd).neg
    have hu : Continuous fun p : Circle × ℝ × ℝ => p.2.2 :=
      continuous_snd.comp continuous_snd
    fin_cases i <;> fin_cases j <;> dsimp
    · exact hc.mul het
    · exact ((hc.mul het).mul hu).sub (hs.mul hemt)
    · exact hs.mul het
    · exact ((hs.mul het).mul hu).add (hc.mul hemt)

lemma iwasawa_one : iwasawaHomeo 1 = (1, (0, 0)) := by
  refine Prod.ext projCircle_one (Prod.ext ?_ ?_)
  · change Real.log (Real.sqrt (((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2)) = 0
    simp
  · change (((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1) +
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)) /
      Real.sqrt (((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2) ^ 2 = 0
    simp

lemma iwasawa_symm_one : iwasawaHomeo.symm (1, (0, 0)) = 1 := by
  rw [← iwasawa_one, iwasawaHomeo.symm_apply_apply]

lemma pathConnectedSpace_SL2 : PathConnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
  haveI : PathConnectedSpace Circle := inferInstance
  haveI : PathConnectedSpace (ℝ × ℝ) := inferInstance
  exact iwasawaHomeo.symm.surjective.pathConnectedSpace iwasawaHomeo.symm.continuous

lemma projCircle_map_injective :
    Function.Injective (FundamentalGroup.mapOfEq
      ⟨projCircle, continuous_projCircle⟩ projCircle_one) := by
  intro g1 g2 hg
  let fH : C(Matrix.SpecialLinearGroup (Fin 2) ℝ, Circle × ℝ × ℝ) :=
    ⟨iwasawaHomeo, iwasawaHomeo.continuous⟩
  let gH : C(Circle × ℝ × ℝ, Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    ⟨iwasawaHomeo.symm, iwasawaHomeo.symm.continuous⟩
  let q1 : FundamentalGroup (Circle × ℝ × ℝ) (1, (0, 0)) :=
    FundamentalGroup.mapOfEq fH iwasawa_one g1
  let q2 : FundamentalGroup (Circle × ℝ × ℝ) (1, (0, 0)) :=
    FundamentalGroup.mapOfEq fH iwasawa_one g2
  have hL : ∀ g : FundamentalGroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) 1,
      Path.Homotopic.projLeft (FundamentalGroup.mapOfEq fH iwasawa_one g) =
        FundamentalGroup.mapOfEq ⟨projCircle, continuous_projCircle⟩ projCircle_one g := by
    intro g
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    induction g using Quotient.ind with
    | _ p =>
      change Path.Homotopic.Quotient.mk
        (((p.map fH.continuous).cast iwasawa_one.symm iwasawa_one.symm).map continuous_fst) =
        Path.Homotopic.Quotient.mk
          ((p.map continuous_projCircle).cast projCircle_one.symm projCircle_one.symm)
      congr 1
  have hL1 : Path.Homotopic.projLeft q1 =
      FundamentalGroup.mapOfEq ⟨projCircle, continuous_projCircle⟩ projCircle_one g1 := hL g1
  have hL2 : Path.Homotopic.projLeft q2 =
      FundamentalGroup.mapOfEq ⟨projCircle, continuous_projCircle⟩ projCircle_one g2 := hL g2
  have hR : Path.Homotopic.projRight q1 = Path.Homotopic.projRight q2 := by
    haveI : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.ofContractible _
    exact Subsingleton.elim _ _
  have hq : q1 = q2 := by
    rw [← Path.Homotopic.prod_projLeft_projRight q1, ← Path.Homotopic.prod_projLeft_projRight q2,
      hL1, hL2, hg, hR]
  have hid : ∀ g : FundamentalGroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) 1,
      FundamentalGroup.mapOfEq gH iwasawa_symm_one (FundamentalGroup.mapOfEq fH iwasawa_one g) = g := by
    intro g
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    induction g using Quotient.ind with
    | _ p =>
      change Path.Homotopic.Quotient.mk
        ((((p.map fH.continuous).cast iwasawa_one.symm iwasawa_one.symm).map gH.continuous).cast
          iwasawa_symm_one.symm iwasawa_symm_one.symm) = Path.Homotopic.Quotient.mk p
      congr 1
      apply Path.ext
      funext t
      exact iwasawaHomeo.symm_apply_apply (p t)
  rw [← hid g1, ← hid g2]
  exact congrArg (FundamentalGroup.mapOfEq gH iwasawa_symm_one) hq

lemma fundamentalGroup_SL2_loop_eq_zGen_pow (ℓ : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1)
    (θ : C(I, ℝ)) (hθ0 : θ 0 = 0) (k : ℤ) (hθ1 : θ 1 = (k : ℝ) * (2 * Real.pi))
    (hlift : ∀ t, Circle.exp (θ t) = projCircle (ℓ t)) :
    FundamentalGroup.fromPath ⟦ℓ⟧ = zGen ^ k := by
  apply projCircle_map_injective
  let cov := Circle.isAddQuotientCoveringMap_exp
  let iso := cov.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩
  apply iso.injective
  let mapPi := FundamentalGroup.mapOfEq ⟨projCircle, continuous_projCircle⟩ projCircle_one
  have eval_loop : ∀ (L : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1)
      (φ : C(I, ℝ)) (h0 : φ 0 = 0) (m : ℤ) (h1 : φ 1 = (m : ℝ) * (2 * Real.pi))
      (hl : ∀ t, Circle.exp (φ t) = projCircle (L t)),
      iso (mapPi (FundamentalGroup.fromPath ⟦L⟧)) =
        MulOpposite.op (Multiplicative.ofAdd ⟨(m : ℝ) * (2 * Real.pi), m, by simp [zsmul_eq_mul]⟩) := by
    intro L φ h0 m h1 hl
    change cov.toMultiplicative.fundamentalGroupToMulOpposite ⟨0, Circle.exp_zero⟩ _ = _
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    have hmon : cov.toMultiplicative.isCoveringMap.monodromy
        ((mapPi (FundamentalGroup.fromPath ⟦L⟧)).toPath) ⟨0, Circle.exp_zero⟩ =
        ⟨φ 1, by change Circle.exp (φ 1) = 1; rw [hl 1, L.target, projCircle_one]⟩ := by
      apply cov.toMultiplicative.isCoveringMap.monodromy_eq_of_map_eq (γ := _) (Γ := ⟦⟨φ, h0, rfl⟩⟧)
      simp only [mapPi, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_cast]
      change (Path.Homotopic.Quotient.mk ⟨φ, h0, rfl⟩).map ⟨Circle.exp, cov.continuous⟩ =
        ((Path.Homotopic.Quotient.mk L).map ⟨projCircle, continuous_projCircle⟩).cast
          (by simp [projCircle_one]) (by change Circle.exp (φ 1) = projCircle 1; rw [hl 1, L.target])
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      ext t
      simp [hl t]
    change ((Multiplicative.ofAdd ⟨(m : ℝ) * (2 * Real.pi), m, by simp [zsmul_eq_mul]⟩ :
        Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))) • (0 : ℝ)) = _
    rw [hmon]
    change (m : ℝ) * (2 * Real.pi) + 0 = φ 1
    rw [add_zero, h1]
  have hL := eval_loop ℓ θ hθ0 k hθ1 hlift
  let φz : C(I, ℝ) := ⟨fun t => 2 * Real.pi * t, continuous_const.mul continuous_subtype_val⟩
  have hz := eval_loop zLoop φz (by simp [φz]) 1 (by simp [φz]) (fun t => by
    simp [zLoop, φz, projCircle_rot])
  rw [hL, map_zpow, map_zpow]
  change _ = (iso (mapPi (FundamentalGroup.fromPath ⟦zLoop⟧))) ^ k
  rw [hz]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zpow, MulOpposite.unop_op, MulOpposite.unop_op]
  rw [← ofAdd_zsmul]
  congr 1
  ext
  simp [zsmul_eq_mul]

lemma fundamentalGroup_SL2_generated_by_zGen (γ : FundamentalGroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) 1) :
    ∃ k : ℤ, γ = zGen ^ k := by
  let cov := Circle.isAddQuotientCoveringMap_exp
  let iso := cov.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩
  let mapPi := FundamentalGroup.mapOfEq ⟨projCircle, continuous_projCircle⟩ projCircle_one
  obtain ⟨k, hk⟩ := (AddSubgroup.mem_zmultiples_iff.mp
    (Multiplicative.toAdd (iso (mapPi γ)).unop).2)
  refine ⟨k, ?_⟩
  apply projCircle_map_injective
  apply iso.injective
  let φz : C(I, ℝ) := ⟨fun t => 2 * Real.pi * t, continuous_const.mul continuous_subtype_val⟩
  have hz_iso : iso (mapPi zGen) =
      MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, 1, by simp⟩) := by
    change cov.toMultiplicative.fundamentalGroupToMulOpposite ⟨0, Circle.exp_zero⟩ _ = _
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    have hmon : cov.toMultiplicative.isCoveringMap.monodromy ((mapPi zGen).toPath) ⟨0, Circle.exp_zero⟩ =
        ⟨2 * Real.pi, by simp⟩ := by
      apply cov.toMultiplicative.isCoveringMap.monodromy_eq_of_map_eq
        (Γ := ⟦⟨φz, by simp [φz], by simp [φz]⟩⟧)
      simp only [mapPi, zGen, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_cast]
      change (Path.Homotopic.Quotient.mk ⟨φz, by simp [φz], by simp [φz]⟩).map ⟨Circle.exp, cov.continuous⟩ =
        ((Path.Homotopic.Quotient.mk zLoop).map ⟨projCircle, continuous_projCircle⟩).cast
          (by simp [projCircle_one]) (by simp [projCircle_one])
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      ext t
      simp [zLoop, φz, projCircle_rot]
    change (Multiplicative.ofAdd (⟨2 * Real.pi, 1, by simp⟩ : AddSubgroup.zmultiples (2 * Real.pi)) • (0 : ℝ)) = _
    rw [hmon]
    change (2 * Real.pi : ℝ) + 0 = 2 * Real.pi
    rw [add_zero]
  rw [map_zpow, map_zpow, hz_iso]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zpow, MulOpposite.unop_op]
  rw [← ofAdd_zsmul]
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  ext
  simpa [zsmul_eq_mul] using hk.symm

end FundamentalGroupSL2

section Hurewicz

open scoped Simplicial

noncomputable def chainComplexObj (X : Type) [TopologicalSpace X] : ChainComplex AddCommGrpCat.{0} ℕ :=
  ((singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)

noncomputable def freeIso0 (X : Type) [TopologicalSpace X] :
    (chainComplexObj X).X 0 ≅ AddCommGrpCat.of (X →₀ ℤ) where
  hom := Limits.Sigma.desc fun s =>
    AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObj₀Equiv (X := TopCat.of X) s))
  inv := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun x =>
    (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ => AddCommGrpCat.of ℤ)
      ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x)).hom)
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro s
    refine (Limits.Sigma.ι_desc_assoc _ s _).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext_int
    exact (Finsupp.liftAddHom_apply_single _
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X) s) (1 : ℤ)).trans
      (congrArg (fun x => (Limits.Sigma.ι
        (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ => AddCommGrpCat.of ℤ) x).hom (1 : ℤ))
        ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm_apply_apply s))
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro x y
    let φ : X → (ℤ →+ (chainComplexObj X).X 0) := fun x' =>
      (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ => AddCommGrpCat.of ℤ)
        ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x')).hom
    let ψ : (chainComplexObj X).X 0 ⟶ AddCommGrpCat.of (X →₀ ℤ) :=
      Limits.Sigma.desc fun s =>
        AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObj₀Equiv (X := TopCat.of X) s))
    have h1 : ψ.hom (Finsupp.liftAddHom φ (Finsupp.single x y)) = ψ.hom (φ x y) :=
      congrArg ψ.hom (Finsupp.liftAddHom_apply_single φ x y)
    have h2 : ψ.hom (φ x y) = Finsupp.single (TopCat.toSSetObj₀Equiv (X := TopCat.of X)
        ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x)) y :=
      congrArg (fun g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (X →₀ ℤ) => g.hom y)
        (Limits.Sigma.ι_desc
          (fun s => AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObj₀Equiv (X := TopCat.of X) s)))
          ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x))
    exact h1.trans (h2.trans (congrArg (fun g => Finsupp.single g y)
      ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).apply_symm_apply x)))

noncomputable def freeIso1 (X : Type) [TopologicalSpace X] :
    (chainComplexObj X).X 1 ≅ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) where
  hom := Limits.Sigma.desc fun s =>
    AddCommGrpCat.ofHom (Finsupp.singleAddHom
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌) s))
  inv := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun f =>
    (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => AddCommGrpCat.of ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm f)).hom)
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro s
    refine (Limits.Sigma.ι_desc_assoc _ s _).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext_int
    exact (Finsupp.liftAddHom_apply_single _
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌) s) (1 : ℤ)).trans
      (congrArg (fun x => (Limits.Sigma.ι
        (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => AddCommGrpCat.of ℤ) x).hom (1 : ℤ))
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm_apply_apply s))
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro f y
    let φ : C(stdSimplex ℝ (Fin 2), X) → (ℤ →+ (chainComplexObj X).X 1) := fun x =>
      (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => AddCommGrpCat.of ℤ)
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm x)).hom
    let ψ : (chainComplexObj X).X 1 ⟶ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) :=
      Limits.Sigma.desc fun s =>
        AddCommGrpCat.ofHom (Finsupp.singleAddHom
          (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌) s))
    have h1 : ψ.hom (Finsupp.liftAddHom φ (Finsupp.single f y)) = ψ.hom (φ f y) :=
      congrArg ψ.hom (Finsupp.liftAddHom_apply_single φ f y)
    have h2 : ψ.hom (φ f y) =
        Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌))
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm f)) y :=
      congrArg (fun g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) => g.hom y)
        (Limits.Sigma.ι_desc
          (fun s => AddCommGrpCat.ofHom (Finsupp.singleAddHom
            (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌) s)))
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).symm f))
    exact h1.trans (h2.trans (congrArg (fun g => Finsupp.single g y)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋1⦌)).apply_symm_apply f)))

noncomputable def freeIso2 (X : Type) [TopologicalSpace X] :
    (chainComplexObj X).X 2 ≅ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 3), X) →₀ ℤ) where
  hom := Limits.Sigma.desc fun s =>
    AddCommGrpCat.ofHom (Finsupp.singleAddHom
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌) s))
  inv := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun f =>
    (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ => AddCommGrpCat.of ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌)).symm f)).hom)
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro s
    refine (Limits.Sigma.ι_desc_assoc _ s _).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext_int
    exact (Finsupp.liftAddHom_apply_single _
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌) s) (1 : ℤ)).trans
      (congrArg (fun x => (Limits.Sigma.ι
        (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ => AddCommGrpCat.of ℤ) x).hom (1 : ℤ))
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌)).symm_apply_apply s))
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro f y
    let φ : C(stdSimplex ℝ (Fin 3), X) → (ℤ →+ (chainComplexObj X).X 2) := fun x =>
      (Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ => AddCommGrpCat.of ℤ)
        ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌)).symm x)).hom
    let ψ : (chainComplexObj X).X 2 ⟶ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 3), X) →₀ ℤ) :=
      Limits.Sigma.desc fun s =>
        AddCommGrpCat.ofHom (Finsupp.singleAddHom
          (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌) s))
    have h1 : ψ.hom (Finsupp.liftAddHom φ (Finsupp.single f y)) = ψ.hom (φ f y) :=
      congrArg ψ.hom (Finsupp.liftAddHom_apply_single φ f y)
    have h2 : ψ.hom (φ f y) =
        Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌))
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌)).symm f)) y :=
      congrArg (fun g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 3), X) →₀ ℤ) => g.hom y)
        (Limits.Sigma.ι_desc
          (fun s => AddCommGrpCat.ofHom (Finsupp.singleAddHom
            (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌) s)))
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌)).symm f))
    exact h1.trans (h2.trans (congrArg (fun g => Finsupp.single g y)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋2⦌)).apply_symm_apply f)))

noncomputable def faceMap2 (i : Fin 3) : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

lemma faceMap2_0 (s : stdSimplex ℝ (Fin 2)) :
    (faceMap2 0 s).1 0 = 0 ∧ (faceMap2 0 s).1 1 = s.1 0 ∧ (faceMap2 0 s).1 2 = s.1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [faceMap2, stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_two]; try rfl)

lemma faceMap2_1 (s : stdSimplex ℝ (Fin 2)) :
    (faceMap2 1 s).1 0 = s.1 0 ∧ (faceMap2 1 s).1 1 = 0 ∧ (faceMap2 1 s).1 2 = s.1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [faceMap2, stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_two, Fin.succAbove]; try rfl)

lemma faceMap2_2 (s : stdSimplex ℝ (Fin 2)) :
    (faceMap2 2 s).1 0 = s.1 0 ∧ (faceMap2 2 s).1 1 = s.1 1 ∧ (faceMap2 2 s).1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [faceMap2, stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_two, Fin.succAbove, Fin.lt_def]; try rfl)

noncomputable def bd1 (X : Type) [TopologicalSpace X] :
    (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) →+ (X →₀ ℤ) :=
  Finsupp.liftAddHom fun f =>
    Finsupp.singleAddHom (f (stdSimplex.vertex 1)) -
      Finsupp.singleAddHom (f (stdSimplex.vertex 0))

noncomputable def bd2 (X : Type) [TopologicalSpace X] :
    (C(stdSimplex ℝ (Fin 3), X) →₀ ℤ) →+ (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) :=
  Finsupp.liftAddHom fun f =>
    Finsupp.singleAddHom (f.comp (faceMap2 0)) -
      Finsupp.singleAddHom (f.comp (faceMap2 1)) +
      Finsupp.singleAddHom (f.comp (faceMap2 2))

lemma freeIso1_bd1 (X : Type) [TopologicalSpace X] :
    (freeIso1 X).hom ≫ AddCommGrpCat.ofHom (bd1 X) = (chainComplexObj X).d 1 0 ≫ (freeIso0 X).hom := by
  apply SSet.chainComplex_hom_ext
  intro s
  have hd : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s ≫ (chainComplexObj X).d 1 0 ≫ (freeIso0 X).hom =
      (∑ i : Fin 2, (-1) ^ i.val • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        ((TopCat.toSSet.obj (TopCat.of X)).δ i s)) ≫ (freeIso0 X).hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ (freeIso0 X).hom)
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := AddCommGrpCat.of ℤ) (n := 0) s)
  refine Eq.trans ?_ hd.symm
  have hlhs : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s ≫ (freeIso1 X).hom =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) s)) :=
    Limits.Sigma.ι_desc _ s
  have hrhs : ∀ t : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌,
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex t ≫ (freeIso0 X).hom =
        AddCommGrpCat.ofHom (Finsupp.singleAddHom
          (TopCat.toSSetObj₀Equiv (X := TopCat.of X) t)) :=
    fun t => Limits.Sigma.ι_desc _ t
  have hL : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s ≫
      (freeIso1 X).hom ≫ AddCommGrpCat.ofHom (bd1 X) =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) s)) ≫
        AddCommGrpCat.ofHom (bd1 X) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ AddCommGrpCat.ofHom (bd1 X)) hlhs)
  have hR : (∑ i : Fin 2, (-1) ^ i.val • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        ((TopCat.toSSet.obj (TopCat.of X)).δ i s)) ≫ (freeIso0 X).hom =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObj₀Equiv (X := TopCat.of X)
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s))) -
      AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObj₀Equiv (X := TopCat.of X)
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s))) := by
    have hstep : ∀ i : Fin 2,
        ((-1) ^ i.val • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ i s)) ≫ (freeIso0 X).hom =
        (-1) ^ i.val • AddCommGrpCat.ofHom (Finsupp.singleAddHom
          (TopCat.toSSetObj₀Equiv (X := TopCat.of X) ((TopCat.toSSet.obj (TopCat.of X)).δ i s))) := fun i =>
      (Preadditive.zsmul_comp _ (freeIso0 X).hom ((-1) ^ i.val)).trans
        (congrArg ((-1) ^ i.val • ·) (hrhs _))
    rw [Preadditive.sum_comp, Fin.sum_univ_two]
    refine (congrArg₂ (· + ·) (hstep 0) (hstep 1)).trans ?_
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    abel
  refine hL.trans (Eq.trans ?_ hR.symm)
  apply AddCommGrpCat.hom_ext
  ext n
  have h0 : TopCat.toSSetObj₀Equiv (X := TopCat.of X) ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) =
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) s) (stdSimplex.vertex 1) := by
    rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply]
    congr 1
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
    rfl
  have h1 : TopCat.toSSetObj₀Equiv (X := TopCat.of X) ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) =
      (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) s) (stdSimplex.vertex 0) := by
    rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply]
    congr 1
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
    rfl
  simp [bd1]
  rw [h0, h1]

lemma freeIso2_bd2 (X : Type) [TopologicalSpace X] :
    (freeIso2 X).hom ≫ AddCommGrpCat.ofHom (bd2 X) = (chainComplexObj X).d 2 1 ≫ (freeIso1 X).hom := by
  apply SSet.chainComplex_hom_ext
  intro τ
  have hd : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex τ ≫ (chainComplexObj X).d 2 1 ≫ (freeIso1 X).hom =
      (∑ i : Fin 3, (-1) ^ i.val • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) ≫ (freeIso1 X).hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ (freeIso1 X).hom)
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := AddCommGrpCat.of ℤ) (n := 1) τ)
  refine Eq.trans ?_ hd.symm
  have hlhs : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex τ ≫ (freeIso2 X).hom =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 2)) τ)) :=
    Limits.Sigma.ι_desc _ τ
  have hrhs : ∀ t : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex t ≫ (freeIso1 X).hom =
        AddCommGrpCat.ofHom (Finsupp.singleAddHom
          (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) t)) :=
    fun t => Limits.Sigma.ι_desc _ t
  have hL : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex τ ≫
      (freeIso2 X).hom ≫ AddCommGrpCat.ofHom (bd2 X) =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 2)) τ)) ≫
        AddCommGrpCat.ofHom (bd2 X) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ AddCommGrpCat.ofHom (bd2 X)) hlhs)
  have hR : (∑ i : Fin 3, (-1) ^ i.val • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) ≫ (freeIso1 X).hom =
      AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObjEquiv (TopCat.of X)
        (Opposite.op (SimplexCategory.mk 1)) ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ))) -
      AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObjEquiv (TopCat.of X)
        (Opposite.op (SimplexCategory.mk 1)) ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))) +
      AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObjEquiv (TopCat.of X)
        (Opposite.op (SimplexCategory.mk 1)) ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))) := by
    have hstep : ∀ i : Fin 3,
        ((-1) ^ i.val • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
          ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) ≫ (freeIso1 X).hom =
        (-1) ^ i.val • AddCommGrpCat.ofHom (Finsupp.singleAddHom (TopCat.toSSetObjEquiv (TopCat.of X)
          (Opposite.op (SimplexCategory.mk 1)) ((TopCat.toSSet.obj (TopCat.of X)).δ i τ))) := fun i =>
      (Preadditive.zsmul_comp _ (freeIso1 X).hom ((-1) ^ i.val)).trans
        (congrArg ((-1) ^ i.val • ·) (hrhs _))
    rw [Preadditive.sum_comp, Fin.sum_univ_three]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hstep 0) (hstep 1)) (hstep 2)).trans ?_
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      Fin.val_two, even_two, Even.neg_one_pow, neg_smul]
    abel
  refine hL.trans (Eq.trans ?_ hR.symm)
  apply AddCommGrpCat.hom_ext
  ext n
  have hf : ∀ i : Fin 3,
      TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 1)) ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) =
        (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk 2)) τ).comp (faceMap2 i) := by
    intro i
    ext z
    exact TopCat.toSSetObjEquiv_δ_apply τ i z
  simp [bd2]
  rw [hf 0, hf 1, hf 2]

noncomputable def classOfCycle (X : Type) [TopologicalSpace X] :
    AddMonoidHom.ker (bd1 X) →+ H₁ X := by
  let K := chainComplexObj X
  let sc := K.sc' 2 1 0
  let isoH : sc.homology ≅ H₁ X := (ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp))).symm
  let g1 : AddMonoidHom.ker (bd1 X) →+ AddMonoidHom.ker (K.d 1 0).hom :=
    { toFun := fun ⟨z, hz⟩ => ⟨(freeIso1 X).inv z, by
        rw [AddMonoidHom.mem_ker]
        apply (AddCommGrpCat.mono_iff_injective (freeIso0 X).hom).mp inferInstance
        have h := congrArg (fun f : K.X 1 ⟶ AddCommGrpCat.of (X →₀ ℤ) => f ((freeIso1 X).inv z))
          (freeIso1_bd1 X)
        simp only [CategoryTheory.ConcreteCategory.comp_apply, Iso.inv_hom_id_apply,
          AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_ker.mp hz] at h
        exact h.symm.trans (map_zero (freeIso0 X).hom.hom).symm⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  exact (isoH.hom.hom.comp sc.abHomologyIso.inv.hom).comp ((QuotientAddGroup.mk' _).comp g1)

lemma classOfCycle_surjective (X : Type) [TopologicalSpace X] :
    Function.Surjective (classOfCycle X) := by
  let K := chainComplexObj X
  let sc := K.sc' 2 1 0
  let isoH : sc.homology ≅ H₁ X := (ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp))).symm
  intro y
  obtain ⟨q, hq⟩ := ((AddCommGrpCat.epi_iff_surjective _).mp
    (inferInstance : Epi (sc.abHomologyIso.inv ≫ isoH.hom))) y
  obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  refine ⟨⟨(freeIso1 X).hom c, ?_⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker]
    have h := congrArg (fun f : K.X 1 ⟶ AddCommGrpCat.of (X →₀ ℤ) => f c) (freeIso1_bd1 X)
    change (bd1 X) ((freeIso1 X).hom c) = (freeIso0 X).hom ((K.d 1 0) c) at h
    have hc0 : (K.d 1 0) c = 0 := hc
    rw [h, hc0, map_zero]
  · rw [← hq]
    simp only [classOfCycle, AddMonoidHom.coe_comp, Function.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply]
    congr 2
    apply congrArg (QuotientAddGroup.mk' sc.abToCycles.range)
    apply Subtype.ext
    change ((freeIso1 X).hom ≫ (freeIso1 X).inv) c = c
    rw [Iso.hom_inv_id]; rfl

lemma classOfCycle_bd2 (X : Type) [TopologicalSpace X] (c : C(stdSimplex ℝ (Fin 3), X) →₀ ℤ)
    (hmem : bd2 X c ∈ AddMonoidHom.ker (bd1 X)) :
    classOfCycle X ⟨bd2 X c, hmem⟩ = 0 := by
  let K := chainComplexObj X
  let sc := K.sc' 2 1 0
  simp only [classOfCycle, AddMonoidHom.coe_comp, Function.comp_apply]
  suffices h : (QuotientAddGroup.mk' (AddMonoidHom.range sc.abToCycles))
      ⟨(freeIso1 X).inv (bd2 X c), by
        change sc.g ((freeIso1 X).inv (bd2 X c)) = 0
        apply (AddCommGrpCat.mono_iff_injective (freeIso0 X).hom).mp inferInstance
        change (freeIso0 X).hom (K.d 1 0 ((freeIso1 X).inv (bd2 X c))) = (freeIso0 X).hom 0
        have h1 := congrArg (fun f : K.X 1 ⟶ AddCommGrpCat.of (X →₀ ℤ) => f ((freeIso1 X).inv (bd2 X c)))
          (freeIso1_bd1 X)
        simp only [CategoryTheory.ConcreteCategory.comp_apply, AddCommGrpCat.hom_ofHom] at h1
        have h2 : (freeIso1 X).hom ((freeIso1 X).inv (bd2 X c)) = bd2 X c := by
          change ((freeIso1 X).inv ≫ (freeIso1 X).hom) (bd2 X c) = bd2 X c
          rw [Iso.inv_hom_id]; rfl
        rw [h2, AddMonoidHom.mem_ker.mp hmem] at h1
        exact h1.symm.trans (map_zero (freeIso0 X).hom.hom).symm⟩ = 0 by
    refine (congrArg _ (congrArg _ h)).trans ?_
    simp
  refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
  refine ⟨(freeIso2 X).inv c, ?_⟩
  apply Subtype.ext
  change (K.d 2 1) ((freeIso2 X).inv c) = (freeIso1 X).inv (bd2 X c)
  have h2 := congrArg (fun f : K.X 2 ⟶ AddCommGrpCat.of (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) =>
    f ((freeIso2 X).inv c)) (freeIso2_bd2 X)
  simp only [CategoryTheory.ConcreteCategory.comp_apply, AddCommGrpCat.hom_ofHom] at h2
  have hinv2 : (freeIso2 X).hom ((freeIso2 X).inv c) = c := by
    change ((freeIso2 X).inv ≫ (freeIso2 X).hom) c = c
    rw [Iso.inv_hom_id]; rfl
  rw [hinv2] at h2
  have h3 := congrArg (freeIso1 X).inv h2
  have hinv1 : (freeIso1 X).inv ((freeIso1 X).hom ((K.d 2 1) ((freeIso2 X).inv c))) =
      (K.d 2 1) ((freeIso2 X).inv c) := by
    change ((freeIso1 X).hom ≫ (freeIso1 X).inv) ((K.d 2 1) ((freeIso2 X).inv c)) = _
    rw [Iso.hom_inv_id]; rfl
  rw [hinv1] at h3
  exact h3.symm

noncomputable def toSimplex1 : stdSimplex ℝ (Fin 2) ≃ₜ I where
  toFun s := ⟨s.1 1, s.2.1 1, by
    have h0 := s.2.1 0
    have hsum : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    linarith⟩
  invFun t := ⟨![1 - (t : ℝ), t], fun i => by
    fin_cases i
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1, by simp [Fin.sum_univ_two]⟩
  left_inv s := by
    ext i
    have hsum : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    fin_cases i
    · change 1 - s.1 1 = s.1 0; linarith
    · rfl
  right_inv t := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val

noncomputable def toSimplex1Map : C(stdSimplex ℝ (Fin 2), I) :=
  ⟨toSimplex1, toSimplex1.continuous⟩

lemma toSimplex1_vertex_zero : toSimplex1 (stdSimplex.vertex 0) = 0 := by
  ext; simp [toSimplex1]

lemma toSimplex1_vertex_one : toSimplex1 (stdSimplex.vertex 1) = 1 := by
  ext; simp [toSimplex1]

noncomputable def simplex1OfPath {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    C(stdSimplex ℝ (Fin 2), X) :=
  p.toContinuousMap.comp toSimplex1Map

lemma bd1_simplex1OfPath {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    bd1 X (Finsupp.single (simplex1OfPath p) 1) =
      Finsupp.single y 1 - Finsupp.single x 1 := by
  simp only [bd1, Finsupp.liftAddHom_apply_single, AddMonoidHom.sub_apply,
    Finsupp.singleAddHom_apply, simplex1OfPath, ContinuousMap.comp_apply,
    toSimplex1Map, ContinuousMap.coe_mk, toSimplex1_vertex_zero, toSimplex1_vertex_one,
    Path.coe_toContinuousMap, p.source, p.target]

lemma bd2_simplex1_mem_ker {X : Type} [TopologicalSpace X] (c : C(stdSimplex ℝ (Fin 3), X) →₀ ℤ) :
    bd2 X c ∈ AddMonoidHom.ker (bd1 X) := by
  rw [AddMonoidHom.mem_ker]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single τ n =>
    rw [show Finsupp.single τ n = n • Finsupp.single τ 1 by simp, map_zsmul, map_zsmul]
    suffices h : bd1 X (bd2 X (Finsupp.single τ 1)) = 0 by rw [h, smul_zero]
    simp only [bd2, bd1, Finsupp.liftAddHom_apply_single, map_add, map_sub,
      AddMonoidHom.add_apply, AddMonoidHom.sub_apply, Finsupp.singleAddHom_apply,
      ContinuousMap.comp_apply, faceMap2, ContinuousMap.coe_mk, stdSimplex.map_vertex]
    have f00 : (0 : Fin 3).succAbove 0 = 1 := rfl
    have f01 : (0 : Fin 3).succAbove 1 = 2 := rfl
    have f10 : (1 : Fin 3).succAbove 0 = 0 := rfl
    have f11 : (1 : Fin 3).succAbove 1 = 2 := rfl
    have f20 : (2 : Fin 3).succAbove 0 = 0 := rfl
    have f21 : (2 : Fin 3).succAbove 1 = 1 := rfl
    rw [f00, f01, f10, f11, f20, f21]
    abel

lemma const_mem_range_bd2 {X : Type} [TopologicalSpace X] (x : X) :
    Finsupp.single (simplex1OfPath (Path.refl x)) 1 ∈ AddMonoidHom.range (bd2 X) := by
  let τ : C(stdSimplex ℝ (Fin 3), X) := ContinuousMap.const _ x
  refine ⟨Finsupp.single τ 1, ?_⟩
  simp only [bd2, Finsupp.liftAddHom_apply_single, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply, Finsupp.singleAddHom_apply]
  have hcomp : ∀ i : Fin 3, τ.comp (faceMap2 i) = simplex1OfPath (Path.refl x) := by
    intro i; ext s; rfl
  rw [hcomp 0, hcomp 1, hcomp 2]
  abel

lemma trans_mem_range_bd2 {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) :
    Finsupp.single (simplex1OfPath (p.trans q)) 1 -
      Finsupp.single (simplex1OfPath p) 1 - Finsupp.single (simplex1OfPath q) 1 ∈
      AddMonoidHom.range (bd2 X) := by
  let φ : C(stdSimplex ℝ (Fin 3), I) :=
    ⟨fun s => ⟨s.1 1 / 2 + s.1 2, by
      have := s.2.1 0; have := s.2.1 1; have := s.2.1 2; positivity, by
      have h0 := s.2.1 0
      have h1 := s.2.1 1
      have hsum : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using s.2.2
      linarith⟩, Continuous.subtype_mk
        (((continuous_apply 1).comp continuous_subtype_val).div_const 2 |>.add
          ((continuous_apply 2).comp continuous_subtype_val)) _⟩
  let τ : C(stdSimplex ℝ (Fin 3), X) := (p.trans q).toContinuousMap.comp φ
  have hf0 : τ.comp (faceMap2 0) = simplex1OfPath q := by
    ext s
    obtain ⟨h0, h1, h2⟩ := faceMap2_0 s
    have hsum : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    have hs1_le : s.1 1 ≤ 1 := by linarith [s.2.1 0]
    have ht : (φ (faceMap2 0 s) : ℝ) = (1 + s.1 1) / 2 := by
      dsimp [φ]; rw [h1, h2]; linarith
    simp only [τ, ContinuousMap.comp_apply, Path.coe_toContinuousMap, simplex1OfPath,
      toSimplex1Map, ContinuousMap.coe_mk]
    change (p.trans q) (φ (faceMap2 0 s)) = q (toSimplex1 s)
    rw [Path.trans_apply]
    split_ifs with h
    · have hs1 : s.1 1 = 0 := by linarith [s.2.1 1]
      have harg : (⟨2 * (φ (faceMap2 0 s) : ℝ), by constructor <;> linarith⟩ : I) = 1 := by
        ext; dsimp; linarith
      have harg2 : toSimplex1 s = 0 := by ext; dsimp [toSimplex1]; exact hs1
      rw [harg, harg2, p.target, q.source]
    · congr 1; ext; dsimp [toSimplex1]; linarith
  have hf1 : τ.comp (faceMap2 1) = simplex1OfPath (p.trans q) := by
    ext s
    obtain ⟨h0, h1, h2⟩ := faceMap2_1 s
    simp only [τ, ContinuousMap.comp_apply, Path.coe_toContinuousMap, simplex1OfPath,
      toSimplex1Map, ContinuousMap.coe_mk]
    congr 1; ext; dsimp [φ, toSimplex1]; rw [h1, h2]; ring
  have hf2 : τ.comp (faceMap2 2) = simplex1OfPath p := by
    ext s
    obtain ⟨h0, h1, h2⟩ := faceMap2_2 s
    have ht : (φ (faceMap2 2 s) : ℝ) = s.1 1 / 2 := by
      dsimp [φ]; rw [h1, h2]; ring
    simp only [τ, ContinuousMap.comp_apply, Path.coe_toContinuousMap, simplex1OfPath,
      toSimplex1Map, ContinuousMap.coe_mk]
    change (p.trans q) (φ (faceMap2 2 s)) = p (toSimplex1 s)
    rw [Path.trans_apply]
    split_ifs with h
    · congr 1; ext; dsimp [toSimplex1]; linarith
    · exfalso; apply h; linarith [s.2.1 0, show s.1 0 + s.1 1 = 1 from by simpa [Fin.sum_univ_two] using s.2.2]
  refine ⟨-(Finsupp.single τ 1), ?_⟩
  simp only [map_neg, bd2, Finsupp.liftAddHom_apply_single, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply, Finsupp.singleAddHom_apply, hf0, hf1, hf2]
  abel

noncomputable def sqTri1 : C(stdSimplex ℝ (Fin 3), I × I) :=
  ⟨fun s => (⟨s.1 2, s.2.1 2, by
      have h0 := s.2.1 0; have h1 := s.2.1 1
      have hsum : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using s.2.2
      linarith⟩,
    ⟨s.1 1 + s.1 2, by have := s.2.1 1; have := s.2.1 2; positivity, by
      have h0 := s.2.1 0
      have hsum : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using s.2.2
      linarith⟩),
    Continuous.prodMk
      (Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtype_val) _)
      (Continuous.subtype_mk (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)) _)⟩

noncomputable def sqTri2 : C(stdSimplex ℝ (Fin 3), I × I) :=
  ⟨fun s => (⟨s.1 1 + s.1 2, by have := s.2.1 1; have := s.2.1 2; positivity, by
      have h0 := s.2.1 0
      have hsum : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using s.2.2
      linarith⟩,
    ⟨s.1 2, s.2.1 2, by
      have h0 := s.2.1 0; have h1 := s.2.1 1
      have hsum : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using s.2.2
      linarith⟩),
    Continuous.prodMk
      (Continuous.subtype_mk (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)) _)
      (Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtype_val) _)⟩

lemma sq_bd2_rel {X : Type} [TopologicalSpace X] (H : C(I × I, X))
    {x00 x01 x10 x11 : X}
    (h00 : H (0, 0) = x00) (h01 : H (0, 1) = x01)
    (h10 : H (1, 0) = x10) (h11 : H (1, 1) = x11) :
    let p0 : Path x00 x01 := ⟨⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, h00, h01⟩
    let p1 : Path x10 x11 := ⟨⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, h10, h11⟩
    let q0 : Path x00 x10 := ⟨⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h00, h10⟩
    let q1 : Path x01 x11 := ⟨⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h01, h11⟩
    (Finsupp.single (simplex1OfPath q1) 1 + Finsupp.single (simplex1OfPath p0) 1) -
      (Finsupp.single (simplex1OfPath p1) 1 + Finsupp.single (simplex1OfPath q0) 1) ∈
      AddMonoidHom.range (bd2 X) := by
  let τ1 : C(stdSimplex ℝ (Fin 3), X) := H.comp sqTri1
  let τ2 : C(stdSimplex ℝ (Fin 3), X) := H.comp sqTri2
  let diag : Path x00 x11 :=
    { toFun := fun t => H (t, t)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_id)
      source' := h00
      target' := h11 }
  let p0 : Path x00 x01 := ⟨⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, h00, h01⟩
  let p1 : Path x10 x11 := ⟨⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, h10, h11⟩
  let q0 : Path x00 x10 := ⟨⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h00, h10⟩
  let q1 : Path x01 x11 := ⟨⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h01, h11⟩
  have h10' : τ1.comp (faceMap2 0) = simplex1OfPath q1 := by
    ext s
    obtain ⟨_, ha, hb⟩ := faceMap2_0 s
    have hsum : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    simp only [τ1, ContinuousMap.comp_apply, sqTri1, simplex1OfPath, toSimplex1Map,
      ContinuousMap.coe_mk, toSimplex1, q1]
    congr 1; ext <;> simp [ha, hb, hsum]
  have h11' : τ1.comp (faceMap2 1) = simplex1OfPath diag := by
    ext s
    obtain ⟨_, ha, hb⟩ := faceMap2_1 s
    simp only [τ1, ContinuousMap.comp_apply, sqTri1, simplex1OfPath, toSimplex1Map,
      ContinuousMap.coe_mk, toSimplex1, diag]
    congr 1; ext <;> simp [ha, hb]
  have h12' : τ1.comp (faceMap2 2) = simplex1OfPath p0 := by
    ext s
    obtain ⟨_, ha, hb⟩ := faceMap2_2 s
    simp only [τ1, ContinuousMap.comp_apply, sqTri1, simplex1OfPath, toSimplex1Map,
      ContinuousMap.coe_mk, toSimplex1, p0]
    congr 1; ext <;> simp [ha, hb]
  have h20' : τ2.comp (faceMap2 0) = simplex1OfPath p1 := by
    ext s
    obtain ⟨_, ha, hb⟩ := faceMap2_0 s
    have hsum : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    simp only [τ2, ContinuousMap.comp_apply, sqTri2, simplex1OfPath, toSimplex1Map,
      ContinuousMap.coe_mk, toSimplex1, p1]
    congr 1; ext <;> simp [ha, hb, hsum]
  have h21' : τ2.comp (faceMap2 1) = simplex1OfPath diag := by
    ext s
    obtain ⟨_, ha, hb⟩ := faceMap2_1 s
    simp only [τ2, ContinuousMap.comp_apply, sqTri2, simplex1OfPath, toSimplex1Map,
      ContinuousMap.coe_mk, toSimplex1, diag]
    congr 1; ext <;> simp [ha, hb]
  have h22' : τ2.comp (faceMap2 2) = simplex1OfPath q0 := by
    ext s
    obtain ⟨_, ha, hb⟩ := faceMap2_2 s
    simp only [τ2, ContinuousMap.comp_apply, sqTri2, simplex1OfPath, toSimplex1Map,
      ContinuousMap.coe_mk, toSimplex1, q0]
    congr 1; ext <;> simp [ha, hb]
  refine ⟨Finsupp.single τ1 1 - Finsupp.single τ2 1, ?_⟩
  simp only [map_sub, bd2, Finsupp.liftAddHom_apply_single, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply, Finsupp.singleAddHom_apply,
    h10', h11', h12', h20', h21', h22']
  abel

lemma homotopy_mem_range_bd2 {X : Type} [TopologicalSpace X] {x y : X}
    {p q : Path x y} (H : p.Homotopy q) :
    Finsupp.single (simplex1OfPath p) 1 - Finsupp.single (simplex1OfPath q) 1 ∈
      AddMonoidHom.range (bd2 X) := by
  have h00 : H (0, 0) = x := (H.apply_zero 0).trans p.source
  have h01 : H (0, 1) = y := (H.apply_zero 1).trans p.target
  have h10 : H (1, 0) = x := (H.apply_one 0).trans q.source
  have h11 : H (1, 1) = y := (H.apply_one 1).trans q.target
  have hsq := sq_bd2_rel H.toContinuousMap h00 h01 h10 h11
  dsimp only at hsq
  have hp0 : (⟨⟨fun t => H.toContinuousMap (0, t),
      H.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h00, h01⟩ : Path x y) = p := by
    ext t; exact H.apply_zero t
  have hp1 : (⟨⟨fun t => H.toContinuousMap (1, t),
      H.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h10, h11⟩ : Path x y) = q := by
    ext t; exact H.apply_one t
  have hq0 : (⟨⟨fun s => H.toContinuousMap (s, 0),
      H.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h00, h10⟩ : Path x x) = Path.refl x := by
    ext s; exact (H.prop' s 0 (Or.inl rfl)).trans p.source
  have hq1 : (⟨⟨fun s => H.toContinuousMap (s, 1),
      H.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h01, h11⟩ : Path y y) = Path.refl y := by
    ext s; exact (H.prop' s 1 (Or.inr rfl)).trans p.target
  rw [hp0, hp1, hq0, hq1] at hsq
  have hcx := const_mem_range_bd2 x
  have hcy := const_mem_range_bd2 y
  have hres := AddSubgroup.add_mem _ hsq (AddSubgroup.sub_mem _ hcx hcy)
  convert hres using 1
  abel

lemma symm_mem_range_bd2 {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    Finsupp.single (simplex1OfPath p.symm) 1 + Finsupp.single (simplex1OfPath p) 1 ∈
      AddMonoidHom.range (bd2 X) := by
  obtain ⟨H⟩ := Path.Homotopic.trans_symm p
  have htrans := trans_mem_range_bd2 p p.symm
  have hhom := homotopy_mem_range_bd2 H
  have hcx := const_mem_range_bd2 x
  have hsub := AddSubgroup.sub_mem _ hhom htrans
  have hres := AddSubgroup.add_mem _ hsub hcx
  convert hres using 1
  abel

noncomputable def homologyOfLoop {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) : H₁ X :=
  classOfCycle X ⟨Finsupp.single (simplex1OfPath p) 1, by
    rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩

lemma homologyOfLoop_homotopy {X : Type} [TopologicalSpace X] {x : X} {p q : Path x x}
    (h : p.Homotopic q) : homologyOfLoop p = homologyOfLoop q := by
  obtain ⟨H⟩ := h
  obtain ⟨c, hc⟩ := homotopy_mem_range_bd2 H
  have hker_c : bd2 X c ∈ AddMonoidHom.ker (bd1 X) := by
    rw [hc, AddMonoidHom.mem_ker, map_sub, bd1_simplex1OfPath, bd1_simplex1OfPath]; abel
  have hcd := classOfCycle_bd2 X c hker_c
  have hsub : (⟨bd2 X c, hker_c⟩ : AddMonoidHom.ker (bd1 X)) =
      ⟨Finsupp.single (simplex1OfPath p) 1, by
        rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ -
      ⟨Finsupp.single (simplex1OfPath q) 1, by
        rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ := by
    ext; simp [hc]
  rw [hsub, map_sub, sub_eq_zero] at hcd
  exact hcd

noncomputable def hurewiczHom {X : Type} [TopologicalSpace X] (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (H₁ X) where
  toFun g := Multiplicative.ofAdd (Quotient.liftOn g.toPath homologyOfLoop fun _ _ h =>
    homologyOfLoop_homotopy h)
  map_one' := by
    obtain ⟨c, hc⟩ := const_mem_range_bd2 x₀
    have hker_c : bd2 X c ∈ AddMonoidHom.ker (bd1 X) := by
      rw [hc, AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]
    have hcd := classOfCycle_bd2 X c hker_c
    have heq : (⟨bd2 X c, hker_c⟩ : AddMonoidHom.ker (bd1 X)) =
        ⟨Finsupp.single (simplex1OfPath (Path.refl x₀)) 1, by
          rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ := by ext; simp [hc]
    rw [heq] at hcd
    change Multiplicative.ofAdd (homologyOfLoop (Path.refl x₀)) = 1
    change Multiplicative.ofAdd (classOfCycle X _) = 1
    rw [hcd, ofAdd_zero]
  map_mul' g1 g2 := by
    induction g1 using Quotient.inductionOn' with
    | h p1 =>
      induction g2 using Quotient.inductionOn' with
      | h p2 =>
        change Multiplicative.ofAdd (homologyOfLoop (p2.trans p1)) =
          Multiplicative.ofAdd (homologyOfLoop p1) * Multiplicative.ofAdd (homologyOfLoop p2)
        rw [← ofAdd_add]
        congr 1
        obtain ⟨c, hc⟩ := trans_mem_range_bd2 p2 p1
        have hker_c : bd2 X c ∈ AddMonoidHom.ker (bd1 X) := by
          rw [hc, AddMonoidHom.mem_ker, map_sub, map_sub, bd1_simplex1OfPath, bd1_simplex1OfPath,
            bd1_simplex1OfPath]; abel
        have hcd := classOfCycle_bd2 X c hker_c
        have hsub : (⟨bd2 X c, hker_c⟩ : AddMonoidHom.ker (bd1 X)) =
            ⟨Finsupp.single (simplex1OfPath (p2.trans p1)) 1, by
              rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ -
            ⟨Finsupp.single (simplex1OfPath p2) 1, by
              rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ -
            ⟨Finsupp.single (simplex1OfPath p1) 1, by
              rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ := by
          ext; simp [hc]
        rw [hsub, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at hcd
        change homologyOfLoop (p2.trans p1) = homologyOfLoop p1 + homologyOfLoop p2
        exact hcd

lemma hurewiczHom_surjective {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (hurewiczHom x₀) := by
  intro y
  obtain ⟨⟨c, hc⟩, hy⟩ := classOfCycle_surjective X (Multiplicative.toAdd y)
  let pathTo : ∀ x : X, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  let pathOfSimplex : C(stdSimplex ℝ (Fin 2), X) → Path x₀ x₀ := fun s_ =>
    let ps_ : Path (s_ (stdSimplex.vertex 0)) (s_ (stdSimplex.vertex 1)) :=
      { toFun := fun t => s_ (toSimplex1.symm t)
        continuous_toFun := s_.continuous.comp toSimplex1.symm.continuous
        source' := by
          have : toSimplex1.symm 0 = stdSimplex.vertex 0 := by
            rw [← toSimplex1_vertex_zero, toSimplex1.symm_apply_apply]
          rw [this]
        target' := by
          have : toSimplex1.symm 1 = stdSimplex.vertex 1 := by
            rw [← toSimplex1_vertex_one, toSimplex1.symm_apply_apply]
          rw [this] }
    ((pathTo _).trans ps_).trans (pathTo _).symm
  let g : FundamentalGroup X x₀ :=
    (c.support.toList.map fun s_ =>
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pathOfSimplex s_))) ^ (c s_)).prod
  refine ⟨g, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [← hy]
  have hprod_sum :
      Multiplicative.toAdd (hurewiczHom x₀ g) =
        ∑ s_ ∈ c.support,
          c s_ • Multiplicative.toAdd
            (hurewiczHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pathOfSimplex s_)))) := by
    change Multiplicative.toAdd (hurewiczHom x₀
      (c.support.toList.map fun s_ =>
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pathOfSimplex s_))) ^ (c s_)).prod) = _
    rw [map_list_prod]
    have htoAdd_list : ∀ L : List (C(stdSimplex ℝ (Fin 2), X)),
        Multiplicative.toAdd ((L.map fun s_ =>
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pathOfSimplex s_))) ^ (c s_)).map
            (hurewiczHom x₀)).prod =
        (L.map fun s_ =>
          c s_ • Multiplicative.toAdd
            (hurewiczHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pathOfSimplex s_))))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, toAdd_mul, map_zpow, toAdd_zpow, ih]
    rw [htoAdd_list, Finset.sum_map_toList]
  rw [hprod_sum]
  have hterm_mem : ∀ s_ : C(stdSimplex ℝ (Fin 2), X),
      Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1 - Finsupp.single s_ 1 -
        (Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 0)))) 1 -
          Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 1)))) 1) ∈
      AddMonoidHom.range (bd2 X) := by
    intro s_
    let ps_ : Path (s_ (stdSimplex.vertex 0)) (s_ (stdSimplex.vertex 1)) :=
      { toFun := fun t => s_ (toSimplex1.symm t)
        continuous_toFun := s_.continuous.comp toSimplex1.symm.continuous
        source' := by
          have : toSimplex1.symm 0 = stdSimplex.vertex 0 := by
            rw [← toSimplex1_vertex_zero, toSimplex1.symm_apply_apply]
          rw [this]
        target' := by
          have : toSimplex1.symm 1 = stdSimplex.vertex 1 := by
            rw [← toSimplex1_vertex_one, toSimplex1.symm_apply_apply]
          rw [this] }
    have hps_eq : simplex1OfPath ps_ = s_ := by
      ext x
      exact congrArg s_ (toSimplex1.symm_apply_apply x)
    have ht1 := trans_mem_range_bd2 ((pathTo _).trans ps_) (pathTo _).symm
    have ht2 := trans_mem_range_bd2 (pathTo (s_ (stdSimplex.vertex 0))) ps_
    have hs := symm_mem_range_bd2 (pathTo (s_ (stdSimplex.vertex 1)))
    have hsum := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ht1 ht2) hs
    rw [hps_eq] at hsum
    convert hsum using 1
    abel
  let diff : C(stdSimplex ℝ (Fin 2), X) →₀ ℤ :=
    ∑ s_ ∈ c.support, c s_ • (Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1 - Finsupp.single s_ 1)
  have hdiff_bd2 : diff ∈ AddMonoidHom.range (bd2 X) := by
    let Ψ : (X →₀ ℤ) →+ (C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) :=
      Finsupp.liftAddHom fun x => Finsupp.singleAddHom (simplex1OfPath (pathTo x))
    have hbd1_zero : Ψ (bd1 X c) = 0 := by
      rw [AddMonoidHom.mem_ker.mp hc, map_zero]
    have hc_sum : c = ∑ s_ ∈ c.support, c s_ • Finsupp.single s_ 1 := by
      conv_lhs => rw [← Finsupp.sum_single c]
      simp [Finsupp.sum, Finsupp.smul_single]
    have hΨ_eq : Ψ (bd1 X c) =
        ∑ s_ ∈ c.support, c s_ •
          (Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 1)))) 1 -
            Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 0)))) 1) := by
      conv_lhs => rw [hc_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun s_ _ => ?_
      rw [map_zsmul, map_zsmul]
      congr 1
      have hbd : bd1 X (Finsupp.single s_ (1 : ℤ)) =
          Finsupp.single (s_ (stdSimplex.vertex 1)) (1 : ℤ) -
            Finsupp.single (s_ (stdSimplex.vertex 0)) (1 : ℤ) := by
        simp [bd1]
      rw [hbd, map_sub]
      simp [Ψ]
    have hcomb : diff =
        ∑ s_ ∈ c.support, c s_ •
          (Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1 - Finsupp.single s_ 1 -
            (Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 0)))) 1 -
              Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 1)))) 1)) := by
      have hsub_zero : ∑ s_ ∈ c.support, c s_ •
          (Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 0)))) (1 : ℤ) -
            Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 1)))) (1 : ℤ)) = 0 := by
        have hneg : ∑ s_ ∈ c.support, c s_ •
            (Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 0)))) (1 : ℤ) -
              Finsupp.single (simplex1OfPath (pathTo (s_ (stdSimplex.vertex 1)))) (1 : ℤ)) = -(Ψ (bd1 X c)) := by
          rw [hΨ_eq, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s_ _ => ?_
          rw [← smul_neg, neg_sub]
        rw [hneg, hbd1_zero, neg_zero]
      simp only [zsmul_sub, Finset.sum_sub_distrib] at hsub_zero ⊢
      simp only [diff, zsmul_sub, Finset.sum_sub_distrib]
      rw [hsub_zero, sub_zero]
    rw [hcomb]
    exact AddSubgroup.sum_mem _ fun s_ _ => AddSubgroup.zsmul_mem _ (hterm_mem s_) _
  obtain ⟨c2, hc2⟩ := hdiff_bd2
  have hker_diff : diff ∈ AddMonoidHom.ker (bd1 X) := by
    rw [← hc2]; exact bd2_simplex1_mem_ker c2
  have hcd := classOfCycle_bd2 X c2 (by rw [hc2]; exact hker_diff)
  have hLHS : ∑ s_ ∈ c.support,
      c s_ • Multiplicative.toAdd
        (hurewiczHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pathOfSimplex s_)))) =
      classOfCycle X ⟨∑ s_ ∈ c.support, c s_ • Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1, by
        rw [AddMonoidHom.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun s_ _ => ?_
        rw [map_zsmul, bd1_simplex1OfPath, sub_self, smul_zero]⟩ := by
    have hsum_sub : (⟨∑ s_ ∈ c.support, c s_ • Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1, by
        rw [AddMonoidHom.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun s_ _ => ?_
        rw [map_zsmul, bd1_simplex1OfPath, sub_self, smul_zero]⟩ : AddMonoidHom.ker (bd1 X)) =
        ∑ s_ ∈ c.support, c s_ • (⟨Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1, by
          rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ : AddMonoidHom.ker (bd1 X)) := by
      apply Subtype.ext
      simp
    rw [hsum_sub, map_sum]
    refine Finset.sum_congr rfl fun s_ _ => ?_
    rw [map_zsmul]
    rfl
  rw [hLHS]
  have hdiff_split : (⟨bd2 X c2, by rw [hc2]; exact hker_diff⟩ : AddMonoidHom.ker (bd1 X)) =
      ⟨∑ s_ ∈ c.support, c s_ • Finsupp.single (simplex1OfPath (pathOfSimplex s_)) 1, by
        rw [AddMonoidHom.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun s_ _ => ?_
        rw [map_zsmul, bd1_simplex1OfPath, sub_self, smul_zero]⟩ - ⟨c, hc⟩ := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, hc2, diff, zsmul_sub, Finset.sum_sub_distrib]
    have hB : ∑ s_ ∈ c.support, c s_ • Finsupp.single s_ (1 : ℤ) = c := by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.sum_single c
    rw [hB]
  rw [hdiff_split, map_sub, sub_eq_zero] at hcd
  exact hcd

end Hurewicz

section MainProof

lemma det_cos_add_sin (J : Matrix (Fin 2) (Fin 2) ℝ) (htr : J 0 0 + J 1 1 = 0)
    (hdet : J.det = 1) (θ : ℝ) :
    (Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • J).det = 1 := by
  rw [Matrix.det_fin_two]
  have hd : J 0 0 * J 1 1 - J 0 1 * J 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
    smul_eq_mul, mul_one, mul_zero, zero_add]
  linear_combination hcs + Real.cos θ * Real.sin θ * htr + Real.sin θ ^ 2 * hd

noncomputable def ellPath (J : Matrix (Fin 2) (Fin 2) ℝ) (htr : J 0 0 + J 1 1 = 0)
    (hdet : J.det = 1) (φ : ℝ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hM : M.1 = Real.cos φ • 1 + Real.sin φ • J) :
    Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) M where
  toFun t := ⟨Real.cos (φ * t) • 1 + Real.sin (φ * t) • J, det_cos_add_sin J htr hdet (φ * t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.add ?_ ?_
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const
  source' := by
    apply Subtype.ext
    simp
  target' := by
    apply Subtype.ext
    simpa using hM.symm

noncomputable def Jb1 : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / Real.sqrt 3) • (b1.1 - (1 / 2 : ℝ) • 1)

noncomputable def Jb2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / Real.sqrt 3) • (b2.1 - (1 / 2 : ℝ) • 1)

lemma a1_tr : a1.1 0 0 + a1.1 1 1 = 0 := by
  simp [a1, slOfCoords, matOfCoords]

lemma a2_tr : a2.1 0 0 + a2.1 1 1 = 0 := by
  simp [a2, slOfCoords, matOfCoords]

lemma Jb1_tr : Jb1 0 0 + Jb1 1 1 = 0 := by
  simp [Jb1, b1, slOfCoords, matOfCoords]

lemma Jb2_tr : Jb2 0 0 + Jb2 1 1 = 0 := by
  simp [Jb2, b2, slOfCoords, matOfCoords]

lemma Jb1_det : Jb1.det = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [Jb1, b1, slOfCoords, matOfCoords, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply_eq, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring_nf
  simp only [h2, h3]
  norm_num

lemma Jb2_det : Jb2.det = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [Jb2, b2, slOfCoords, matOfCoords, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply_eq, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring_nf
  simp only [h2, h3]
  norm_num

lemma Jb1_eq : Jb1 = !![0, 1 + Real.sqrt 2; 1 - Real.sqrt 2, 0] := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jb1, b1, slOfCoords, matOfCoords] <;> field_simp [hs3]

lemma Jb2_eq : Jb2 = !![0, 1 - Real.sqrt 2; 1 + Real.sqrt 2, 0] := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jb2, b2, slOfCoords, matOfCoords] <;> field_simp [hs3] <;> ring
noncomputable def pathNeg1 : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) (-1) where
  toFun t := rot (Real.pi * t)
  continuous_toFun := continuous_rot.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp [rot_zero]
  target' := by simp [rot_pi]

noncomputable def pathA1 : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) a1 :=
  ellPath a1.1 a1_tr a1.2 (Real.pi / 2) a1 (by simp)

noncomputable def pathA2 : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) a2 :=
  ellPath a2.1 a2_tr a2.2 (Real.pi / 2) a2 (by simp)

noncomputable def pathB1 : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) b1 :=
  ellPath Jb1 Jb1_tr Jb1_det (Real.pi / 3) b1 (by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Jb1, smul_sub, smul_smul] <;> field_simp <;> ring)

noncomputable def pathB2 : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) b2 :=
  ellPath Jb2 Jb2_tr Jb2_det (Real.pi / 3) b2 (by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Jb2, smul_sub, smul_smul] <;> field_simp <;> ring)

lemma neg1_mem_Gamma : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) ∈ Gamma := by
  have ha1sq : a1 * a1 = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [a1, slOfCoords]
    rw [mul_matOfCoords]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]
  rw [← ha1sq]
  exact Gamma.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

lemma a1_sq : a1 * a1 = -1 := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; simp only [a1, slOfCoords]
  rw [mul_matOfCoords]; ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]

lemma a2_sq : a2 * a2 = -1 := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; simp only [a2, slOfCoords]
  rw [mul_matOfCoords]; ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]

lemma b1_cube : b1 * (b1 * b1) = -1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [b1, slOfCoords]
  rw [mul_matOfCoords, mul_matOfCoords]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]

lemma b2_cube : b2 * (b2 * b2) = -1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [b2, slOfCoords]
  rw [mul_matOfCoords, mul_matOfCoords]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]

lemma b1_mul_a1 : b1 * a1 = a2 * b2 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [b1, a1, a2, b2, slOfCoords]
  rw [mul_matOfCoords, mul_matOfCoords]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]

lemma b2_mul_a1 : b2 * a1 = a2 * b1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [b1, a1, a2, b2, slOfCoords]
  rw [mul_matOfCoords, mul_matOfCoords]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matOfCoords]

noncomputable def leftMulPath (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {h : Matrix.SpecialLinearGroup (Fin 2) ℝ} (P : Path 1 h) : Path g (g * h) where
  toFun t := g * P t
  continuous_toFun := (continuous_const_mul g).comp P.continuous
  source' := by simp
  target' := by simp

noncomputable def loopOfSLPath {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hg : g ∈ Gamma)
    (P : Path 1 g) :
    Path (QuotientGroup.mk 1 : Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma)
      (QuotientGroup.mk 1) :=
  (P.map QuotientGroup.continuous_mk).cast rfl (by
    rw [QuotientGroup.eq]
    simpa using Gamma.inv_mem hg)

lemma homologyOfLoop_loopOfSLPath_trans {g1 g2 : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hg1 : g1 ∈ Gamma) (hg2 : g2 ∈ Gamma) (P1 : Path 1 g1) (P2 : Path 1 g2) :
    homologyOfLoop (loopOfSLPath (Gamma.mul_mem hg1 hg2) (P1.trans (leftMulPath g1 P2))) =
      homologyOfLoop (loopOfSLPath hg1 P1) + homologyOfLoop (loopOfSLPath hg2 P2) := by
  let X := Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma
  let H : C(I × I, X) :=
    ⟨fun st => QuotientGroup.mk (P1 st.1 * P2 st.2),
      QuotientGroup.continuous_mk.comp
        ((P1.continuous.comp continuous_fst).mul (P2.continuous.comp continuous_snd))⟩
  have h00 : H (0, 0) = QuotientGroup.mk 1 := by simp [H]
  have h01 : H (0, 1) = QuotientGroup.mk 1 := by
    simp only [H, ContinuousMap.coe_mk, P1.source, P2.target, one_mul]
    rw [QuotientGroup.eq]; simpa using Gamma.inv_mem hg2
  have h10 : H (1, 0) = QuotientGroup.mk 1 := by
    simp only [H, ContinuousMap.coe_mk, P1.target, P2.source, mul_one]
    rw [QuotientGroup.eq]; simpa using Gamma.inv_mem hg1
  have h11 : H (1, 1) = QuotientGroup.mk 1 := by
    simp only [H, ContinuousMap.coe_mk, P1.target, P2.target]
    rw [QuotientGroup.eq]; simpa using Gamma.inv_mem (Gamma.mul_mem hg1 hg2)
  have hsq := sq_bd2_rel H h00 h01 h10 h11
  have hp0 : (⟨⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h00, h01⟩ : Path (QuotientGroup.mk 1 : X) (QuotientGroup.mk 1)) = loopOfSLPath hg2 P2 := by
    ext t; simp [H, loopOfSLPath]
  let Q2 := ((leftMulPath g1 P2).map QuotientGroup.continuous_mk).cast
    (by rw [QuotientGroup.eq, inv_one, one_mul]; exact hg1)
    (by rw [QuotientGroup.eq, inv_one, one_mul]; exact Gamma.mul_mem hg1 hg2)
  have hp1 : (⟨⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h10, h11⟩ : Path (QuotientGroup.mk 1 : X) (QuotientGroup.mk 1)) = Q2 := by
    ext t; simp [H, leftMulPath, Q2]
  have hq0 : (⟨⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h00, h10⟩ : Path (QuotientGroup.mk 1 : X) (QuotientGroup.mk 1)) = loopOfSLPath hg1 P1 := by
    ext s; simp [H, loopOfSLPath]
  have hq1 : (⟨⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h01, h11⟩ : Path (QuotientGroup.mk 1 : X) (QuotientGroup.mk 1)) = loopOfSLPath hg1 P1 := by
    ext s
    dsimp [H, loopOfSLPath]
    rw [P2.target, Path.map_coe, Function.comp_apply, QuotientGroup.eq]
    simp [_root_.mul_inv_rev, mul_assoc, Gamma.inv_mem hg2]
  rw [hp0, hp1, hq0, hq1] at hsq
  have hcast_eq :
      loopOfSLPath (Gamma.mul_mem hg1 hg2) (P1.trans (leftMulPath g1 P2)) =
        (loopOfSLPath hg1 P1).trans Q2 := by
    ext t
    simp only [loopOfSLPath, Q2, Path.cast_coe, Path.map_trans, Path.trans_apply, Path.map_coe,
      Function.comp_apply]
  rw [hcast_eq]
  have htrans := trans_mem_range_bd2 (loopOfSLPath hg1 P1) Q2
  have hdiff := AddSubgroup.sub_mem _ htrans hsq
  obtain ⟨c, hc⟩ := hdiff
  have hcd := classOfCycle_bd2 X c (bd2_simplex1_mem_ker c)
  let zT : AddMonoidHom.ker (bd1 X) :=
    ⟨Finsupp.single (simplex1OfPath ((loopOfSLPath hg1 P1).trans Q2)) 1, by
      rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩
  let z1 : AddMonoidHom.ker (bd1 X) :=
    ⟨Finsupp.single (simplex1OfPath (loopOfSLPath hg1 P1)) 1, by
      rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩
  let z2 : AddMonoidHom.ker (bd1 X) :=
    ⟨Finsupp.single (simplex1OfPath (loopOfSLPath hg2 P2)) 1, by
      rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩
  have hsplit : (⟨bd2 X c, bd2_simplex1_mem_ker c⟩ : AddMonoidHom.ker (bd1 X)) =
      zT - z1 - z2 := by
    apply Subtype.ext
    change bd2 X c = (zT : C(stdSimplex ℝ (Fin 2), X) →₀ ℤ) - z1 - z2
    rw [hc]
    dsimp [zT, z1, z2]
    abel
  rw [hsplit, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at hcd
  change homologyOfLoop ((loopOfSLPath hg1 P1).trans Q2) =
    homologyOfLoop (loopOfSLPath hg2 P2) + homologyOfLoop (loopOfSLPath hg1 P1) at hcd
  rw [hcd, add_comm]

lemma halfplane_lift (P : C(I, Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (u v : ℝ) (huv : 0 < u ^ 2 + v ^ 2) (α₀ : ℝ)
    (hα₀ : Circle.exp α₀ = ⟨⟨u / Real.sqrt (u ^ 2 + v ^ 2), v / Real.sqrt (u ^ 2 + v ^ 2)⟩, by
      have hN2 : Real.sqrt (u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv.le
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
      have hs : u / Real.sqrt (u ^ 2 + v ^ 2) * (u / Real.sqrt (u ^ 2 + v ^ 2)) +
          v / Real.sqrt (u ^ 2 + v ^ 2) * (v / Real.sqrt (u ^ 2 + v ^ 2)) = 1 := by
        have : u / Real.sqrt (u ^ 2 + v ^ 2) * (u / Real.sqrt (u ^ 2 + v ^ 2)) +
            v / Real.sqrt (u ^ 2 + v ^ 2) * (v / Real.sqrt (u ^ 2 + v ^ 2)) =
            (u ^ 2 + v ^ 2) / Real.sqrt (u ^ 2 + v ^ 2) ^ 2 := by ring
        rw [this, hN2, div_self huv.ne']
      rw [hs, Real.sqrt_one]⟩)
    (hpos : ∀ t : I, 0 < u * (P t).1 0 0 + v * (P t).1 1 0)
    (θ : C(I, ℝ)) (hlift : ∀ t : I, Circle.exp (θ t) = projCircle (P t))
    (h0 : θ 0 ∈ Set.Ioo (α₀ - Real.pi / 2) (α₀ + Real.pi / 2)) :
    ∀ t : I, θ t ∈ Set.Ioo (α₀ - Real.pi / 2) (α₀ + Real.pi / 2) := by
  have hcos_pos : ∀ t : I, 0 < Real.cos (θ t - α₀) := by
    intro t
    have hmul : Circle.exp (θ t - α₀) = projCircle (P t) * (Circle.exp α₀)⁻¹ := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hlift t]
    have hre : (Circle.exp (θ t - α₀) : ℂ).re = Real.cos (θ t - α₀) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [← hre, hmul]
    have hr_pos : 0 < Real.sqrt ((P t).1 0 0 ^ 2 + (P t).1 1 0 ^ 2) :=
      Real.sqrt_pos.mpr (sl2_col0_pos (P t))
    have hN_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr huv
    have hre_proj : (projCircle (P t) : ℂ).re =
        (P t).1 0 0 / Real.sqrt ((P t).1 0 0 ^ 2 + (P t).1 1 0 ^ 2) := rfl
    have him_proj : (projCircle (P t) : ℂ).im =
        (P t).1 1 0 / Real.sqrt ((P t).1 0 0 ^ 2 + (P t).1 1 0 ^ 2) := rfl
    have hre_mul : ∀ a b : Circle,
        ((a * b⁻¹ : Circle) : ℂ).re = (a : ℂ).re * (b : ℂ).re + (a : ℂ).im * (b : ℂ).im := by
      intro a b
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre_mul, hα₀, hre_proj, him_proj]
    dsimp
    have heq : (P t).1 0 0 / Real.sqrt ((P t).1 0 0 ^ 2 + (P t).1 1 0 ^ 2) *
          (u / Real.sqrt (u ^ 2 + v ^ 2)) +
        (P t).1 1 0 / Real.sqrt ((P t).1 0 0 ^ 2 + (P t).1 1 0 ^ 2) *
          (v / Real.sqrt (u ^ 2 + v ^ 2)) =
        (u * (P t).1 0 0 + v * (P t).1 1 0) /
          (Real.sqrt ((P t).1 0 0 ^ 2 + (P t).1 1 0 ^ 2) * Real.sqrt (u ^ 2 + v ^ 2)) := by
      ring
    rw [heq]
    exact div_pos (hpos t) (mul_pos hr_pos hN_pos)
  have hne_top : ∀ t : I, θ t ≠ α₀ + Real.pi / 2 := by
    intro t ht
    have hc := hcos_pos t
    rw [ht, add_sub_cancel_left, Real.cos_pi_div_two] at hc
    exact lt_irrefl 0 hc
  have hne_bot : ∀ t : I, θ t ≠ α₀ - Real.pi / 2 := by
    intro t ht
    have hc := hcos_pos t
    rw [ht, sub_sub_cancel_left, Real.cos_neg, Real.cos_pi_div_two] at hc
    exact lt_irrefl 0 hc
  intro t
  have h_gt : α₀ - Real.pi / 2 < θ t := by
    by_contra hle
    have hle' : θ t ≤ α₀ - Real.pi / 2 := not_lt.mp hle
    have hne := hne_bot t
    have hlt : θ t < α₀ - Real.pi / 2 := lt_of_le_of_ne hle' hne
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 θ.continuous ⟨hlt.le, h0.1.le⟩
    exact hne_bot s hs
  have h_lt : θ t < α₀ + Real.pi / 2 := by
    by_contra hge
    have hge' : α₀ + Real.pi / 2 ≤ θ t := not_lt.mp hge
    have hne := hne_top t
    have hgt : α₀ + Real.pi / 2 < θ t := lt_of_le_of_ne hge' hne.symm
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t θ.continuous ⟨h0.2.le, hgt.le⟩
    exact hne_top s hs
  exact ⟨h_gt, h_lt⟩

lemma circle_exp_eq_of_near {θ α : ℝ} (h1 : Circle.exp θ = Circle.exp α)
    (h2 : |θ - α| < 2 * Real.pi) : θ = α := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  have hm0 : m = 0 := by
    by_contra hne
    have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hsub : |θ - α| = |(m : ℝ)| * (2 * Real.pi) := by
      rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    nlinarith [Real.pi_pos]
  rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]

noncomputable def liftSLPath {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (P : Path 1 g) : C(I, ℝ) :=
  Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath
    ⟨projCircle ∘ P, continuous_projCircle.comp P.continuous⟩ 0 (by simp [projCircle_one])

lemma liftSLPath_zero {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (P : Path 1 g) :
    liftSLPath P 0 = 0 :=
  Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_zero ..

lemma liftSLPath_lifts {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (P : Path 1 g) (t : I) :
    Circle.exp (liftSLPath P t) = projCircle (P t) :=
  congr_fun (Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_lifts ..) t

lemma liftSLPath_congr_fun {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (P₁ : Path 1 g₁) (P₂ : Path 1 g₂) (h : ∀ t : I, P₁ t = P₂ t) (t : I) :
    liftSLPath P₁ t = liftSLPath P₂ t := by
  unfold liftSLPath
  have hfun : (⟨projCircle ∘ P₁, continuous_projCircle.comp P₁.continuous⟩ : C(I, Circle)) =
      ⟨projCircle ∘ P₂, continuous_projCircle.comp P₂.continuous⟩ := by
    ext s; simp [h s]
  have hd : ∀ (γ₁ γ₂ : C(I, Circle)) (h₁ : γ₁ 0 = Circle.exp 0) (h₂ : γ₂ 0 = Circle.exp 0),
      γ₁ = γ₂ →
      Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ₁ 0 h₁ =
      Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ₂ 0 h₂ := by
    rintro γ _ h₁ h₂ rfl; rfl
  exact congrArg (fun φ : C(I, ℝ) => φ t) (hd _ _ _ _ hfun)

noncomputable def liftSLPathFrom
    (P : C(I, Matrix.SpecialLinearGroup (Fin 2) ℝ)) (α : ℝ)
    (hα : Circle.exp α = projCircle (P 0)) : C(I, ℝ) :=
  Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath
    ⟨projCircle ∘ P, continuous_projCircle.comp P.continuous⟩ α hα.symm

lemma liftSLPathFrom_zero
    (P : C(I, Matrix.SpecialLinearGroup (Fin 2) ℝ)) (α : ℝ)
    (hα : Circle.exp α = projCircle (P 0)) : liftSLPathFrom P α hα 0 = α :=
  Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_zero ..

lemma liftSLPathFrom_lifts
    (P : C(I, Matrix.SpecialLinearGroup (Fin 2) ℝ)) (α : ℝ)
    (hα : Circle.exp α = projCircle (P 0)) (t : I) :
    Circle.exp (liftSLPathFrom P α hα t) = projCircle (P t) :=
  congr_fun (Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_lifts ..) t

lemma liftSLPathFrom_congr_alpha
    (P : C(I, Matrix.SpecialLinearGroup (Fin 2) ℝ))
    {α₁ α₂ : ℝ} (h₁ : Circle.exp α₁ = projCircle (P 0))
    (h₂ : Circle.exp α₂ = projCircle (P 0)) (hα : α₁ = α₂) (t : I) :
    liftSLPathFrom P α₁ h₁ t = liftSLPathFrom P α₂ h₂ t := by
  subst hα; rfl

lemma liftSLPath_trans {g1 g2 : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (P1 : Path 1 g1) (P2 : Path g1 g2) :
    liftSLPath (P1.trans P2) 1 = liftSLPathFrom P2.toContinuousMap (liftSLPath P1 1)
      (by rw [liftSLPath_lifts P1 1, P1.target, Path.coe_toContinuousMap, P2.source]) 1 := by
  have htrans := Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_trans
    (e := (0 : ℝ)) (by simp [projCircle_one])
    (P1.map continuous_projCircle) (P2.map continuous_projCircle)
  have h1 := congrArg (fun φ : C(I, ℝ) => φ 1) htrans
  have h0 : (⟨projCircle ∘ (P1.trans P2), continuous_projCircle.comp (P1.trans P2).continuous⟩ :
      C(I, Circle)) = ↑((P1.map continuous_projCircle).trans (P2.map continuous_projCircle)) := by
    ext t; simp [Path.trans_apply]; split_ifs <;> rfl
  have hl1 : Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath
      ↑((P1.map continuous_projCircle).trans (P2.map continuous_projCircle))
      0 (by simp [projCircle_one]) 1 = liftSLPath (P1.trans P2) 1 := by
    unfold liftSLPath
    have hd : ∀ (γ₁ γ₂ : C(I, Circle)) (h₁ : γ₁ 0 = Circle.exp 0) (h₂ : γ₂ 0 = Circle.exp 0),
        γ₁ = γ₂ →
        Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ₁ 0 h₁ =
        Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ₂ 0 h₂ := by
      rintro γ _ h₁ h₂ rfl; rfl
    exact congrArg (fun f : C(I, ℝ) => f 1) (hd _ _ _ _ h0.symm)
  rw [← hl1, h1]
  exact Path.target _

lemma liftSLPathFrom_trans {g0 g1 g2 : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (P1 : Path g0 g1) (P2 : Path g1 g2) (α : ℝ)
    (hα : Circle.exp α = projCircle ((P1.trans P2).toContinuousMap 0))
    (hα1 : Circle.exp α = projCircle (P1.toContinuousMap 0)) :
    liftSLPathFrom (P1.trans P2).toContinuousMap α hα 1 =
      liftSLPathFrom P2.toContinuousMap (liftSLPathFrom P1.toContinuousMap α hα1 1)
        (by rw [liftSLPathFrom_lifts P1.toContinuousMap α hα1 1]
            simp only [Path.coe_toContinuousMap, P1.target, P2.source]) 1 := by
  have h0 : (⟨projCircle ∘ (P1.trans P2).toContinuousMap,
      continuous_projCircle.comp (P1.trans P2).toContinuousMap.continuous⟩ :
      C(I, Circle)) = ↑((P1.map continuous_projCircle).trans (P2.map continuous_projCircle)) := by
    ext t; simp [Path.trans_apply]; split_ifs <;> rfl
  have htrans := Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath_trans
    (e := α) (by simpa [Path.coe_toContinuousMap] using hα1.symm)
    (P1.map continuous_projCircle) (P2.map continuous_projCircle)
  have h1 := congrArg (fun φ : C(I, ℝ) => φ 1) htrans
  have hl1 : Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath
      ↑((P1.map continuous_projCircle).trans (P2.map continuous_projCircle))
      α (by simpa [Path.coe_toContinuousMap] using hα1.symm) 1 =
      liftSLPathFrom (P1.trans P2).toContinuousMap α hα 1 := by
    unfold liftSLPathFrom
    have hd : ∀ (γ₁ γ₂ : C(I, Circle)) (h₁ : γ₁ 0 = Circle.exp α) (h₂ : γ₂ 0 = Circle.exp α),
        γ₁ = γ₂ →
        Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ₁ α h₁ =
        Circle.isAddQuotientCoveringMap_exp.isCoveringMap.liftPath γ₂ α h₂ := by
      rintro γ _ h₁ h₂ rfl; rfl
    exact congrArg (fun f : C(I, ℝ) => f 1) (hd _ _ _ _ h0.symm)
  rw [← hl1, h1]
  exact Path.target _

lemma liftSLPath_trans_assoc {g1 g2 g3 : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (P1 : Path 1 g1) (P2 : Path g1 g2) (P3 : Path g2 g3) :
    liftSLPath (P1.trans (P2.trans P3)) 1 =
      liftSLPathFrom P3.toContinuousMap (liftSLPath (P1.trans P2) 1)
        (by rw [liftSLPath_lifts (P1.trans P2) 1]
            simp only [Path.coe_toContinuousMap, (P1.trans P2).target, P3.source]) 1 := by
  have h1 : liftSLPath (P1.trans (P2.trans P3)) 1 =
      liftSLPathFrom P3.toContinuousMap
        (liftSLPathFrom P2.toContinuousMap (liftSLPath P1 1)
          (by rw [liftSLPath_lifts P1 1]; simp only [Path.coe_toContinuousMap, P1.target, P2.source]) 1)
        (by rw [liftSLPathFrom_lifts P2.toContinuousMap _ _ 1]
            simp only [Path.coe_toContinuousMap, P2.target, P3.source]) 1 := by
    rw [liftSLPath_trans]
    exact liftSLPathFrom_trans P2 P3 (liftSLPath P1 1) _ _
  have hd : ∀ (α₁ α₂ : ℝ) (h₁ : Circle.exp α₁ = projCircle (P3.toContinuousMap 0))
      (h₂ : Circle.exp α₂ = projCircle (P3.toContinuousMap 0)),
      α₁ = α₂ → liftSLPathFrom P3.toContinuousMap α₁ h₁ 1 = liftSLPathFrom P3.toContinuousMap α₂ h₂ 1 := by
    rintro α _ h₁ h₂ rfl; rfl
  exact h1.trans (hd _ _ _ _ (liftSLPath_trans P1 P2).symm)

lemma sl_rel_homology_eq {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hg : g ∈ Gamma)
    (P1 P2 : Path 1 g) (k : ℤ) (hk : liftSLPath P1 1 - liftSLPath P2 1 = (k : ℝ) * (2 * Real.pi)) :
    homologyOfLoop (loopOfSLPath hg P1) =
      homologyOfLoop (loopOfSLPath hg P2) + k • homologyOfLoop (loopOfSLPath Gamma.one_mem zLoop) := by
  let L : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 := P1.trans P2.symm
  let θL : C(I, ℝ) :=
    ⟨fun t => if (t : ℝ) ≤ 1 / 2 then liftSLPath P1 (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)))
      else liftSLPath P2 (Set.projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ))) + (k : ℝ) * (2 * Real.pi),
      by
        refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
        · exact (liftSLPath P1).continuous.comp
            (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val))
        · exact ((liftSLPath P2).continuous.comp
            (continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)))).add
            continuous_const
        · intro t ht
          have hp1 : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) = 1 := by
            ext; simp [ht]
          have hp2 : Set.projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ)) = 1 := by
            ext; simp [ht]; norm_num
          rw [hp1, hp2, ← hk]
          ring⟩
  have hθL0 : θL 0 = 0 := by
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hz0 : Set.projIcc 0 1 zero_le_one (2 * (0 : ℝ)) = 0 := by
      ext; simp
    simp only [θL, ContinuousMap.coe_mk, Set.Icc.coe_zero, h0, ↓reduceIte, hz0]
    exact liftSLPath_zero P1
  have hθL1 : θL 1 = (k : ℝ) * (2 * Real.pi) := by
    have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have hz1 : Set.projIcc 0 1 zero_le_one (2 - 2 * (1 : ℝ)) = 0 := by
      ext; simp
    simp only [θL, ContinuousMap.coe_mk, Set.Icc.coe_one, h1, ↓reduceIte, hz1, liftSLPath_zero P2,
      zero_add]
  have hL_lift : ∀ t : I, Circle.exp (θL t) = projCircle (L t) := by
    intro t
    dsimp [θL, L]
    rw [Path.trans_apply]
    split_ifs with h
    · rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
      exact liftSLPath_lifts P1 _
    · rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      have hidx : Set.projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ)) =
          unitInterval.symm ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [not_le.mp h, t.2.2]⟩ := by
        rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.2], by linarith [not_le.mp h]⟩]
        ext; dsimp [unitInterval.symm]; ring
      rw [hidx, Path.symm_apply]
      exact liftSLPath_lifts P2 _
  have hL_eq : FundamentalGroup.fromPath ⟦L⟧ = zGen ^ k :=
    fundamentalGroup_SL2_loop_eq_zGen_pow L θL hθL0 k hθL1 hL_lift
  have hP1_hom : (loopOfSLPath hg P1).Homotopic ((loopOfSLPath Gamma.one_mem L).trans (loopOfSLPath hg P2)) := by
    have hSL : P1.Homotopic (L.trans P2) :=
      (((Path.Homotopic.trans_assoc P1 P2.symm P2).trans
        ((Path.Homotopic.refl P1).hcomp (Path.Homotopic.symm_trans P2))).trans
        (Path.Homotopic.trans_refl P1)).symm
    have hM := (hSL.map ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩).pathCast
      (x₂ := QuotientGroup.mk 1) (x₃ := QuotientGroup.mk 1) rfl
      (by
        dsimp only [ContinuousMap.coe_mk]
        rw [QuotientGroup.eq, inv_one, one_mul]
        exact hg)
    have hR : ((L.trans P2).map QuotientGroup.continuous_mk).cast rfl
        (by
          rw [QuotientGroup.eq, inv_one, one_mul]
          exact hg) =
        (loopOfSLPath Gamma.one_mem L).trans (loopOfSLPath hg P2) := by
      ext t
      simp only [loopOfSLPath, Path.cast_coe, Path.map_trans, Path.trans_apply, Path.map_coe,
        Function.comp_apply]
    exact hR ▸ hM
  rw [homologyOfLoop_homotopy hP1_hom]
  obtain ⟨c, hc⟩ := trans_mem_range_bd2 (loopOfSLPath Gamma.one_mem L) (loopOfSLPath hg P2)
  have hcd := classOfCycle_bd2 _ c (by
    rw [hc, AddMonoidHom.mem_ker, map_sub, map_sub, bd1_simplex1OfPath, bd1_simplex1OfPath,
      bd1_simplex1OfPath]; abel)
  have hsplit : (⟨bd2 _ c, by
      rw [hc, AddMonoidHom.mem_ker, map_sub, map_sub, bd1_simplex1OfPath, bd1_simplex1OfPath,
        bd1_simplex1OfPath]; abel⟩ : AddMonoidHom.ker (bd1 _)) =
      ⟨Finsupp.single (simplex1OfPath ((loopOfSLPath Gamma.one_mem L).trans (loopOfSLPath hg P2))) 1, by
        rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ -
      ⟨Finsupp.single (simplex1OfPath (loopOfSLPath Gamma.one_mem L)) 1, by
        rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ -
      ⟨Finsupp.single (simplex1OfPath (loopOfSLPath hg P2)) 1, by
        rw [AddMonoidHom.mem_ker, bd1_simplex1OfPath, sub_self]⟩ := by
    apply Subtype.ext
    change bd2 _ c = _
    simp only [AddSubgroup.coe_sub, hc]
  rw [hsplit, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at hcd
  have hL_hom : homologyOfLoop (loopOfSLPath Gamma.one_mem L) =
      k • homologyOfLoop (loopOfSLPath Gamma.one_mem zLoop) := by
    let mapMk : FundamentalGroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 →*
        FundamentalGroup (Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma) (QuotientGroup.mk 1) :=
      FundamentalGroup.map ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ 1
    have hmap : hurewiczHom (QuotientGroup.mk 1) (mapMk (FundamentalGroup.fromPath ⟦L⟧)) =
        hurewiczHom (QuotientGroup.mk 1) (mapMk (zGen ^ k)) := by rw [hL_eq]
    rw [map_zpow, map_zpow] at hmap
    apply Multiplicative.toAdd.injective
    have hloop_L : loopOfSLPath Gamma.one_mem L = L.map QuotientGroup.continuous_mk := by ext t; rfl
    have hloop_z : loopOfSLPath Gamma.one_mem zLoop = zLoop.map QuotientGroup.continuous_mk := by ext t; rfl
    have hmk : ∀ P : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1,
        mapMk (FundamentalGroup.fromPath ⟦P⟧) =
          FundamentalGroup.fromPath ⟦P.map QuotientGroup.continuous_mk⟧ := fun P => rfl
    have h1 : Multiplicative.toAdd (hurewiczHom (QuotientGroup.mk 1) (mapMk (FundamentalGroup.fromPath ⟦L⟧))) =
        homologyOfLoop (loopOfSLPath Gamma.one_mem L) := by
      rw [hmk L, hloop_L]; rfl
    have h2 : Multiplicative.toAdd (hurewiczHom (QuotientGroup.mk 1) (mapMk zGen) ^ k) =
        k • homologyOfLoop (loopOfSLPath Gamma.one_mem zLoop) := by
      rw [toAdd_zpow, zGen, hmk zLoop, hloop_z]; rfl
    rw [← h1, ← h2]
    exact congrArg Multiplicative.toAdd hmap
  change homologyOfLoop ((loopOfSLPath Gamma.one_mem L).trans (loopOfSLPath hg P2)) =
    homologyOfLoop (loopOfSLPath hg P2) + homologyOfLoop (loopOfSLPath Gamma.one_mem L) at hcd
  rw [hcd, hL_hom]

lemma liftSLPath_halfplane {g : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (P : Path 1 g) (u v : ℝ) (huv : 0 < u ^ 2 + v ^ 2) (α₀ : ℝ)
    (hα₀ : Circle.exp α₀ = ⟨⟨u / Real.sqrt (u ^ 2 + v ^ 2), v / Real.sqrt (u ^ 2 + v ^ 2)⟩, by
      have hN2 : Real.sqrt (u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv.le
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
      have hs : u / Real.sqrt (u ^ 2 + v ^ 2) * (u / Real.sqrt (u ^ 2 + v ^ 2)) +
          v / Real.sqrt (u ^ 2 + v ^ 2) * (v / Real.sqrt (u ^ 2 + v ^ 2)) = 1 := by
        have : u / Real.sqrt (u ^ 2 + v ^ 2) * (u / Real.sqrt (u ^ 2 + v ^ 2)) +
            v / Real.sqrt (u ^ 2 + v ^ 2) * (v / Real.sqrt (u ^ 2 + v ^ 2)) =
            (u ^ 2 + v ^ 2) / Real.sqrt (u ^ 2 + v ^ 2) ^ 2 := by ring
        rw [this, hN2, div_self huv.ne']
      rw [hs, Real.sqrt_one]⟩)
    (hpos : ∀ t : I, 0 < u * (P t).1 0 0 + v * (P t).1 1 0)
    (h0 : (0 : ℝ) ∈ Set.Ioo (α₀ - Real.pi / 2) (α₀ + Real.pi / 2)) :
    liftSLPath P 1 ∈ Set.Ioo (α₀ - Real.pi / 2) (α₀ + Real.pi / 2) :=
  halfplane_lift P.toContinuousMap u v huv α₀ hα₀ hpos (liftSLPath P) (liftSLPath_lifts P)
    (by simpa [liftSLPath_zero P] using h0) 1

lemma liftSLPathFrom_halfplane
    (P : C(I, Matrix.SpecialLinearGroup (Fin 2) ℝ)) (u v : ℝ) (huv : 0 < u ^ 2 + v ^ 2) (α₀ : ℝ)
    (hα₀ : Circle.exp α₀ = ⟨⟨u / Real.sqrt (u ^ 2 + v ^ 2), v / Real.sqrt (u ^ 2 + v ^ 2)⟩, by
      have hN2 : Real.sqrt (u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv.le
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
      have hs : u / Real.sqrt (u ^ 2 + v ^ 2) * (u / Real.sqrt (u ^ 2 + v ^ 2)) +
          v / Real.sqrt (u ^ 2 + v ^ 2) * (v / Real.sqrt (u ^ 2 + v ^ 2)) = 1 := by
        have : u / Real.sqrt (u ^ 2 + v ^ 2) * (u / Real.sqrt (u ^ 2 + v ^ 2)) +
            v / Real.sqrt (u ^ 2 + v ^ 2) * (v / Real.sqrt (u ^ 2 + v ^ 2)) =
            (u ^ 2 + v ^ 2) / Real.sqrt (u ^ 2 + v ^ 2) ^ 2 := by ring
        rw [this, hN2, div_self huv.ne']
      rw [hs, Real.sqrt_one]⟩)
    (hpos : ∀ t : I, 0 < u * (P t).1 0 0 + v * (P t).1 1 0)
    (α : ℝ) (hα : Circle.exp α = projCircle (P 0))
    (h0 : α ∈ Set.Ioo (α₀ - Real.pi / 2) (α₀ + Real.pi / 2)) :
    liftSLPathFrom P α hα 1 ∈ Set.Ioo (α₀ - Real.pi / 2) (α₀ + Real.pi / 2) :=
  halfplane_lift P u v huv α₀ hα₀ hpos (liftSLPathFrom P α hα) (liftSLPathFrom_lifts P α hα)
    (by simpa [liftSLPathFrom_zero P α hα] using h0) 1

lemma exp_zero_vec : Circle.exp 0 = ⟨⟨1 / Real.sqrt (1 ^ 2 + 0 ^ 2), 0 / Real.sqrt (1 ^ 2 + 0 ^ 2)⟩, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]; simp⟩ := by
  apply Subtype.ext; apply Complex.ext <;> simp

lemma exp_pi_div_two_vec :
    Circle.exp (Real.pi / 2) = ⟨⟨0 / Real.sqrt (0 ^ 2 + 1 ^ 2), 1 / Real.sqrt (0 ^ 2 + 1 ^ 2)⟩, by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]; simp⟩ := by
  apply Subtype.ext; apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; simp
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; simp

lemma exp_neg_pi_div_two_vec :
    Circle.exp (-(Real.pi / 2)) = ⟨⟨0 / Real.sqrt (0 ^ 2 + (-1) ^ 2), (-1) / Real.sqrt (0 ^ 2 + (-1) ^ 2)⟩, by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]; simp⟩ := by
  apply Subtype.ext; apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; simp
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; simp

lemma exp_three_pi_div_four_vec :
    Circle.exp (3 * Real.pi / 4) =
      ⟨⟨(-1) / Real.sqrt ((-1) ^ 2 + 1 ^ 2), 1 / Real.sqrt ((-1) ^ 2 + 1 ^ 2)⟩, by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        change _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
        norm_num; field_simp; rw [h2]; norm_num⟩ := by
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Subtype.ext; apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc]
    dsimp; norm_num; field_simp; nlinarith
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hs]
    dsimp; norm_num; field_simp; nlinarith

lemma exp_neg_three_pi_div_four_vec :
    Circle.exp (-(3 * Real.pi / 4)) =
      ⟨⟨(-1) / Real.sqrt ((-1) ^ 2 + (-1) ^ 2), (-1) / Real.sqrt ((-1) ^ 2 + (-1) ^ 2)⟩, by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        change _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
        norm_num; field_simp; rw [h2]; norm_num⟩ := by
  have hc : Real.cos (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.cos_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs : Real.sin (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.sin_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Subtype.ext; apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc]
    dsimp; norm_num; field_simp; linarith
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hs]
    dsimp; norm_num; field_simp; linarith

lemma cos_nonneg_pi_div_two (t : I) : 0 ≤ Real.cos (Real.pi / 2 * t) :=
  Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [t.2.1, Real.pi_pos], by nlinarith [t.2.2, Real.pi_pos]⟩

lemma sin_nonneg_pi_div_two (t : I) : 0 ≤ Real.sin (Real.pi / 2 * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) t.2.1)
    (by nlinarith [t.2.2, Real.pi_pos])

lemma cos_pos_pi_div_three (t : I) : 0 < Real.cos (Real.pi / 3 * t) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [t.2.1, Real.pi_pos], by nlinarith [t.2.2, Real.pi_pos]⟩

lemma sin_nonneg_pi_div_three (t : I) : 0 ≤ Real.sin (Real.pi / 3 * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) t.2.1)
    (by nlinarith [t.2.2, Real.pi_pos])

lemma lin_comb_trig_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t : I) :
    0 < A * Real.cos (Real.pi / 2 * t) + B * Real.sin (Real.pi / 2 * t) := by
  have hc := cos_nonneg_pi_div_two t
  have hs := sin_nonneg_pi_div_two t
  have h2 := Real.cos_sq_add_sin_sq (Real.pi / 2 * t)
  by_contra hle
  have h0 : A * Real.cos (Real.pi / 2 * t) + B * Real.sin (Real.pi / 2 * t) ≤ 0 := not_lt.mp hle
  have hc0 : Real.cos (Real.pi / 2 * t) = 0 := by nlinarith
  have hs0 : Real.sin (Real.pi / 2 * t) = 0 := by nlinarith
  rw [hc0, hs0] at h2
  norm_num at h2

lemma lin_comb_trig3_pos {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (t : I) :
    0 < A * Real.cos (Real.pi / 3 * t) + B * Real.sin (Real.pi / 3 * t) := by
  nlinarith [cos_pos_pi_div_three t, sin_nonneg_pi_div_three t]

lemma lin_comb_trig3_negB {A B : ℝ} (hA : 0 ≤ A) (hB : B ≤ 0)
    (h1 : 0 < A * (1 / 2) + B * (Real.sqrt 3 / 2)) (t : I) :
    0 < A * Real.cos (Real.pi / 3 * t) + B * Real.sin (Real.pi / 3 * t) := by
  have hc : 1 / 2 ≤ Real.cos (Real.pi / 3 * t) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) t.2.1)
      (by linarith [Real.pi_pos]) (by nlinarith [t.2.2, Real.pi_pos])
  have hs : Real.sin (Real.pi / 3 * t) ≤ Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [t.2.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) (by nlinarith [t.2.2, Real.pi_pos])
  nlinarith

lemma lift_pathNeg1 : liftSLPath pathNeg1 1 = Real.pi := by
  let θ : C(I, ℝ) := ⟨fun t => Real.pi * t, continuous_const.mul continuous_subtype_val⟩
  have hθ : liftSLPath pathNeg1 = θ := by
    rw [liftSLPath, eq_comm, Circle.isAddQuotientCoveringMap_exp.isCoveringMap.eq_liftPath_iff']
    refine ⟨?_, by simp [θ]⟩
    funext t; simp [pathNeg1, θ, projCircle_rot]
  rw [hθ]; simp [θ]

lemma lift_pathNeg1_sq :
    liftSLPath (pathNeg1.trans (leftMulPath (-1) pathNeg1)) 1 = 2 * Real.pi := by
  let θ : C(I, ℝ) := ⟨fun t => Real.pi + Real.pi * t, continuous_const.add (continuous_const.mul continuous_subtype_val)⟩
  have hα_pi : Circle.exp Real.pi = projCircle ((leftMulPath (-1) pathNeg1).toContinuousMap 0) := by
    rw [Path.coe_toContinuousMap, Path.source, ← rot_pi, projCircle_rot]
  have hθ : liftSLPathFrom (leftMulPath (-1) pathNeg1).toContinuousMap Real.pi hα_pi = θ := by
    rw [liftSLPathFrom, eq_comm, Circle.isAddQuotientCoveringMap_exp.isCoveringMap.eq_liftPath_iff']
    refine ⟨?_, by simp [θ]⟩
    funext t
    have hmul : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) * pathNeg1 t = rot (Real.pi + Real.pi * t) := by
      change (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) * rot (Real.pi * t) = rot (Real.pi + Real.pi * t)
      rw [← rot_pi]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add]
    simp only [Function.comp_apply, leftMulPath, hmul, projCircle_rot,
      θ, ContinuousMap.coe_mk]
  rw [liftSLPath_trans, liftSLPathFrom_congr_alpha _ _ hα_pi lift_pathNeg1 1, hθ]
  simp [θ]; ring

lemma lift_pathA1_val : liftSLPath pathA1 1 = -(Real.pi / 3) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have h_1 : liftSLPath pathA1 1 ∈ Set.Ioo (0 - Real.pi / 2) (0 + Real.pi / 2) := by
    refine liftSLPath_halfplane pathA1 1 0 (by norm_num) 0 (by simpa using exp_zero_vec)
      (fun t => ?_) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hA : (0 : ℝ) < 1 := by norm_num
    have hB : 0 < Real.sqrt 2 / 2 := by positivity
    have hx : (pathA1 t).1 0 0 = 1 * Real.cos (Real.pi / 2 * t) + (Real.sqrt 2 / 2) * Real.sin (Real.pi / 2 * t) := by
      rw [show (pathA1 t).1 = Real.cos (Real.pi / 2 * t) • 1 + Real.sin (Real.pi / 2 * t) • a1.1 from rfl,
        show a1.1 = matOfCoords 0 0 0 1 from rfl]
      simp [matOfCoords]; ring
    simpa [hx] using lin_comb_trig_pos hA hB t
  have hexp : Circle.exp (liftSLPath pathA1 1) = Circle.exp (-(Real.pi / 3)) := by
    rw [liftSLPath_lifts, pathA1.target]
    have hr : Real.sqrt (a1.1 0 0 ^ 2 + a1.1 1 0 ^ 2) = Real.sqrt 2 := by
      congr 1
      simp only [a1, slOfCoords, matOfCoords, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one]
      ring_nf; simp only [h2, h3]; norm_num
    apply Subtype.ext; apply Complex.ext
    · have hproj : (projCircle a1 : ℂ).re = a1.1 0 0 / Real.sqrt (a1.1 0 0 ^ 2 + a1.1 1 0 ^ 2) := rfl
      rw [hproj, hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three,
        show a1.1 = matOfCoords 0 0 0 1 from rfl]
      simp [matOfCoords]
    · have hproj : (projCircle a1 : ℂ).im = a1.1 1 0 / Real.sqrt (a1.1 0 0 ^ 2 + a1.1 1 0 ^ 2) := rfl
      rw [hproj, hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three,
        show a1.1 = matOfCoords 0 0 0 1 from rfl]
      simp [matOfCoords]; field_simp [hs2.ne']
  exact circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [h_1.1, h_1.2, Real.pi_pos])

lemma lift_pathA1_sq :
    liftSLPath (pathA1.trans (leftMulPath a1 pathA1)) 1 = -Real.pi := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [liftSLPath_trans]
  have h_2 : liftSLPathFrom (leftMulPath a1 pathA1).toContinuousMap (liftSLPath pathA1 1)
      (by rw [liftSLPath_lifts pathA1 1, pathA1.target, Path.coe_toContinuousMap, Path.source]) 1 ∈
      Set.Ioo (-(3 * Real.pi / 4) - Real.pi / 2) (-(3 * Real.pi / 4) + Real.pi / 2) := by
    refine liftSLPathFrom_halfplane (leftMulPath a1 pathA1).toContinuousMap (-1) (-1) (by norm_num)
      (-(3 * Real.pi / 4)) exp_neg_three_pi_div_four_vec (fun t => ?_) _ _ ?_
    · have hA : 0 < (Real.sqrt 3 - 1) * Real.sqrt 2 / 2 := by
        have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
        positivity
      have hB : (0 : ℝ) < 1 := by norm_num
      have hcalc : (-1) * (leftMulPath a1 pathA1 t).1 0 0 + (-1) * (leftMulPath a1 pathA1 t).1 1 0 =
          ((Real.sqrt 3 - 1) * Real.sqrt 2 / 2) * Real.cos (Real.pi / 2 * t) +
            1 * Real.sin (Real.pi / 2 * t) := by
        rw [show leftMulPath a1 pathA1 t = a1 * pathA1 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
          show (pathA1 t).1 = Real.cos (Real.pi / 2 * t) • 1 + Real.sin (Real.pi / 2 * t) • a1.1 from rfl,
          show a1.1 = matOfCoords 0 0 0 1 from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one]
        ring_nf; all_goals try (simp only [h2, h3]; ring)
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig_pos hA hB t
    · rw [lift_pathA1_val]; constructor <;> linarith [Real.pi_pos]
  have hexp : Circle.exp (liftSLPathFrom (leftMulPath a1 pathA1).toContinuousMap (liftSLPath pathA1 1)
      (by rw [liftSLPath_lifts pathA1 1, pathA1.target, Path.coe_toContinuousMap, Path.source]) 1) =
      Circle.exp (-Real.pi) := by
    rw [liftSLPathFrom_lifts, Path.coe_toContinuousMap, Path.target, a1_sq, ← rot_pi, projCircle_rot]
    apply Circle.ext; apply Complex.ext
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]; simp
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]; simp
  exact circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [h_2.1, h_2.2, Real.pi_pos])

lemma lift_pathA2_val : liftSLPath pathA2 1 = Real.pi / 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have h_1 : liftSLPath pathA2 1 ∈ Set.Ioo (0 - Real.pi / 2) (0 + Real.pi / 2) := by
    refine liftSLPath_halfplane pathA2 1 0 (by norm_num) 0 (by simpa using exp_zero_vec)
      (fun t => ?_) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hA : (0 : ℝ) < 1 := by norm_num
    have hB : 0 < Real.sqrt 2 / 2 := by positivity
    have hx : (pathA2 t).1 0 0 = 1 * Real.cos (Real.pi / 2 * t) + (Real.sqrt 2 / 2) * Real.sin (Real.pi / 2 * t) := by
      rw [show (pathA2 t).1 = Real.cos (Real.pi / 2 * t) • 1 + Real.sin (Real.pi / 2 * t) • a2.1 from rfl,
        show a2.1 = matOfCoords 0 1 0 (-1) from rfl]
      simp [matOfCoords]; ring
    simpa [hx] using lin_comb_trig_pos hA hB t
  have hexp : Circle.exp (liftSLPath pathA2 1) = Circle.exp (Real.pi / 3) := by
    rw [liftSLPath_lifts, pathA2.target]
    have hr : Real.sqrt (a2.1 0 0 ^ 2 + a2.1 1 0 ^ 2) = Real.sqrt 2 := by
      congr 1
      simp only [a2, slOfCoords, matOfCoords, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one, Int.cast_neg]
      ring_nf; simp only [h2, h3]; norm_num
    apply Subtype.ext; apply Complex.ext
    · have hproj : (projCircle a2 : ℂ).re = a2.1 0 0 / Real.sqrt (a2.1 0 0 ^ 2 + a2.1 1 0 ^ 2) := rfl
      rw [hproj, hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three,
        show a2.1 = matOfCoords 0 1 0 (-1) from rfl]
      simp [matOfCoords]; field_simp [hs2.ne']; norm_num
    · have hproj : (projCircle a2 : ℂ).im = a2.1 1 0 / Real.sqrt (a2.1 0 0 ^ 2 + a2.1 1 0 ^ 2) := rfl
      rw [hproj, hr, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three,
        show a2.1 = matOfCoords 0 1 0 (-1) from rfl]
      simp [matOfCoords]; field_simp [hs2.ne']
  exact circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [h_1.1, h_1.2, Real.pi_pos])

lemma lift_pathA2_sq :
    liftSLPath (pathA2.trans (leftMulPath a2 pathA2)) 1 = Real.pi := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [liftSLPath_trans]
  have h_2 : liftSLPathFrom (leftMulPath a2 pathA2).toContinuousMap (liftSLPath pathA2 1)
      (by rw [liftSLPath_lifts pathA2 1, pathA2.target, Path.coe_toContinuousMap, Path.source]) 1 ∈
      Set.Ioo (3 * Real.pi / 4 - Real.pi / 2) (3 * Real.pi / 4 + Real.pi / 2) := by
    refine liftSLPathFrom_halfplane (leftMulPath a2 pathA2).toContinuousMap (-1) 1 (by norm_num)
      (3 * Real.pi / 4) exp_three_pi_div_four_vec (fun t => ?_) _ _ ?_
    · have hA : 0 < (Real.sqrt 3 - 1) * Real.sqrt 2 / 2 := by
        have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
        positivity
      have hcalc : (-1) * (leftMulPath a2 pathA2 t).1 0 0 + 1 * (leftMulPath a2 pathA2 t).1 1 0 =
          ((Real.sqrt 3 - 1) * Real.sqrt 2 / 2) * Real.cos (Real.pi / 2 * t) +
            1 * Real.sin (Real.pi / 2 * t) := by
        rw [show leftMulPath a2 pathA2 t = a2 * pathA2 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
          show (pathA2 t).1 = Real.cos (Real.pi / 2 * t) • 1 + Real.sin (Real.pi / 2 * t) • a2.1 from rfl,
          show a2.1 = matOfCoords 0 1 0 (-1) from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg]
        ring_nf; all_goals try (simp only [h2, h3]; ring)
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig_pos hA (by norm_num) t
    · rw [lift_pathA2_val]; constructor <;> linarith [Real.pi_pos]
  have hexp : Circle.exp (liftSLPathFrom (leftMulPath a2 pathA2).toContinuousMap (liftSLPath pathA2 1)
      (by rw [liftSLPath_lifts pathA2 1, pathA2.target, Path.coe_toContinuousMap, Path.source]) 1) =
      Circle.exp Real.pi := by
    rw [liftSLPathFrom_lifts, Path.coe_toContinuousMap, Path.target, a2_sq, ← rot_pi, projCircle_rot]
  exact circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [h_2.1, h_2.2, Real.pi_pos])

lemma lift_pathB1_lt_zero : liftSLPath pathB1 1 ∈ Set.Ioo (-(Real.pi / 2)) 0 := by
  have h_1 : liftSLPath pathB1 1 ∈ Set.Ioo (0 - Real.pi / 2) (0 + Real.pi / 2) := by
    refine liftSLPath_halfplane pathB1 1 0 (by norm_num) 0 (by simpa using exp_zero_vec)
      (fun t => ?_) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hx : (pathB1 t).1 0 0 = 1 * Real.cos (Real.pi / 3 * t) := by
      rw [show (pathB1 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb1 from rfl,
        Jb1, show b1.1 = matOfCoords 0 0 1 0 from rfl]
      simp [matOfCoords]
    simpa [hx] using cos_pos_pi_div_three t
  have hsin : Real.sin (liftSLPath pathB1 1) < 0 := by
    rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, liftSLPath_lifts, pathB1.target,
      show (projCircle b1 : ℂ).im = b1.1 1 0 / Real.sqrt (b1.1 0 0 ^ 2 + b1.1 1 0 ^ 2) from rfl]
    refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.mpr (sl2_col0_pos b1))
    have hlt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs3 : 0 < Real.sqrt 3 := by positivity
    rw [show b1.1 = matOfCoords 0 0 1 0 from rfl]
    simp only [matOfCoords, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one]
    nlinarith
  refine ⟨by linarith [h_1.1], ?_⟩
  by_contra h
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.mp h) (by linarith [h_1.2])
  linarith

lemma lift_pathB1_cube :
    liftSLPath (pathB1.trans (leftMulPath b1 (pathB1.trans (leftMulPath b1 pathB1)))) 1 = -Real.pi := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_1 := lift_pathB1_lt_zero
  have hb1_trans : liftSLPath (pathB1.trans (leftMulPath b1 (pathB1.trans (leftMulPath b1 pathB1)))) 1 =
      liftSLPath (pathB1.trans ((leftMulPath b1 pathB1).trans (leftMulPath (b1 * b1) pathB1))) 1 := by
    refine liftSLPath_congr_fun _ _ (fun t => ?_) 1
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · simp only [Path.trans_apply, dif_pos h1]
    · simp only [Path.trans_apply, dif_neg h1]
      change b1 * ((pathB1.trans (leftMulPath b1 pathB1)) _) = _
      by_cases h2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · simp only [Path.trans_apply, dif_pos h2]
        rfl
      · simp only [Path.trans_apply, dif_neg h2]
        change b1 * (b1 * pathB1 _) = (b1 * b1) * pathB1 _
        rw [mul_assoc]
  rw [hb1_trans, liftSLPath_trans_assoc]
  have h_2 : liftSLPath (pathB1.trans (leftMulPath b1 pathB1)) 1 ∈
      Set.Ioo (-Real.pi) (-(Real.pi / 2)) := by
    have h_2a : liftSLPath (pathB1.trans (leftMulPath b1 pathB1)) 1 ∈
        Set.Ioo (-(Real.pi / 2) - Real.pi / 2) (-(Real.pi / 2) + Real.pi / 2) := by
      rw [liftSLPath_trans]
      refine liftSLPathFrom_halfplane (leftMulPath b1 pathB1).toContinuousMap 0 (-1) (by norm_num)
        (-(Real.pi / 2)) exp_neg_pi_div_two_vec (fun t => ?_) _ _ ?_
      · have hA : 0 < (Real.sqrt 2 - 1) * Real.sqrt 3 / 2 := by
          have : 0 < Real.sqrt 2 - 1 := sub_pos.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
          positivity
        have hB : 0 ≤ (Real.sqrt 2 - 1) / 2 := by
          have : 0 ≤ Real.sqrt 2 - 1 := sub_nonneg.mpr (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
          positivity
        have hcalc : 0 * (leftMulPath b1 pathB1 t).1 0 0 + (-1) * (leftMulPath b1 pathB1 t).1 1 0 =
            ((Real.sqrt 2 - 1) * Real.sqrt 3 / 2) * Real.cos (Real.pi / 3 * t) +
              ((Real.sqrt 2 - 1) / 2) * Real.sin (Real.pi / 3 * t) := by
          rw [show leftMulPath b1 pathB1 t = b1 * pathB1 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
            show (pathB1 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb1 from rfl,
            Jb1_eq, show b1.1 = matOfCoords 0 0 1 0 from rfl]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq,
            Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Int.cast_zero, Int.cast_one]
          ring_nf
        dsimp only [Path.coe_toContinuousMap]
        rw [hcalc]
        exact lin_comb_trig3_pos hA hB t
      · constructor <;> linarith [h_1.1, h_1.2]
    have hcos : Real.cos (liftSLPath (pathB1.trans (leftMulPath b1 pathB1)) 1) < 0 := by
      rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, liftSLPath_lifts, Path.target,
        show (projCircle (b1 * b1) : ℂ).re =
          (b1 * b1).1 0 0 / Real.sqrt ((b1 * b1).1 0 0 ^ 2 + (b1 * b1).1 1 0 ^ 2) from rfl]
      refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.mpr (sl2_col0_pos (b1 * b1)))
      rw [Matrix.SpecialLinearGroup.coe_mul, show b1.1 = matOfCoords 0 0 1 0 from rfl, mul_matOfCoords]
      simp [matOfCoords]; ring_nf; norm_num
    refine ⟨by linarith [h_2a.1], ?_⟩
    by_contra h
    have hc := Real.cos_nonneg_of_mem_Icc
      (x := liftSLPath (pathB1.trans (leftMulPath b1 pathB1)) 1)
      ⟨not_lt.mp h, by linarith [h_2a.2]⟩
    linarith
  have h_3 : liftSLPathFrom (leftMulPath (b1 * b1) pathB1).toContinuousMap
      (liftSLPath (pathB1.trans (leftMulPath b1 pathB1)) 1)
      (by rw [liftSLPath_lifts _ 1, Path.target, Path.coe_toContinuousMap, Path.source]) 1 ∈
      Set.Ioo (-(3 * Real.pi / 4) - Real.pi / 2) (-(3 * Real.pi / 4) + Real.pi / 2) := by
    refine liftSLPathFrom_halfplane (leftMulPath (b1 * b1) pathB1).toContinuousMap (-1) (-1) (by norm_num)
      (-(3 * Real.pi / 4)) exp_neg_three_pi_div_four_vec (fun t => ?_) _ _ ?_
    · have hA : 0 < (1 + (Real.sqrt 2 - 1) * Real.sqrt 3) / 2 := by
        have : 0 ≤ Real.sqrt 2 - 1 := sub_nonneg.mpr (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        positivity
      have hB : 0 ≤ (1 - Real.sqrt 2 + Real.sqrt 3) / 2 := by
        have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hcalc : (-1) * (leftMulPath (b1 * b1) pathB1 t).1 0 0 +
          (-1) * (leftMulPath (b1 * b1) pathB1 t).1 1 0 =
          ((1 + (Real.sqrt 2 - 1) * Real.sqrt 3) / 2) * Real.cos (Real.pi / 3 * t) +
            ((1 - Real.sqrt 2 + Real.sqrt 3) / 2) * Real.sin (Real.pi / 3 * t) := by
        rw [show leftMulPath (b1 * b1) pathB1 t = (b1 * b1) * pathB1 t from rfl,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          show (pathB1 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb1 from rfl,
          Jb1_eq, show b1.1 = matOfCoords 0 0 1 0 from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one]
        have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
        ring_nf; simp only [h2, h2_3, h3]; ring
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig3_pos hA hB t
    · constructor <;> linarith [h_2.1, h_2.2, Real.pi_pos]
  have hexp : Circle.exp (liftSLPathFrom (leftMulPath (b1 * b1) pathB1).toContinuousMap
      (liftSLPath (pathB1.trans (leftMulPath b1 pathB1)) 1)
      (by rw [liftSLPath_lifts _ 1, Path.target, Path.coe_toContinuousMap, Path.source]) 1) =
      Circle.exp (-Real.pi) := by
    rw [liftSLPathFrom_lifts, Path.coe_toContinuousMap, Path.target, mul_assoc, b1_cube,
      ← rot_pi, projCircle_rot]
    apply Circle.ext; apply Complex.ext
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]; simp
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]; simp
  exact circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [h_3.1, h_3.2, Real.pi_pos])

lemma lift_pathB2_gt_zero : liftSLPath pathB2 1 ∈ Set.Ioo 0 (Real.pi / 2) := by
  have h_1 : liftSLPath pathB2 1 ∈ Set.Ioo (0 - Real.pi / 2) (0 + Real.pi / 2) := by
    refine liftSLPath_halfplane pathB2 1 0 (by norm_num) 0 (by simpa using exp_zero_vec)
      (fun t => ?_) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hx : (pathB2 t).1 0 0 = 1 * Real.cos (Real.pi / 3 * t) := by
      rw [show (pathB2 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb2 from rfl,
        Jb2_eq]
      simp
    simpa [hx] using cos_pos_pi_div_three t
  have hsin : 0 < Real.sin (liftSLPath pathB2 1) := by
    rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, liftSLPath_lifts, pathB2.target,
      show (projCircle b2 : ℂ).im = b2.1 1 0 / Real.sqrt (b2.1 0 0 ^ 2 + b2.1 1 0 ^ 2) from rfl]
    refine div_pos ?_ (Real.sqrt_pos.mpr (sl2_col0_pos b2))
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hs3 : 0 < Real.sqrt 3 := by positivity
    rw [show b2.1 = matOfCoords 0 1 1 (-2) from rfl]
    simp only [matOfCoords, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat]
    nlinarith
  refine ⟨?_, by linarith [h_1.2]⟩
  by_contra h
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(liftSLPath pathB2 1))
    (by linarith [not_lt.mp h]) (by linarith [h_1.1])
  rw [Real.sin_neg] at hs
  linarith

lemma lift_pathB2_cube :
    liftSLPath (pathB2.trans (leftMulPath b2 (pathB2.trans (leftMulPath b2 pathB2)))) 1 = Real.pi := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_1 := lift_pathB2_gt_zero
  have hb2_trans : liftSLPath (pathB2.trans (leftMulPath b2 (pathB2.trans (leftMulPath b2 pathB2)))) 1 =
      liftSLPath (pathB2.trans ((leftMulPath b2 pathB2).trans (leftMulPath (b2 * b2) pathB2))) 1 := by
    refine liftSLPath_congr_fun _ _ (fun t => ?_) 1
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · simp only [Path.trans_apply, dif_pos h1]
    · simp only [Path.trans_apply, dif_neg h1]
      change b2 * ((pathB2.trans (leftMulPath b2 pathB2)) _) = _
      by_cases h2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · simp only [Path.trans_apply, dif_pos h2]
        rfl
      · simp only [Path.trans_apply, dif_neg h2]
        change b2 * (b2 * pathB2 _) = (b2 * b2) * pathB2 _
        rw [mul_assoc]
  rw [hb2_trans, liftSLPath_trans_assoc]
  have h_2 : liftSLPath (pathB2.trans (leftMulPath b2 pathB2)) 1 ∈
      Set.Ioo (Real.pi / 2) Real.pi := by
    have h_2a : liftSLPath (pathB2.trans (leftMulPath b2 pathB2)) 1 ∈
        Set.Ioo (Real.pi / 2 - Real.pi / 2) (Real.pi / 2 + Real.pi / 2) := by
      rw [liftSLPath_trans]
      refine liftSLPathFrom_halfplane (leftMulPath b2 pathB2).toContinuousMap 0 1 (by norm_num)
        (Real.pi / 2) exp_pi_div_two_vec (fun t => ?_) _ _ ?_
      · have hA : 0 < (Real.sqrt 2 + 1) * Real.sqrt 3 / 2 := by positivity
        have hB : 0 ≤ (Real.sqrt 2 + 1) / 2 := by positivity
        have hcalc : 0 * (leftMulPath b2 pathB2 t).1 0 0 + 1 * (leftMulPath b2 pathB2 t).1 1 0 =
            ((Real.sqrt 2 + 1) * Real.sqrt 3 / 2) * Real.cos (Real.pi / 3 * t) +
              ((Real.sqrt 2 + 1) / 2) * Real.sin (Real.pi / 3 * t) := by
          rw [show leftMulPath b2 pathB2 t = b2 * pathB2 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
            show (pathB2 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb2 from rfl,
            Jb2_eq, show b2.1 = matOfCoords 0 1 1 (-2) from rfl]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq,
            Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
          ring_nf
        dsimp only [Path.coe_toContinuousMap]
        rw [hcalc]
        exact lin_comb_trig3_pos hA hB t
      · constructor <;> linarith [h_1.1, h_1.2]
    have hcos : Real.cos (liftSLPath (pathB2.trans (leftMulPath b2 pathB2)) 1) < 0 := by
      rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, liftSLPath_lifts, Path.target,
        show (projCircle (b2 * b2) : ℂ).re =
          (b2 * b2).1 0 0 / Real.sqrt ((b2 * b2).1 0 0 ^ 2 + (b2 * b2).1 1 0 ^ 2) from rfl]
      refine div_neg_of_neg_of_pos ?_ (Real.sqrt_pos.mpr (sl2_col0_pos (b2 * b2)))
      rw [Matrix.SpecialLinearGroup.coe_mul, show b2.1 = matOfCoords 0 1 1 (-2) from rfl, mul_matOfCoords]
      simp [matOfCoords]; ring_nf; norm_num
    refine ⟨?_, by linarith [h_2a.2]⟩
    by_contra h
    have hc := Real.cos_nonneg_of_mem_Icc
      (x := liftSLPath (pathB2.trans (leftMulPath b2 pathB2)) 1)
      ⟨by linarith [h_2a.1], not_lt.mp h⟩
    linarith
  have h_3 : liftSLPathFrom (leftMulPath (b2 * b2) pathB2).toContinuousMap
      (liftSLPath (pathB2.trans (leftMulPath b2 pathB2)) 1)
      (by rw [liftSLPath_lifts _ 1, Path.target, Path.coe_toContinuousMap, Path.source]) 1 ∈
      Set.Ioo (3 * Real.pi / 4 - Real.pi / 2) (3 * Real.pi / 4 + Real.pi / 2) := by
    refine liftSLPathFrom_halfplane (leftMulPath (b2 * b2) pathB2).toContinuousMap (-1) 1 (by norm_num)
      (3 * Real.pi / 4) exp_three_pi_div_four_vec (fun t => ?_) _ _ ?_
    · have hA : 0 ≤ (1 + (Real.sqrt 2 + 1) * Real.sqrt 3) / 2 := by positivity
      have hB : (Real.sqrt 3 - Real.sqrt 2 - 1) / 2 ≤ 0 := by
        have hlt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hlt2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      have hcalc : (-1) * (leftMulPath (b2 * b2) pathB2 t).1 0 0 +
          1 * (leftMulPath (b2 * b2) pathB2 t).1 1 0 =
          ((1 + (Real.sqrt 2 + 1) * Real.sqrt 3) / 2) * Real.cos (Real.pi / 3 * t) +
            ((Real.sqrt 3 - Real.sqrt 2 - 1) / 2) * Real.sin (Real.pi / 3 * t) := by
        rw [show leftMulPath (b2 * b2) pathB2 t = (b2 * b2) * pathB2 t from rfl,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          show (pathB2 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb2 from rfl,
          Jb2_eq, show b2.1 = matOfCoords 0 1 1 (-2) from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
        have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
        ring_nf; simp only [h2, h2_3, h3]; ring
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      refine lin_comb_trig3_negB hA hB ?_ t
      ring_nf; simp only [h3]; norm_num
    · constructor <;> linarith [h_2.1, h_2.2, Real.pi_pos]
  have hexp : Circle.exp (liftSLPathFrom (leftMulPath (b2 * b2) pathB2).toContinuousMap
      (liftSLPath (pathB2.trans (leftMulPath b2 pathB2)) 1)
      (by rw [liftSLPath_lifts _ 1, Path.target, Path.coe_toContinuousMap, Path.source]) 1) =
      Circle.exp Real.pi := by
    rw [liftSLPathFrom_lifts, Path.coe_toContinuousMap, Path.target, mul_assoc, b2_cube,
      ← rot_pi, projCircle_rot]
  exact circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [h_3.1, h_3.2, Real.pi_pos])

lemma lift_b1a1_eq_a2b2 :
    liftSLPath (pathB1.trans (leftMulPath b1 pathA1)) 1 -
      liftSLPath ((pathA2.trans (leftMulPath a2 pathB2)).cast rfl b1_mul_a1) 1 =
      (-1 : ℤ) * (2 * Real.pi) := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb1 := lift_pathB1_lt_zero
  have ha2 := lift_pathA2_val
  have hLHS : liftSLPath (pathB1.trans (leftMulPath b1 pathA1)) 1 ∈
      Set.Ioo (-Real.pi) 0 := by
    rw [liftSLPath_trans]
    have hm := liftSLPathFrom_halfplane (leftMulPath b1 pathA1).toContinuousMap 0 (-1) (by norm_num)
      (-(Real.pi / 2)) exp_neg_pi_div_two_vec (fun t => ?_)
      (liftSLPath pathB1 1)
      (by rw [liftSLPath_lifts pathB1 1, pathB1.target, Path.coe_toContinuousMap, Path.source])
      ⟨by linarith [hb1.1, Real.pi_pos], by linarith [hb1.2]⟩
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · have hA : 0 < (Real.sqrt 2 - 1) * Real.sqrt 3 / 2 := by
        have : 0 < Real.sqrt 2 - 1 := sub_pos.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
        positivity
      have hB : 0 < Real.sqrt 3 / 2 := by positivity
      have hcalc : 0 * (leftMulPath b1 pathA1 t).1 0 0 + (-1) * (leftMulPath b1 pathA1 t).1 1 0 =
          ((Real.sqrt 2 - 1) * Real.sqrt 3 / 2) * Real.cos (Real.pi / 2 * t) +
            (Real.sqrt 3 / 2) * Real.sin (Real.pi / 2 * t) := by
        rw [show leftMulPath b1 pathA1 t = b1 * pathA1 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
          show (pathA1 t).1 = Real.cos (Real.pi / 2 * t) • 1 + Real.sin (Real.pi / 2 * t) • a1.1 from rfl,
          show b1.1 = matOfCoords 0 0 1 0 from rfl, show a1.1 = matOfCoords 0 0 0 1 from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one]
        ring_nf; all_goals try (simp only [h2]; ring)
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig_pos hA hB t
  have hcast_eq : liftSLPath ((pathA2.trans (leftMulPath a2 pathB2)).cast rfl b1_mul_a1) 1 =
      liftSLPath (pathA2.trans (leftMulPath a2 pathB2)) 1 := by
    unfold liftSLPath; rfl
  rw [hcast_eq]
  have hRHS : liftSLPath (pathA2.trans (leftMulPath a2 pathB2)) 1 ∈
      Set.Ioo (Real.pi / 4) (5 * Real.pi / 4) := by
    rw [liftSLPath_trans]
    have hm := liftSLPathFrom_halfplane (leftMulPath a2 pathB2).toContinuousMap (-1) 1 (by norm_num)
      (3 * Real.pi / 4) exp_three_pi_div_four_vec (fun t => ?_)
      (liftSLPath pathA2 1)
      (by rw [liftSLPath_lifts pathA2 1, pathA2.target, Path.coe_toContinuousMap, Path.source])
      (by rw [ha2]; constructor <;> linarith [Real.pi_pos])
    · constructor <;> linarith [hm.1, hm.2]
    · have hA : 0 < (Real.sqrt 3 - 1) * Real.sqrt 2 / 2 := by
        have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
        positivity
      have hB : 0 ≤ (Real.sqrt 3 - 1) + (Real.sqrt 3 - 1) * Real.sqrt 2 / 2 := by
        have : 0 ≤ Real.sqrt 3 - 1 := sub_nonneg.mpr (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        positivity
      have hcalc : (-1) * (leftMulPath a2 pathB2 t).1 0 0 + 1 * (leftMulPath a2 pathB2 t).1 1 0 =
          ((Real.sqrt 3 - 1) * Real.sqrt 2 / 2) * Real.cos (Real.pi / 3 * t) +
            ((Real.sqrt 3 - 1) + (Real.sqrt 3 - 1) * Real.sqrt 2 / 2) * Real.sin (Real.pi / 3 * t) := by
        rw [show leftMulPath a2 pathB2 t = a2 * pathB2 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
          show (pathB2 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb2 from rfl,
          Jb2_eq, show a2.1 = matOfCoords 0 1 0 (-1) from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg]
        ring_nf; all_goals try (simp only [h2]; ring)
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig3_pos hA hB t
  have hexp : Circle.exp (liftSLPath (pathB1.trans (leftMulPath b1 pathA1)) 1) =
      Circle.exp (liftSLPath (pathA2.trans (leftMulPath a2 pathB2)) 1) := by
    rw [liftSLPath_lifts, liftSLPath_lifts, Path.target, Path.target, b1_mul_a1]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  have hm_neg1 : m = -1 := by
    have hlow : -(9 * Real.pi / 4) < (m : ℝ) * (2 * Real.pi) := by
      linarith [hLHS.1, hRHS.2, hm]
    have hhigh : (m : ℝ) * (2 * Real.pi) < -(Real.pi / 4) := by
      linarith [hLHS.2, hRHS.1, hm]
    have hm1 : -(9 / 8 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hm2 : (m : ℝ) < -(1 / 8 : ℝ) := by nlinarith [Real.pi_pos]
    have hm_int1 : -2 < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
    have hm_int2 : m < 0 := by exact_mod_cast (by linarith : (m : ℝ) < 0)
    omega
  rw [hm, hm_neg1]; ring

lemma lift_b2a1_eq_a2b1 :
    liftSLPath (pathB2.trans (leftMulPath b2 pathA1)) 1 -
      liftSLPath ((pathA2.trans (leftMulPath a2 pathB1)).cast rfl b2_mul_a1) 1 =
      (0 : ℤ) * (2 * Real.pi) := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb2 := lift_pathB2_gt_zero
  have ha2 := lift_pathA2_val
  have hLHS : liftSLPath (pathB2.trans (leftMulPath b2 pathA1)) 1 ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [liftSLPath_trans]
    have hm := liftSLPathFrom_halfplane (leftMulPath b2 pathA1).toContinuousMap 1 0 (by norm_num)
      0 (by simpa using exp_zero_vec) (fun t => ?_)
      (liftSLPath pathB2 1)
      (by rw [liftSLPath_lifts pathB2 1, pathB2.target, Path.coe_toContinuousMap, Path.source])
      ⟨by linarith [hb2.1, Real.pi_pos], by linarith [hb2.2]⟩
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · have hA : (0 : ℝ) < 1 / 2 := by norm_num
      have hB' : 0 < (3 - Real.sqrt 2) / 2 := by
        have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      have hcalc : 1 * (leftMulPath b2 pathA1 t).1 0 0 + 0 * (leftMulPath b2 pathA1 t).1 1 0 =
          (1 / 2) * Real.cos (Real.pi / 2 * t) + ((3 - Real.sqrt 2) / 2) * Real.sin (Real.pi / 2 * t) := by
        rw [show leftMulPath b2 pathA1 t = b2 * pathA1 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
          show (pathA1 t).1 = Real.cos (Real.pi / 2 * t) • 1 + Real.sin (Real.pi / 2 * t) • a1.1 from rfl,
          show b2.1 = matOfCoords 0 1 1 (-2) from rfl, show a1.1 = matOfCoords 0 0 0 1 from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
        ring_nf; all_goals try (simp only [h2, h3]; ring)
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig_pos hA hB' t
  have hcast_eq : liftSLPath ((pathA2.trans (leftMulPath a2 pathB1)).cast rfl b2_mul_a1) 1 =
      liftSLPath (pathA2.trans (leftMulPath a2 pathB1)) 1 := by
    unfold liftSLPath; rfl
  rw [hcast_eq]
  have hRHS : liftSLPath (pathA2.trans (leftMulPath a2 pathB1)) 1 ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [liftSLPath_trans]
    have hm := liftSLPathFrom_halfplane (leftMulPath a2 pathB1).toContinuousMap 1 0 (by norm_num)
      0 (by simpa using exp_zero_vec) (fun t => ?_)
      (liftSLPath pathA2 1)
      (by rw [liftSLPath_lifts pathA2 1, pathA2.target, Path.coe_toContinuousMap, Path.source])
      (by rw [ha2]; constructor <;> linarith [Real.pi_pos])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · have hA : 0 < Real.sqrt 2 / 2 := by positivity
      have hB : 0 ≤ (2 - Real.sqrt 2) * Real.sqrt 3 / 2 := by
        have : 0 ≤ 2 - Real.sqrt 2 := sub_nonneg.mpr (by rw [Real.sqrt_le_iff]; norm_num)
        positivity
      have hcalc : 1 * (leftMulPath a2 pathB1 t).1 0 0 + 0 * (leftMulPath a2 pathB1 t).1 1 0 =
          (Real.sqrt 2 / 2) * Real.cos (Real.pi / 3 * t) +
            ((2 - Real.sqrt 2) * Real.sqrt 3 / 2) * Real.sin (Real.pi / 3 * t) := by
        rw [show leftMulPath a2 pathB1 t = a2 * pathB1 t from rfl, Matrix.SpecialLinearGroup.coe_mul,
          show (pathB1 t).1 = Real.cos (Real.pi / 3 * t) • 1 + Real.sin (Real.pi / 3 * t) • Jb1 from rfl,
          Jb1_eq, show a2.1 = matOfCoords 0 1 0 (-1) from rfl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, matOfCoords,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg]
        ring_nf; all_goals try (simp only [h2]; ring)
      dsimp only [Path.coe_toContinuousMap]
      rw [hcalc]
      exact lin_comb_trig3_pos hA hB t
  have hexp : Circle.exp (liftSLPath (pathB2.trans (leftMulPath b2 pathA1)) 1) =
      Circle.exp (liftSLPath (pathA2.trans (leftMulPath a2 pathB1)) 1) := by
    rw [liftSLPath_lifts, liftSLPath_lifts, Path.target, Path.target, b2_mul_a1]
  rw [circle_exp_eq_of_near hexp (by rw [abs_lt]; constructor <;> linarith [hLHS.1, hLHS.2, hRHS.1, hRHS.2])]
  ring

lemma finite_H1_quotient_Gamma :
    Finite (H₁ (Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma)) := by
  let X := Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Gamma
  let x0 : X := QuotientGroup.mk 1
  have : PathConnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ) := pathConnectedSpace_SL2
  have : PathConnectedSpace X :=
    QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk
  let cov := Gamma.isQuotientCoveringMap (SetLike.isDiscrete_iff_discreteTopology.mpr discreteTopology_Gamma)
  let toGam := cov.fundamentalGroupToMulOpposite ⟨1, rfl⟩
  let hz := homologyOfLoop (loopOfSLPath Gamma.one_mem zLoop)
  let hn := homologyOfLoop (loopOfSLPath neg1_mem_Gamma pathNeg1)
  let ha1 := homologyOfLoop (loopOfSLPath (Subgroup.subset_closure (by simp)) pathA1)
  let ha2 := homologyOfLoop (loopOfSLPath (Subgroup.subset_closure (by simp)) pathA2)
  let hb1 := homologyOfLoop (loopOfSLPath (Subgroup.subset_closure (by simp)) pathB1)
  let hb2 := homologyOfLoop (loopOfSLPath (Subgroup.subset_closure (by simp)) pathB2)
  have hgen : ∀ y : H₁ X, ∃ n0 n1 n2 n3 n4 : ℤ,
      y = n0 • hz + n1 • ha1 + n2 • ha2 + n3 • hb1 + n4 • hb2 := by
    intro y
    obtain ⟨g, hg⟩ := hurewiczHom_surjective x0 (Multiplicative.ofAdd y)
    let γ_op := toGam g
    let γ : Gamma := ⟨γ_op.unop.1.unop, γ_op.unop.2⟩
    have hγ : γ.1 ∈ Gamma := γ.2
    -- Write γ ∈ Gamma as a word in {a1, a2, b1, b2}
    have hword : ∀ s : Matrix.SpecialLinearGroup (Fin 2) ℝ, (hs : s ∈ Gamma) →
        ∃ (P : Path 1 s) (n1 n2 n3 n4 : ℤ),
          homologyOfLoop (loopOfSLPath hs P) = n1 • ha1 + n2 • ha2 + n3 • hb1 + n4 • hb2 := by
      intro s hs
      refine Subgroup.closure_induction
        (p := fun s hs => ∃ (P : Path 1 s) (n1 n2 n3 n4 : ℤ),
          homologyOfLoop (loopOfSLPath hs P) = n1 • ha1 + n2 • ha2 + n3 • hb1 + n4 • hb2)
        ?_ ?_ ?_ ?_ hs
      · intro s hs'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · exact ⟨pathA1, 1, 0, 0, 0, by simp [ha1]⟩
        · exact ⟨pathA2, 0, 1, 0, 0, by simp [ha2]⟩
        · exact ⟨pathB1, 0, 0, 1, 0, by simp [hb1]⟩
        · exact ⟨pathB2, 0, 0, 0, 1, by simp [hb2]⟩
      · exact ⟨Path.refl 1, 0, 0, 0, 0, by
          simp only [zero_smul, add_zero]
          have href : loopOfSLPath Gamma.one_mem (Path.refl 1) = Path.refl x0 := by ext t; rfl
          rw [href]
          exact congrArg Multiplicative.toAdd (hurewiczHom x0).map_one⟩
      · intro s1 s2 hs1 hs2 ⟨P1, m1, m2, m3, m4, h1⟩ ⟨P2, k1, k2, k3, k4, h2⟩
        refine ⟨P1.trans (leftMulPath s1 P2), m1 + k1, m2 + k2, m3 + k3, m4 + k4, ?_⟩
        rw [homologyOfLoop_loopOfSLPath_trans hs1 hs2 P1 P2, h1, h2]
        simp only [add_smul]; abel
      · intro s hs ⟨P, m1, m2, m3, m4, h1⟩
        let Pinv : Path 1 s⁻¹ := (P.symm.map (continuous_const_mul s⁻¹)).cast (by simp) (by simp)
        refine ⟨Pinv, -m1, -m2, -m3, -m4, ?_⟩
        have hsum := homologyOfLoop_loopOfSLPath_trans (Gamma.inv_mem hs) hs Pinv P
        have hid_hom : (loopOfSLPath (Gamma.mul_mem (Gamma.inv_mem hs) hs)
            (Pinv.trans (leftMulPath s⁻¹ P))).Homotopic (Path.refl (QuotientGroup.mk 1)) := by
          have hSL_eq1 : Pinv.trans (leftMulPath s⁻¹ P) =
              ((P.symm.trans P).map (continuous_const_mul s⁻¹)).cast (by simp) rfl := by
            apply Path.ext
            funext t
            by_cases h : (t : ℝ) ≤ 1 / 2
            · simp only [Pinv, Path.cast_coe, Path.map_trans, Path.trans_apply, dif_pos h,
                Path.map_coe, Function.comp_apply]
            · simp only [leftMulPath, Path.cast_coe, Path.map_trans, Path.trans_apply, dif_neg h,
                Path.map_coe, Function.comp_apply]
              rfl
          let f : C(Matrix.SpecialLinearGroup (Fin 2) ℝ, X) :=
            ⟨QuotientGroup.mk ∘ (s⁻¹ * ·), QuotientGroup.continuous_mk.comp (continuous_const_mul s⁻¹)⟩
          have hf_hom := ((Path.Homotopic.symm_trans P).map f).pathCast
            (x₂ := x0) (x₃ := x0) (by dsimp [f]; rw [inv_mul_cancel]) (by dsimp [f]; rw [inv_mul_cancel])
          have hL : loopOfSLPath (Gamma.mul_mem (Gamma.inv_mem hs) hs)
              (Pinv.trans (leftMulPath s⁻¹ P)) =
              ((P.symm.trans P).map f.continuous).cast (by dsimp [f]; rw [inv_mul_cancel])
                (by dsimp [f]; rw [inv_mul_cancel]) := by
            apply Path.ext
            funext t
            have h1 := congrArg (fun γ : Path (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s⁻¹ * s) => γ t) hSL_eq1
            change QuotientGroup.mk ((Pinv.trans (leftMulPath s⁻¹ P)) t) =
              QuotientGroup.mk (s⁻¹ * (P.symm.trans P) t)
            rw [h1]; rfl
          have hR : ((Path.refl s).map f.continuous).cast (by dsimp [f]; rw [inv_mul_cancel])
              (by dsimp [f]; rw [inv_mul_cancel]) = Path.refl (QuotientGroup.mk 1) := by
            apply Path.ext; funext t
            simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.refl_apply, f,
              ContinuousMap.coe_mk, inv_mul_cancel]
          rw [hL, ← hR]
          exact hf_hom
        have h0 : homologyOfLoop (loopOfSLPath (Gamma.mul_mem (Gamma.inv_mem hs) hs)
            (Pinv.trans (leftMulPath s⁻¹ P))) = 0 := by
          rw [homologyOfLoop_homotopy hid_hom]
          exact congrArg Multiplicative.toAdd (hurewiczHom x0).map_one
        rw [h0, h1] at hsum
        have heq : homologyOfLoop (loopOfSLPath (Gamma.inv_mem hs) Pinv) =
            -(m1 • ha1 + m2 • ha2 + m3 • hb1 + m4 • hb2) :=
          eq_neg_of_add_eq_zero_left hsum.symm
        rw [heq]
        simp only [neg_smul]; abel
    obtain ⟨P, n1, n2, n3, n4, hP⟩ := hword γ.1 hγ
    let loopP : FundamentalGroup X x0 := FundamentalGroup.fromPath ⟦loopOfSLPath hγ P⟧
    have htoGam_P : toGam loopP = γ_op := by
      dsimp [toGam]
      rw [cov.fundamentalGroupToMulOpposite_apply_eq_Iff]
      have hmon : cov.isCoveringMap.monodromy loopP.toPath ⟨1, rfl⟩ =
          ⟨γ.1, by simp only [Set.mem_preimage, Set.mem_singleton_iff, x0, QuotientGroup.eq]; simp [hγ]⟩ := by
        apply cov.isCoveringMap.monodromy_eq_of_map_eq (γ := ⟦loopOfSLPath hγ P⟧) (Γ := ⟦P⟧)
        dsimp only [loopOfSLPath, x0]
        change Path.Homotopic.Quotient.mk (P.map cov.continuous) =
          Path.Homotopic.Quotient.mk (((P.map QuotientGroup.continuous_mk).cast _ _).cast _ _)
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))
      rw [hmon]
      change (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) * γ.1 = γ.1
      rw [one_mul]
    have hker : g * loopP⁻¹ ∈ toGam.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, htoGam_P, mul_inv_cancel]
    rw [cov.ker_fundamentalGroupToMulOpposite ⟨1, rfl⟩, cov.ker_monodromyPerm ⟨1, rfl⟩] at hker
    obtain ⟨gSL, hgSL⟩ := hker
    obtain ⟨n0, rfl⟩ := fundamentalGroup_SL2_generated_by_zGen gSL
    have hg_eq : g = FundamentalGroup.mapOfEq ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ rfl (zGen ^ n0) * loopP := by
      rw [hgSL, inv_mul_cancel_right]
    have hy' : y = Multiplicative.toAdd (hurewiczHom x0 g) := by
      rw [hg]; rfl
    rw [hy', hg_eq, map_mul, toAdd_mul, map_zpow, map_zpow, toAdd_zpow]
    refine ⟨n0, n1, n2, n3, n4, ?_⟩
    have hL : Multiplicative.toAdd (hurewiczHom x0 loopP) = homologyOfLoop (loopOfSLPath hγ P) := rfl
    have hZ : Multiplicative.toAdd (hurewiczHom x0 (FundamentalGroup.mapOfEq
        ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ rfl zGen)) = hz := by
      have hcast : FundamentalGroup.mapOfEq ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ rfl zGen =
          FundamentalGroup.fromPath ⟦loopOfSLPath Gamma.one_mem zLoop⟧ := by
        rw [FundamentalGroup.mapOfEq_apply, zGen]
        change ((Path.Homotopic.Quotient.mk zLoop).map ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩).cast
          rfl rfl = Path.Homotopic.Quotient.mk (loopOfSLPath Gamma.one_mem zLoop)
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        apply congrArg Path.Homotopic.Quotient.mk
        ext t; rfl
      rw [hcast]; rfl
    rw [hL, hZ, hP]
    abel
  -- Now prove the 7 relations among hz, hn, ha1, ha2, hb1, hb2!
  have loopOfSLPath_cast : ∀ {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
      (hg₁ : g₁ ∈ Gamma) (hg₂ : g₂ ∈ Gamma) (P : Path 1 g₁) (h : g₂ = g₁),
      loopOfSLPath hg₂ (P.cast rfl h) = loopOfSLPath hg₁ P := by
    intro g₁ g₂ hg₁ hg₂ P h
    subst h
    ext t
    simp [loopOfSLPath, Path.cast_coe]
  have r1 : (2 : ℤ) • ha1 = hn + (-1 : ℤ) • hz := by
    have h := sl_rel_homology_eq neg1_mem_Gamma
      ((pathA1.trans (leftMulPath a1 pathA1)).cast rfl a1_sq.symm) pathNeg1 (-1) (by
        change liftSLPath (pathA1.trans (leftMulPath a1 pathA1)) 1 - liftSLPath pathNeg1 1 = _
        rw [lift_pathA1_sq, lift_pathNeg1]; ring)
    have h2 : homologyOfLoop (loopOfSLPath neg1_mem_Gamma
        ((pathA1.trans (leftMulPath a1 pathA1)).cast rfl a1_sq.symm)) = ha1 + ha1 := by
      rw [loopOfSLPath_cast (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) neg1_mem_Gamma _ a1_sq.symm]
      exact homologyOfLoop_loopOfSLPath_trans
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) pathA1 pathA1
    rw [h2, ← show (2 : ℤ) • ha1 = ha1 + ha1 by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]] at h
    exact h
  have r2 : (2 : ℤ) • ha2 = hn + (0 : ℤ) • hz := by
    have h := sl_rel_homology_eq neg1_mem_Gamma
      ((pathA2.trans (leftMulPath a2 pathA2)).cast rfl a2_sq.symm) pathNeg1 0 (by
        change liftSLPath (pathA2.trans (leftMulPath a2 pathA2)) 1 - liftSLPath pathNeg1 1 = _
        rw [lift_pathA2_sq, lift_pathNeg1]; ring)
    have h2 : homologyOfLoop (loopOfSLPath neg1_mem_Gamma
        ((pathA2.trans (leftMulPath a2 pathA2)).cast rfl a2_sq.symm)) = ha2 + ha2 := by
      rw [loopOfSLPath_cast (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) neg1_mem_Gamma _ a2_sq.symm]
      exact homologyOfLoop_loopOfSLPath_trans
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) pathA2 pathA2
    rw [h2, ← show (2 : ℤ) • ha2 = ha2 + ha2 by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]] at h
    exact h
  have r3 : (3 : ℤ) • hb1 = hn + (-1 : ℤ) • hz := by
    have h := sl_rel_homology_eq neg1_mem_Gamma
      ((pathB1.trans (leftMulPath b1 (pathB1.trans (leftMulPath b1 pathB1)))).cast rfl b1_cube.symm)
      pathNeg1 (-1) (by
        change liftSLPath (pathB1.trans (leftMulPath b1 (pathB1.trans (leftMulPath b1 pathB1)))) 1 -
          liftSLPath pathNeg1 1 = _
        rw [lift_pathB1_cube, lift_pathNeg1]; ring)
    have h3 : homologyOfLoop (loopOfSLPath neg1_mem_Gamma
        ((pathB1.trans (leftMulPath b1 (pathB1.trans (leftMulPath b1 pathB1)))).cast rfl b1_cube.symm)) =
        (3 : ℤ) • hb1 := by
      have ht1 := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
        (Gamma.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
        pathB1 (pathB1.trans (leftMulPath b1 pathB1))
      have ht2 := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)) pathB1 pathB1
      rw [loopOfSLPath_cast (Gamma.mul_mem (Subgroup.subset_closure (by simp))
          (Gamma.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))))
          neg1_mem_Gamma _ b1_cube.symm, ht1, ht2]
      rw [show (3 : ℤ) • hb1 = hb1 + (hb1 + hb1) by
        rw [show (3 : ℤ) = 1 + (1 + 1) by norm_num, add_smul, add_smul, one_smul]]
    rw [h3] at h; exact h
  have r4 : (3 : ℤ) • hb2 = hn + (0 : ℤ) • hz := by
    have h := sl_rel_homology_eq neg1_mem_Gamma
      ((pathB2.trans (leftMulPath b2 (pathB2.trans (leftMulPath b2 pathB2)))).cast rfl b2_cube.symm)
      pathNeg1 0 (by
        change liftSLPath (pathB2.trans (leftMulPath b2 (pathB2.trans (leftMulPath b2 pathB2)))) 1 -
          liftSLPath pathNeg1 1 = _
        rw [lift_pathB2_cube, lift_pathNeg1]; ring)
    have h3 : homologyOfLoop (loopOfSLPath neg1_mem_Gamma
        ((pathB2.trans (leftMulPath b2 (pathB2.trans (leftMulPath b2 pathB2)))).cast rfl b2_cube.symm)) =
        (3 : ℤ) • hb2 := by
      have ht1 := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
        (Gamma.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
        pathB2 (pathB2.trans (leftMulPath b2 pathB2))
      have ht2 := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)) pathB2 pathB2
      rw [loopOfSLPath_cast (Gamma.mul_mem (Subgroup.subset_closure (by simp))
          (Gamma.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))))
          neg1_mem_Gamma _ b2_cube.symm, ht1, ht2]
      rw [show (3 : ℤ) • hb2 = hb2 + (hb2 + hb2) by
        rw [show (3 : ℤ) = 1 + (1 + 1) by norm_num, add_smul, add_smul, one_smul]]
    rw [h3] at h; exact h
  have r5 : (2 : ℤ) • hn = hz := by
    have h := sl_rel_homology_eq Gamma.one_mem
      ((pathNeg1.trans (leftMulPath (-1) pathNeg1)).cast rfl (by simp)) zLoop 0 (by
        change liftSLPath (pathNeg1.trans (leftMulPath (-1) pathNeg1)) 1 - liftSLPath zLoop 1 = _
        rw [lift_pathNeg1_sq]
        have hz1 : liftSLPath zLoop 1 = 2 * Real.pi := by
          let φz : C(I, ℝ) := ⟨fun t => 2 * Real.pi * t, continuous_const.mul continuous_subtype_val⟩
          have hφ : liftSLPath zLoop = φz := by
            rw [liftSLPath, eq_comm, Circle.isAddQuotientCoveringMap_exp.isCoveringMap.eq_liftPath_iff']
            exact ⟨by funext t; simp [zLoop, φz, projCircle_rot], by simp [φz]⟩
          rw [hφ]; simp [φz]
        rw [hz1]; ring)
    have h2 : homologyOfLoop (loopOfSLPath Gamma.one_mem
        ((pathNeg1.trans (leftMulPath (-1) pathNeg1)).cast rfl (by simp))) = (2 : ℤ) • hn := by
      have ht := homologyOfLoop_loopOfSLPath_trans neg1_mem_Gamma neg1_mem_Gamma pathNeg1 pathNeg1
      rw [loopOfSLPath_cast (Gamma.mul_mem neg1_mem_Gamma neg1_mem_Gamma) Gamma.one_mem _ (by simp),
        ht]
      rw [show (2 : ℤ) • hn = hn + hn by
        rw [show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]]
    rw [h2, zero_smul, add_zero] at h
    exact h
  have r6 : hb1 + ha1 = ha2 + hb2 + (-1 : ℤ) • hz := by
    have h := sl_rel_homology_eq (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
      (pathB1.trans (leftMulPath b1 pathA1))
      ((pathA2.trans (leftMulPath a2 pathB2)).cast rfl b1_mul_a1) (-1) lift_b1a1_eq_a2b2
    have hL := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)) pathB1 pathA1
    have hR := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)) pathA2 pathB2
    have hRc : homologyOfLoop (loopOfSLPath (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
        ((pathA2.trans (leftMulPath a2 pathB2)).cast rfl b1_mul_a1)) = ha2 + hb2 := by
      rw [loopOfSLPath_cast (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) _ _ b1_mul_a1]
      exact hR
    rw [hL, hRc] at h
    exact h
  have r7 : hb2 + ha1 = ha2 + hb1 + (0 : ℤ) • hz := by
    have h := sl_rel_homology_eq (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
      (pathB2.trans (leftMulPath b2 pathA1))
      ((pathA2.trans (leftMulPath a2 pathB1)).cast rfl b2_mul_a1) 0 lift_b2a1_eq_a2b1
    have hL := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)) pathB2 pathA1
    have hR := homologyOfLoop_loopOfSLPath_trans (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)) pathA2 pathB1
    have hRc : homologyOfLoop (loopOfSLPath (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
        ((pathA2.trans (leftMulPath a2 pathB1)).cast rfl b2_mul_a1)) = ha2 + hb1 := by
      rw [loopOfSLPath_cast (Gamma.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) _ _ b2_mul_a1]
      exact hR
    rw [hL, hRc] at h
    exact h
  have hhz : hz = 0 := by
    have eq1 : (2 : ℤ) • (hb1 - hb2) = -hz := by
      have hsub := congrArg₂ (· - ·) r6 r7
      simp only [zero_smul, add_zero, neg_one_smul] at hsub
      rw [← sub_eq_zero] at hsub ⊢
      abel_nf at hsub ⊢
      exact hsub
    have eq2 : (3 : ℤ) • (hb1 - hb2) = -hz := by
      have hsub := congrArg₂ (· - ·) r3 r4
      simp only [zero_smul, add_zero, neg_one_smul] at hsub
      rw [← sub_eq_zero] at hsub ⊢
      abel_nf at hsub ⊢
      exact hsub
    have eq3 : hb1 - hb2 = 0 := by
      have hsub := congrArg₂ (· - ·) eq2 eq1
      rw [sub_self, ← sub_smul] at hsub
      norm_num at hsub
      simpa using hsub
    rw [eq3, smul_zero, eq_comm, neg_eq_zero] at eq1
    exact eq1
  let f : (ZMod 12 × ZMod 12 × ZMod 12 × ZMod 12) → H₁ X := fun ⟨c1, c2, c3, c4⟩ =>
    c1.val • ha1 + c2.val • ha2 + c3.val • hb1 + c4.val • hb2
  refine Finite.of_surjective f fun y => ?_
  obtain ⟨n0, n1, n2, n3, n4, hy⟩ := hgen y
  refine ⟨((n1 : ZMod 12), (n2 : ZMod 12), (n3 : ZMod 12), (n4 : ZMod 12)), ?_⟩
  dsimp [f]
  rw [hy, hhz, smul_zero, zero_add]
  have mod12 : ∀ (n : ℤ) (g : H₁ X), (12 : ℤ) • g = 0 → ((n : ZMod 12).val : ℤ) • g = n • g := by
    intro n g hg
    have hdiv : ((12 : ℕ) : ℤ) ∣ (((n : ZMod 12).val : ℤ) - n) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    obtain ⟨q, hq⟩ := hdiv
    change ((n : ZMod 12).val : ℤ) - n = (12 : ℤ) * q at hq
    have h1 : ((n : ZMod 12).val : ℤ) = n + 12 * q := by linarith
    rw [h1, add_smul, mul_comm, mul_smul, hg, smul_zero, add_zero]
  have hn1 := mod12 n1 ha1 (by
    have : (2 : ℤ) • ((2 : ℤ) • ha1) = (2 : ℤ) • (hn + (-1 : ℤ) • hz) := congrArg ((2 : ℤ) • ·) r1
    rw [hhz, smul_zero, add_zero, r5, hhz, smul_smul] at this
    rw [show (12 : ℤ) = 3 * (2 * 2) by norm_num, mul_smul, this, smul_zero])
  have hn2 := mod12 n2 ha2 (by
    have : (2 : ℤ) • ((2 : ℤ) • ha2) = (2 : ℤ) • (hn + (0 : ℤ) • hz) := congrArg ((2 : ℤ) • ·) r2
    rw [hhz, smul_zero, add_zero, r5, hhz, smul_smul] at this
    rw [show (12 : ℤ) = 3 * (2 * 2) by norm_num, mul_smul, this, smul_zero])
  have hn3 := mod12 n3 hb1 (by
    have : (2 : ℤ) • ((3 : ℤ) • hb1) = (2 : ℤ) • (hn + (-1 : ℤ) • hz) := congrArg ((2 : ℤ) • ·) r3
    rw [hhz, smul_zero, add_zero, r5, hhz, smul_smul] at this
    rw [show (12 : ℤ) = 2 * (2 * 3) by norm_num, mul_smul, this, smul_zero])
  have hn4 := mod12 n4 hb2 (by
    have : (2 : ℤ) • ((3 : ℤ) • hb2) = (2 : ℤ) • (hn + (0 : ℤ) • hz) := congrArg ((2 : ℤ) • ·) r4
    rw [hhz, smul_zero, add_zero, r5, hhz, smul_smul] at this
    rw [show (12 : ℤ) = 2 * (2 * 3) by norm_num, mul_smul, this, smul_zero])
  simp only [← natCast_zsmul]
  rw [hn1, hn2, hn3, hn4]

end MainProof

end OMA.P_mo_440243

theorem OMA.solution : type_of% @OMA.S_mo_440243.main := by
  refine ⟨OMA.P_mo_440243.Gamma, OMA.P_mo_440243.discreteTopology_Gamma,
    OMA.P_mo_440243.compactSpace_quotient_Gamma, OMA.P_mo_440243.finite_H1_quotient_Gamma⟩
