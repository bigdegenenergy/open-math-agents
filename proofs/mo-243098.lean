import OMAStatements.S_mo_243098

open OMA.S_mo_243098
open Set

namespace OMA.P_mo_243098

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma coeff_nonpos {A B : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t * A ≤ B) : A ≤ 0 := by
  by_contra! ha
  have hB : 0 ≤ B := by simpa using h 0 le_rfl
  have ht : 0 ≤ (B + 1) / A := by positivity
  have hh := h _ ht
  rw [div_mul_cancel₀ _ ha.ne'] at hh
  linarith

lemma sep (f g : E →L[ℝ] ℝ) (p q ε : ℝ) (he : 0 < ε)
    (hd : ∀ y ∈ Metric.closedBall (0 : E) ε, f y ≤ p ∨ g y ≤ q) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      ε * ‖α • f + β • g‖ ≤ α * p + β * q := by
  let S : Set (ℝ × ℝ) := Ioi p ×ˢ Ioi q
  let T : Set (ℝ × ℝ) := (f.prod g) '' Metric.closedBall (0 : E) ε
  have hs : Convex ℝ S := (convex_Ioi p).prod (convex_Ioi q)
  have ho : IsOpen S := isOpen_Ioi.prod isOpen_Ioi
  have ht : Convex ℝ T := (convex_closedBall (0 : E) ε).linear_image (f.prod g).toLinearMap
  have hj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨y, hy, rfl⟩
    change p < f y ∧ q < g y at hz
    rcases hd y hy with hf | hg
    · exact (not_lt_of_ge hf) hz.1
    · exact (not_lt_of_ge hg) hz.2
  obtain ⟨L, u, hL, hT⟩ := geometric_hahn_banach_open hs ho ht hj
  let A : ℝ := L (1, 0)
  let B : ℝ := L (0, 1)
  have hform (v w : ℝ) : L (v, w) = v * A + w * B := by
    have h : (v, w) = v • ((1, 0) : ℝ × ℝ) + w • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [h, map_add, map_smul, map_smul]
    rfl
  have hcl : closure S ⊆ {z | L z ≤ u} :=
    closure_minimal (fun z hz => (hL z hz).le) (isClosed_le L.continuous continuous_const)
  have hbound (v w : ℝ) (hv : p ≤ v) (hw : q ≤ w) : v * A + w * B ≤ u := by
    rw [← hform]
    apply hcl
    change (v,w) ∈ closure (Ioi p ×ˢ Ioi q)
    rw [closure_prod_eq, closure_Ioi, closure_Ioi]
    exact ⟨hv, hw⟩
  have ha : A ≤ 0 := coeff_nonpos (B := u - p * A - q * B) fun t ht => by
    have := hbound (p+t) q (by linarith) le_rfl
    linarith
  have hb : B ≤ 0 := coeff_nonpos (B := u - p * A - q * B) fun t ht => by
    have := hbound p (q+t) le_rfl (by linarith)
    linarith
  have hz : (0 : E) ∈ Metric.closedBall (0 : E) ε := Metric.mem_closedBall_self he.le
  have hu0 : u ≤ L (0,0) := by
    apply hT
    exact ⟨0, hz, by simp⟩
  have hpos : 0 < -A + -B := by
    by_contra! hn
    have ha0 : A = 0 := by linarith
    have hb0 : B = 0 := by linarith
    have hl := hL (p+1,q+1) (by change p < p+1 ∧ q < q+1; constructor <;> linarith)
    rw [hform, ha0, hb0] at hl hu0
    simp at hl hu0
    linarith
  let k : E →L[ℝ] ℝ := (-A) • f + (-B) • g
  let C : ℝ := (-A) * p + (-B) * q
  have hk (y : E) (hy : y ∈ Metric.closedBall 0 ε) : k y ≤ C := by
    have hh := hT (f.prod g y) ⟨y, hy, rfl⟩
    change u ≤ L (f y, g y) at hh
    rw [hform] at hh
    have hc := hbound p q le_rfl le_rfl
    change (-A) * f y + (-B) * g y ≤ (-A) * p + (-B) * q
    linarith
  have hc : 0 ≤ C := by simpa using hk 0 hz
  have hn : ‖k‖ ≤ C / ε := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    have hm : ε • y ∈ Metric.closedBall (0:E) ε := by
      rw [mem_closedBall_iff_norm]
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos he, hy]
    have hmm : -(ε • y) ∈ Metric.closedBall (0:E) ε := by
      rw [mem_closedBall_iff_norm]
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos he, hy]
    have h1 := hk _ hm
    have h2 := hk _ hmm
    rw [map_smul, smul_eq_mul] at h1
    rw [map_neg, map_smul, smul_eq_mul] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ he]
      nlinarith
    · exact (le_div_iff₀ he).2 (by linarith [mul_comm ε (k y)])
  refine ⟨-A, -B, neg_nonneg.mpr ha, neg_nonneg.mpr hb, hpos, ?_⟩
  change ε * ‖k‖ ≤ C
  rw [mul_comm]
  exact (le_div_iff₀ he).1 hn

end OMA.P_mo_243098

open OMA.P_mo_243098

theorem OMA.solution : type_of% @OMA.S_mo_243098.main := by
  intro E _ _ a b₁ b₂ r r₁ r₂
  constructor
  · intro h x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h hx))
    let ε := δ / 2
    have he : 0 < ε := by dsimp [ε]; positivity
    refine ⟨ε, he, fun f g hf hg => ?_⟩
    apply sep f g _ _ ε he
    intro y hy
    have hy' : x + y ∈ Metric.ball x δ := by
      rw [mem_closedBall_iff_norm] at hy
      rw [mem_ball_iff_norm]
      simp only [sub_zero] at hy
      rw [add_comm x y, add_sub_cancel_right]
      dsimp [ε] at hy
      linarith
    rcases hball hy' with h1 | h2
    · left
      rw [mem_closedBall_iff_norm] at h1
      have hbnd := f.le_opNorm (x + y - b₁)
      have hn := mul_le_of_le_one_left (norm_nonneg (x + y - b₁)) hf
      have hp := le_abs_self (f (x + y - b₁))
      rw [Real.norm_eq_abs] at hbnd
      rw [show x + y - b₁ = (x - b₁) + y by abel] at hp hbnd hn h1
      rw [map_add] at hp hbnd
      linarith
    · right
      rw [mem_closedBall_iff_norm] at h2
      have hbnd := g.le_opNorm (x + y - b₂)
      have hn := mul_le_of_le_one_left (norm_nonneg (x + y - b₂)) hg
      have hp := le_abs_self (g (x + y - b₂))
      rw [Real.norm_eq_abs] at hbnd
      rw [show x + y - b₂ = (x - b₂) + y by abel] at hp hbnd hn h2
      rw [map_add] at hp hbnd
      linarith
  · intro h x hx
    obtain ⟨ε, he, H⟩ := h x hx
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨ε, he, ?_⟩
    intro z hz
    by_contra hn
    have h1 : r₁ < ‖z - b₁‖ := by
      exact lt_of_not_ge (fun h => hn (Or.inl (mem_closedBall_iff_norm.mpr h)))
    have h2 : r₂ < ‖z - b₂‖ := by
      exact lt_of_not_ge (fun h => hn (Or.inr (mem_closedBall_iff_norm.mpr h)))
    obtain ⟨f, hf, hfz⟩ := exists_dual_vector'' ℝ (z - b₁)
    obtain ⟨g, hg, hgz⟩ := exists_dual_vector'' ℝ (z - b₂)
    change f (z-b₁) = ‖z-b₁‖ at hfz
    change g (z-b₂) = ‖z-b₂‖ at hgz
    obtain ⟨α, β, ha, hb, hab, hbound⟩ := H f g hf hg
    have hfs : r₁ - f (x-b₁) < f (z-x) := by
      rw [← hfz, show z-b₁ = (z-x) + (x-b₁) by abel, map_add] at h1
      linarith
    have hgs : r₂ - g (x-b₂) < g (z-x) := by
      rw [← hgz, show z-b₂ = (z-x) + (x-b₂) by abel, map_add] at h2
      linarith
    let k : E →L[ℝ] ℝ := α • f + β • g
    have hlt : α * (r₁-f (x-b₁)) + β * (r₂-g (x-b₂)) < k (z-x) := by
      change _ < α * f (z-x) + β * g (z-x)
      rcases lt_or_eq_of_le ha with ha' | ha'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hfs ha') (mul_le_mul_of_nonneg_left hgs.le hb)
      · have hb' : 0 < β := by linarith
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hfs.le ha) (mul_lt_mul_of_pos_left hgs hb')
    have hle : k (z-x) ≤ ε * ‖k‖ := calc
      _ ≤ ‖k (z-x)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖k‖ * ‖z-x‖ := k.le_opNorm _
      _ ≤ ε * ‖k‖ := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hz).le (norm_nonneg _)
    exact (not_lt_of_ge (hle.trans hbound)) hlt
