import OMAStatements.S_mo_442621
import Mathlib

open OMA.S_mo_442621

namespace OMA.P_mo_442621

open Matrix

def Bf (a b : Fin 5 → ℝ) : ℝ :=
  a 0 * b 4 + a 4 * b 0 + 2 * (a 1 * b 1) + 2 * (a 2 * b 2) - 6 * (a 3 * b 3)

lemma qR_apply (i j : Fin 5) : qMatR i j = ((qMat i j : ℤ) : ℝ) := rfl

lemma qQ_apply (i j : Fin 5) : qMatQ i j = ((qMat i j : ℤ) : ℚ) := rfl

lemma hB (a b : Fin 5 → ℝ) : a ⬝ᵥ (qMatR *ᵥ b) = Bf a b := by
  simp only [dotProduct, mulVec, Fin.sum_univ_five, qR_apply]
  simp [qMat, Bf] <;> ring

lemma Bf_comm (a b : Fin 5 → ℝ) : Bf a b = Bf b a := by unfold Bf; ring

lemma Bf_add_l (a b c : Fin 5 → ℝ) : Bf (a + b) c = Bf a c + Bf b c := by
  simp only [Bf, Pi.add_apply]; ring
lemma Bf_add_r (a b c : Fin 5 → ℝ) : Bf a (b + c) = Bf a b + Bf a c := by
  simp only [Bf, Pi.add_apply]; ring
lemma Bf_sub_l (a b c : Fin 5 → ℝ) : Bf (a - b) c = Bf a c - Bf b c := by
  simp only [Bf, Pi.sub_apply]; ring
lemma Bf_sub_r (a b c : Fin 5 → ℝ) : Bf a (b - c) = Bf a b - Bf a c := by
  simp only [Bf, Pi.sub_apply]; ring
lemma Bf_smul_l (r : ℝ) (a c : Fin 5 → ℝ) : Bf (r • a) c = r * Bf a c := by
  simp only [Bf, Pi.smul_apply, smul_eq_mul]; ring
lemma Bf_smul_r (r : ℝ) (a c : Fin 5 → ℝ) : Bf a (r • c) = r * Bf a c := by
  simp only [Bf, Pi.smul_apply, smul_eq_mul]; ring

def BfQ (a b : Fin 5 → ℚ) : ℚ :=
  a 0 * b 4 + a 4 * b 0 + 2 * (a 1 * b 1) + 2 * (a 2 * b 2) - 6 * (a 3 * b 3)

lemma hBQ (a b : Fin 5 → ℚ) : a ⬝ᵥ (qMatQ *ᵥ b) = BfQ a b := by
  simp only [dotProduct, mulVec, Fin.sum_univ_five, qQ_apply]
  simp [qMat, BfQ] <;> ring

lemma castB (z : Fin 5 → ℚ) :
    ((BfQ z z : ℚ) : ℝ) = Bf (fun l => (z l : ℝ)) (fun l => (z l : ℝ)) := by
  simp only [BfQ, Bf]; push_cast; ring

def Bl : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ Bf (fun a b c => Bf_add_l a b c) (fun r a c => Bf_smul_l r a c)
    (fun a b c => Bf_add_r a b c) (fun r a c => Bf_smul_r r a c)

lemma Bl_apply (a b : Fin 5 → ℝ) : Bl a b = Bf a b := rfl

lemma nd0 (z : Fin 5 → ℝ) (h : ∀ y, Bf z y = 0) : z = 0 := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  have h2 := h (Pi.single 2 1)
  have h3 := h (Pi.single 3 1)
  have h4 := h (Pi.single 4 1)
  simp [Bf, Pi.single_apply] at h0 h1 h2 h3 h4
  ext k
  fin_cases k <;> simp <;> assumption

lemma nd {ι : Type} [Fintype ι] (v : ι → Fin 5 → ℝ) (x : Fin 5 → ℝ)
    (h : ∀ y, (∀ i, Bf (v i) y = 0) → Bf x y = 0) : ∃ c : ι → ℝ, x = ∑ i, c i • v i := by
  have hk : ⨅ i, LinearMap.ker (Bl (v i)) ≤ LinearMap.ker (Bl x) := by
    intro y hy
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Bl_apply] at hy ⊢
    exact h y hy
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨c, ?_⟩
  have hz : x - ∑ i, c i • v i = 0 := by
    apply nd0
    intro y
    have hy := congrArg (fun F => F y) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Bl_apply,
      smul_eq_mul] at hy
    rw [← Bl_apply, map_sub, map_sum]
    simp only [map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Bl_apply, smul_eq_mul]
    linarith
  exact sub_eq_zero.mp hz

def gv (u : Fin 5 → ℝ) : Fin 5 → ℝ := ![u 4, 2 * u 1, 2 * u 2, -6 * u 3, u 0]

def eich (u y : Fin 5 → ℝ) (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  1 + vecMulVec y (gv u) - vecMulVec u (gv y + s • gv u)

lemma eich_mulVec (u y a : Fin 5 → ℝ) (s : ℝ) :
    eich u y s *ᵥ a = a + Bf a u • y - (Bf a y + s * Bf a u) • u := by
  rw [eich, sub_mulVec, add_mulVec, one_mulVec]
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_five, Bf, gv]
  ring

lemma orth_of (M : Matrix (Fin 5) (Fin 5) ℝ) (h : ∀ a b, Bf (M *ᵥ a) (M *ᵥ b) = Bf a b) :
    Mᵀ * qMatR * M = qMatR := by
  have key : ∀ N : Matrix (Fin 5) (Fin 5) ℝ, ∀ i j,
      (Nᵀ * qMatR * N) i j = Bf (N *ᵥ Pi.single i 1) (N *ᵥ Pi.single j 1) := by
    intro N i j
    rw [mulVec_single_one, mulVec_single_one, ← hB]
    simp [Matrix.mul_apply, dotProduct, mulVec, Fin.sum_univ_five, Matrix.col_apply]
    ring
  ext i j
  have h1 := key M i j
  have h2 := key 1 i j
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, one_mulVec] at h2
  rw [h1, h, h2]

lemma eich_orth (u y : Fin 5 → ℝ) (s : ℝ) (hs : 2 * s = Bf y y) (hu : Bf u u = 0)
    (hy : Bf u y = 0) : (eich u y s)ᵀ * qMatR * eich u y s = qMatR := by
  apply orth_of
  intro a b
  rw [eich_mulVec, eich_mulVec]
  have hy' : Bf y u = 0 := by rw [Bf_comm]; exact hy
  have hs1 : Bf y b = Bf b y := Bf_comm _ _
  have hs2 : Bf u b = Bf b u := Bf_comm _ _
  simp only [Bf_add_l, Bf_add_r, Bf_sub_l, Bf_sub_r, Bf_smul_l, Bf_smul_r]
  linear_combination (Bf a u) * hs1 - (Bf a y + s * Bf a u) * hs2
    - (Bf a u) * (Bf b y + s * Bf b u) * hy'
    - (Bf a y + s * Bf a u) * (Bf b u) * hy
    + (Bf a y + s * Bf a u) * (Bf b y + s * Bf b u) * hu
    - (Bf a u * Bf b u) * hs

lemma eich_det (u y : Fin 5 → ℝ) (s : ℝ) (hu : Bf u u = 0) (hy : Bf u y = 0) :
    (eich u y s).det = 1 := by
  let A : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i k => ![y i, u i] k
  let C : Matrix (Fin 2) (Fin 5) ℝ := Matrix.of ![gv u, -(gv y + s • gv u)]
  have hE : eich u y s = 1 + A * C := by
    ext i j
    simp [eich, A, C, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, sub_eq_add_neg] <;> ring
  have hy' : Bf y u = 0 := by rw [Bf_comm]; exact hy
  have e00 : (C * A) 0 0 = Bf y u := by
    simp [A, C, Matrix.mul_apply, Fin.sum_univ_five, Bf, gv]; ring
  have e01 : (C * A) 0 1 = Bf u u := by
    simp [A, C, Matrix.mul_apply, Fin.sum_univ_five, Bf, gv]; ring
  have e11 : (C * A) 1 1 = -(Bf u y + s * Bf u u) := by
    simp [A, C, Matrix.mul_apply, Fin.sum_univ_five, Bf, gv]; ring
  rw [hE, det_one_add_mul_comm, det_fin_two]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, e00, e01, e11,
    hy', hu, hy]
  simp

lemma memA (v1 v2 y : Fin 5 → ℝ) (h11 : Bf v1 v1 = 0) (h12 : Bf v1 v2 = 0)
    (hy : Bf v1 y = 0) : eich v1 y (Bf y y / 2) ∈ minParabolicUnip v1 v2 := by
  have h21 : Bf v2 v1 = 0 := by rw [Bf_comm]; exact h12
  simp only [minParabolicUnip, Set.mem_setOf_eq, hB]
  refine ⟨eich_orth v1 y _ (by ring) h11 hy, eich_det v1 y _ h11 hy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eich_mulVec, h11, hy]; ext k; simp
  · refine ⟨-(Bf v2 y), ?_⟩
    rw [eich_mulVec, h21]; ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · intro w hw1 _
    refine ⟨-(Bf w y), 0, ?_⟩
    have hw : Bf w v1 = 0 := by rw [Bf_comm]; exact hw1
    rw [eich_mulVec, hw]; ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · intro x hx
    have hx' : Bf x v1 = 0 := by rw [Bf_comm]; exact hx
    rw [eich_mulVec, hx']
    simp only [Bf_add_r, Bf_sub_r, Bf_smul_r, h11, h21]
    constructor <;> ring
  · intro x
    rw [eich_mulVec]
    simp only [Bf_add_r, Bf_sub_r, Bf_smul_r, h11, hy]
    ring

lemma memB (v1 v2 y : Fin 5 → ℝ) (h12 : Bf v1 v2 = 0) (h22 : Bf v2 v2 = 0)
    (hy1 : Bf v1 y = 0) (hy2 : Bf v2 y = 0) : eich v2 y (Bf y y / 2) ∈ minParabolicUnip v1 v2 := by
  simp only [minParabolicUnip, Set.mem_setOf_eq, hB]
  refine ⟨eich_orth v2 y _ (by ring) h22 hy2, eich_det v2 y _ h22 hy2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eich_mulVec, h12, hy1]; ext k; simp
  · refine ⟨0, ?_⟩
    rw [eich_mulVec, h22, hy2]; ext k; simp
  · intro w _ hw2
    refine ⟨0, -(Bf w y), ?_⟩
    have hw : Bf w v2 = 0 := by rw [Bf_comm]; exact hw2
    rw [eich_mulVec, hw]; ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · intro x _
    rw [eich_mulVec]
    simp only [Bf_add_r, Bf_sub_r, Bf_smul_r, hy1, hy2, h12, h22]
    constructor <;> ring
  · intro x
    rw [eich_mulVec]
    simp only [Bf_add_r, Bf_sub_r, Bf_smul_r, hy1, h12]
    ring

lemma dimlem (v1 v2 : Fin 5 → ℝ) :
    ∃ y, Bf v1 y = 0 ∧ Bf v2 y = 0 ∧ ¬ ∃ a b : ℝ, y = a • v1 + b • v2 := by
  by_contra hcon
  push_neg at hcon
  let φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![Bl v1, Bl v2]
  have hle : LinearMap.ker φ ≤ Submodule.span ℝ (Set.range ![v1, v2]) := by
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp [φ, Bl_apply] at h0 h1
    obtain ⟨a, b, rfl⟩ := hcon y h0 h1
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v1, v2])) ≤ 2 :=
    (finrank_range_le_card (R := ℝ) ![v1, v2]).trans (by simp)
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 := Submodule.finrank_le (LinearMap.range φ)
  rw [Module.finrank_fin_fun] at h3 h4
  omega

lemma part4 : ∀ v₁ v₂ : Fin 5 → ℝ, LinearIndependent ℝ ![v₁, v₂] →
      (∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) →
      (∀ x : Fin 5 → ℝ, (∀ g ∈ minParabolicUnip v₁ v₂, g.mulVec x = x) ↔
        ∃ c : ℝ, x = c • v₁) ∧
      (∀ x : Fin 5 → ℝ,
        (∀ g ∈ minParabolicUnip v₁ v₂, ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
        ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂) := by
  intro v1 v2 hli hiso
  simp only [hB] at hiso
  have hp := LinearIndependent.pair_iff.mp hli
  have h11 : Bf v1 v1 = 0 := by simpa using hiso 1 0
  have h22 : Bf v2 v2 = 0 := by simpa using hiso 0 1
  have h12 : Bf v1 v2 = 0 := by
    have := hiso 1 1
    simp only [one_smul, Bf_add_l, Bf_add_r] at this
    rw [Bf_comm v2 v1] at this; linarith
  have hv1 : v1 ≠ 0 := by simpa using hli.ne_zero 0
  have memU : ∀ g ∈ minParabolicUnip v1 v2, g *ᵥ v1 = v1 ∧ ∃ c, g *ᵥ v2 - v2 = c • v1 :=
    fun g hg => ⟨hg.2.2.1, hg.2.2.2.1⟩
  constructor
  · intro x; constructor
    · intro hx
      have e1 := hx _ (memA v1 v2 v2 h11 h12 h12)
      rw [eich_mulVec, h22] at e1
      have hxv1 : Bf x v1 = 0 := by
        have hz : (-(Bf x v2 + 0 / 2 * Bf x v1)) • v1 + (Bf x v1) • v2 = 0 := by
          ext k; have := congrFun e1 k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at this ⊢
          linarith
        exact (hp _ _ hz).2
      have hxy : ∀ y, (∀ i, Bf (![v1] i) y = 0) → Bf x y = 0 := by
        intro y hy
        have hy0 : Bf v1 y = 0 := by simpa using hy 0
        have e := hx _ (memA v1 v2 y h11 h12 hy0)
        rw [eich_mulVec, hxv1] at e
        have hz : (Bf x y) • v1 = 0 := by
          ext k; have := congrFun e k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at this ⊢
          linarith
        rcases smul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd h hv1
      obtain ⟨c, hc⟩ := nd ![v1] x hxy
      exact ⟨c 0, by simpa using hc⟩
    · rintro ⟨c, rfl⟩ g hg
      rw [mulVec_smul, (memU g hg).1]
  · intro x; constructor
    · intro hx
      obtain ⟨d, hd⟩ := hx _ (memA v1 v2 v2 h11 h12 h12)
      rw [eich_mulVec, h22] at hd
      have hxv1 : Bf x v1 = 0 := by
        have hz : (-(Bf x v2 + 0 / 2 * Bf x v1) - d) • v1 + (Bf x v1) • v2 = 0 := by
          ext k; have := congrFun hd k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at this ⊢
          linarith
        exact (hp _ _ hz).2
      have hxv2 : Bf x v2 = 0 := by
        by_contra hne
        obtain ⟨y, hy1, hy2, hyW⟩ := dimlem v1 v2
        obtain ⟨d', hd'⟩ := hx _ (memB v1 v2 y h12 h22 hy1 hy2)
        rw [eich_mulVec] at hd'
        apply hyW
        have h1 : (Bf x v2) • y = d' • v1 + (Bf x y + Bf y y / 2 * Bf x v2) • v2 := by
          ext k; have := congrFun hd' k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
          linarith
        refine ⟨(Bf x v2)⁻¹ * d', (Bf x v2)⁻¹ * (Bf x y + Bf y y / 2 * Bf x v2), ?_⟩
        calc y = (Bf x v2)⁻¹ • ((Bf x v2) • y) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = _ := by rw [h1, smul_add, smul_smul, smul_smul]
      have hxy : ∀ y, (∀ i, Bf (![v1, v2] i) y = 0) → Bf x y = 0 := by
        intro y hy
        have hy1 : Bf v1 y = 0 := by simpa using hy 0
        have hy2 : Bf v2 y = 0 := by simpa using hy 1
        obtain ⟨d', hd'⟩ := hx _ (memB v1 v2 y h12 h22 hy1 hy2)
        rw [eich_mulVec, hxv2] at hd'
        have hz : (-d') • v1 + (-(Bf x y)) • v2 = 0 := by
          ext k; have := congrFun hd' k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at this ⊢
          linarith
        have := (hp _ _ hz).2
        linarith
      obtain ⟨c, hc⟩ := nd ![v1, v2] x hxy
      exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩
    · rintro ⟨c1, c2, rfl⟩ g hg
      obtain ⟨h1, c, hc⟩ := memU g hg
      refine ⟨c2 * c, ?_⟩
      rw [mulVec_add, mulVec_smul, mulVec_smul, h1]
      have hg2 : g *ᵥ v2 = v2 + c • v1 := by rw [← hc]; abel
      rw [hg2]; ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma aniso_int : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 2 + y ^ 2 = 3 * z ^ 2 → z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h
  by_contra hz
  have hmod : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have h3 : ((x : ZMod 3)) ^ 2 + ((y : ZMod 3)) ^ 2 = 0 := by
    have := congrArg (fun t : ℤ => (t : ZMod 3)) h
    push_cast at this
    rw [this, (by decide : (3 : ZMod 3) = 0)]; ring
  obtain ⟨hx, hy⟩ := hmod _ _ h3
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  push_cast at h
  have hz2 : z ^ 2 = 3 * (a ^ 2 + b ^ 2) := by linarith
  have hzm : ((z : ZMod 3)) ^ 2 = 0 := by
    have := congrArg (fun t : ℤ => (t : ZMod 3)) hz2
    push_cast at this
    rw [this, (by decide : (3 : ZMod 3) = 0)]; ring
  have hz3 : (z : ZMod 3) = 0 := by
    have hc : ∀ c : ZMod 3, c ^ 2 = 0 → c = 0 := by decide
    exact hc _ hzm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz3
  obtain ⟨c, rfl⟩ := hz3
  push_cast at h
  have hc : a ^ 2 + b ^ 2 = 3 * c ^ 2 := by linarith
  have hc0 : c ≠ 0 := by rintro rfl; simp at hz
  have hlt : c.natAbs < n := by
    rw [← hn, Int.natAbs_mul]
    have := Int.natAbs_pos.mpr hc0
    simp; omega
  exact hc0 (ih _ hlt a b c rfl hc)

lemma aniso_rat (x y z : ℚ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have hz : (z.num : ℚ) = z * z.den := (Rat.mul_den_eq_num z).symm
  have key : (x.num * (y.den * z.den) : ℤ) ^ 2 + (y.num * (x.den * z.den)) ^ 2 =
      3 * (z.num * (x.den * y.den)) ^ 2 := by
    have : ((x.num * (y.den * z.den) : ℤ) : ℚ) ^ 2 + ((y.num * (x.den * z.den) : ℤ) : ℚ) ^ 2 =
        3 * ((z.num * (x.den * y.den) : ℤ) : ℚ) ^ 2 := by
      push_cast
      rw [hx, hy, hz]
      linear_combination ((x.den : ℚ) * y.den * z.den) ^ 2 * h
    exact_mod_cast this
  have h0 := aniso_int _ _ _ _ rfl key
  have hzn : z.num = 0 := by
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact h'
    · exfalso
      have : (x.den : ℤ) * y.den ≠ 0 := by positivity
      exact this h'
  have hz0 : z = 0 := Rat.num_eq_zero.mp hzn
  subst hz0
  have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨hx0, hy0, rfl⟩

lemma part3 : ¬ ∃ u v : Fin 5 → ℚ, LinearIndependent ℚ ![u, v] ∧
      ∀ a b : ℚ, dotProduct (a • u + b • v) (qMatQ.mulVec (a • u + b • v)) = 0 := by
  rintro ⟨u, v, hli, hiso⟩
  simp only [hBQ] at hiso
  have hp := LinearIndependent.pair_iff.mp hli
  have hu0 : u ≠ 0 := by simpa using hli.ne_zero 0
  have Qu := hiso 1 0
  have Qv := hiso 0 1
  have Quv := hiso 1 1
  have Qw := hiso (v 4) (-(u 4))
  simp only [BfQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at Qu Qv Quv Qw
  obtain ⟨h1, h2, h3⟩ := aniso_rat (v 4 * u 1 + -u 4 * v 1) (v 4 * u 2 + -u 4 * v 2)
    (v 4 * u 3 + -u 4 * v 3) (by linear_combination Qw / 2)
  have hwu : (v 4 * u 0 - u 4 * v 0) * u 4 = 0 := by
    linear_combination (v 4) * Qu - (u 4 / 2) * (Quv - Qu - Qv) - 2 * u 1 * h1
      - 2 * u 2 * h2 + 6 * u 3 * h3
  have hwv : (v 4 * u 0 - u 4 * v 0) * v 4 = 0 := by
    linear_combination (v 4 / 2) * (Quv - Qu - Qv) - (u 4) * Qv - 2 * v 1 * h1
      - 2 * v 2 * h2 + 6 * v 3 * h3
  have h44 : u 4 = 0 ∧ v 4 = 0 := by
    by_cases hw0 : v 4 * u 0 - u 4 * v 0 = 0
    · have hz : v 4 • u + (-(u 4)) • v = 0 := by
        ext k; fin_cases k <;> simp <;> linarith
      have := hp _ _ hz
      exact ⟨by linarith [this.2], this.1⟩
    · exact ⟨(mul_eq_zero.mp hwu).resolve_left hw0, (mul_eq_zero.mp hwv).resolve_left hw0⟩
  obtain ⟨hu4, hv4⟩ := h44
  rw [hu4] at Qu
  rw [hv4] at Qv
  obtain ⟨hu1, hu2, hu3⟩ := aniso_rat (u 1) (u 2) (u 3) (by linear_combination Qu / 2)
  obtain ⟨hv1, hv2, hv3⟩ := aniso_rat (v 1) (v 2) (v 3) (by linear_combination Qv / 2)
  have hz : v 0 • u + (-(u 0)) • v = 0 := by
    ext k; fin_cases k <;> simp [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4] <;> ring
  have := hp _ _ hz
  apply hu0
  ext k; fin_cases k <;> simp [hu1, hu2, hu3, hu4] <;> linarith [this.2]

lemma part5 : ∀ v₁ v₂ : Fin 5 → ℝ, LinearIndependent ℝ ![v₁, v₂] →
      (∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) →
      ¬ ((∀ x : Fin 5 → ℝ,
            (∀ g ∈ minParabolicUnip v₁ v₂,
              (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
                M.map (Int.castRingHom ℝ) = g) → g.mulVec x = x) ↔
            ∃ c : ℝ, x = c • v₁) ∧
         (∀ x : Fin 5 → ℝ,
            (∀ g ∈ minParabolicUnip v₁ v₂,
              (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
                M.map (Int.castRingHom ℝ) = g) → ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
            ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂)) := by
  intro v1 v2 hli hiso ⟨hF, hT⟩
  simp only [hB] at hiso
  have hp := LinearIndependent.pair_iff.mp hli
  have hv1 : v1 ≠ 0 := by simpa using hli.ne_zero 0
  have trans : ∀ (f : Module.Dual ℚ ℝ) (M : Matrix (Fin 5) (Fin 5) ℤ) (x : Fin 5 → ℝ),
      (M.map (Int.castRingHom ℝ)) *ᵥ (fun i => (f (x i) : ℝ)) =
        fun i => (f ((M.map (Int.castRingHom ℝ) *ᵥ x) i) : ℝ) := by
    intro f M x
    have hf : ∀ (n : ℤ) (t : ℝ), f ((n : ℝ) * t) = (n : ℚ) * f t := by
      intro n t; rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply, map_add, eq_intCast, hf]
    push_cast; ring
  obtain ⟨i, hi⟩ : ∃ i, v1 i ≠ 0 := by
    by_contra h; push_neg at h; exact hv1 (funext h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℚ ℝ, f (v1 i) ≠ 0 := by
    by_contra h; push_neg at h
    exact hi ((Module.forall_dual_apply_eq_zero_iff ℚ (v1 i)).mp h)
  obtain ⟨c0, hc0⟩ : ∃ c, (fun j => (f (v1 j) : ℝ)) = c • v1 := by
    apply (hF _).mp
    rintro g hg ⟨M, -, -, rfl⟩
    rw [trans, hg.2.2.1]
  have hc0ne : c0 ≠ 0 := by
    rintro rfl
    have := congrFun hc0 i
    simp at this
    exact hf this
  obtain ⟨w, hw⟩ : ∃ w, w = v2 - (v2 i / v1 i) • v1 := ⟨_, rfl⟩
  have hwi : w i = 0 := by
    rw [hw]; simp [div_mul_cancel₀ _ hi]
  have hwne : w ≠ 0 := by
    intro h
    have hz : (-(v2 i / v1 i)) • v1 + (1 : ℝ) • v2 = 0 := by
      ext l; have := congrFun h l
      rw [hw] at this
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith
    exact one_ne_zero (hp _ _ hz).2
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push_neg at h; exact hwne (funext h)
  obtain ⟨f', hf'⟩ : ∃ f' : Module.Dual ℚ ℝ, f' (w j) ≠ 0 := by
    by_contra h; push_neg at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ (w j)).mp h)
  have hq : ∀ (q : ℚ) (t : ℝ), f' (t * q) = f' t * q := by
    intro q t
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hwW := (hT w).mpr ⟨-(v2 i / v1 i), 1, by
    rw [hw]; ext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  obtain ⟨c1, c2, hc12⟩ : ∃ c1 c2 : ℝ, (fun l => (f' (w l) : ℝ)) = c1 • v1 + c2 • v2 := by
    apply (hT _).mp
    rintro g hg ⟨M, hM1, hM2, rfl⟩
    obtain ⟨c, hc⟩ := hwW _ hg ⟨M, hM1, hM2, rfl⟩
    rw [trans]
    have hgw : M.map (Int.castRingHom ℝ) *ᵥ w = w + c • v1 := by rw [← hc]; abel
    refine ⟨(f' (c * c0⁻¹) : ℝ) * c0, ?_⟩
    rw [hgw]
    ext l
    have hv1l : v1 l = c0⁻¹ * (f (v1 l) : ℝ) := by
      have := congrFun hc0 l
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]; field_simp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add]
    rw [hv1l, ← mul_assoc, hq]
    push_cast
    field_simp
    ring
  apply part3
  refine ⟨fun l => f' (w l), fun l => f (v1 l), ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have hi' := congrFun hst i
    have hj' := congrFun hst j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi' hj'
    rw [hwi, map_zero, mul_zero, zero_add] at hi'
    have ht : t = 0 := (mul_eq_zero.mp hi').resolve_right hf
    rw [ht, zero_mul, add_zero] at hj'
    exact ⟨(mul_eq_zero.mp hj').resolve_right hf', ht⟩
  · intro a b
    rw [hBQ]
    apply Rat.cast_injective (α := ℝ)
    rw [castB, Rat.cast_zero]
    have hcast : (fun l => (((a • (fun l => f' (w l)) + b • (fun l => f (v1 l))) l : ℚ) : ℝ)) =
        ((a : ℝ) * c1 + b * c0) • v1 + ((a : ℝ) * c2) • v2 := by
      ext l
      have h1 := congrFun hc12 l
      have h2 := congrFun hc0 l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      push_cast
      rw [h1, h2]; ring
    rw [hcast]
    exact hiso _ _

lemma part1 : ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.det ≠ 0 ∧ Pᵀ * qMatR * P = stdMat := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt 3 / 6 := ⟨_, rfl⟩
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have ht2 : t * t = 1 / 12 := by rw [ht]; nlinarith
  have htpos : 0 < t := by rw [ht]; positivity
  refine ⟨!![1, 0, 0, 0, 0; 0, 1/2, 0, 1/2, 0; 0, 0, 1, 0, 0; 0, t, 0, -t, 0; 0, 0, 0, 0, 1],
    ?_, ?_⟩
  · have hinv : !![1, 0, 0, 0, 0; 0, 1/2, 0, 1/2, 0; 0, 0, 1, 0, 0; 0, t, 0, -t, 0; 0, 0, 0, 0, 1] *
        !![1, 0, 0, 0, 0; 0, 1, 0, 1 / (2 * t), 0; 0, 0, 1, 0, 0; 0, 1, 0, -(1 / (2 * t)), 0;
          0, 0, 0, 0, 1] = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply] <;> simp <;>
        field_simp <;> ring
    intro h
    have hd := Matrix.det_mul (!![1, 0, 0, 0, 0; 0, 1/2, 0, 1/2, 0; 0, 0, 1, 0, 0; 0, t, 0, -t, 0;
      0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℝ) !![1, 0, 0, 0, 0; 0, 1, 0, 1 / (2 * t), 0;
        0, 0, 1, 0, 0; 0, 1, 0, -(1 / (2 * t)), 0; 0, 0, 0, 0, 1]
    rw [hinv, Matrix.det_one, h, zero_mul] at hd
    exact one_ne_zero hd
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, qR_apply] <;>
      simp [qMat, stdMat] <;> nlinarith [ht2]

lemma uQprops : ∀ a b c : ℝ, (uQ a b c)ᵀ * qMatR * uQ a b c = qMatR ∧ (uQ a b c).det = 1 ∧
      (uQ a b c - 1) ^ 3 = 0 := by
  intro a b c
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, qR_apply] <;>
      simp [uQ, qMat] <;> ring
  · have htri : (uQ a b c).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [uQ] at hij ⊢
    rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_five]
    simp [uQ]
  · rw [pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.sub_apply, Matrix.one_apply] <;>
      simp [uQ] <;> ring

lemma uQmul : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
      uQ a₁ b₁ c₁ * uQ a₂ b₂ c₂ = uQ (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  intro a₁ b₁ c₁ a₂ b₂ c₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_five] <;>
    simp [uQ] <;> ring

lemma uQint : ∀ a b c : ℝ,
      (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
        M.map (Int.castRingHom ℝ) = uQ a b c) ↔
      (∃ m n k : ℤ, a = m ∧ b = n ∧ c = k) := by
  intro a b c
  constructor
  · rintro ⟨M, -, -, hM⟩
    refine ⟨M 1 4, M 2 4, M 3 4, ?_, ?_, ?_⟩
    · have := congrFun (congrFun hM 1) 4; simp [uQ] at this; exact this.symm
    · have := congrFun (congrFun hM 2) 4; simp [uQ] at this; exact this.symm
    · have := congrFun (congrFun hM 3) 4; simp [uQ] at this; exact this.symm
  · rintro ⟨m, n, k, rfl, rfl, rfl⟩
    let M : Matrix (Fin 5) (Fin 5) ℤ :=
      !![1, -2 * m, -2 * n, 6 * k, -m ^ 2 - n ^ 2 + 3 * k ^ 2; 0, 1, 0, 0, m; 0, 0, 1, 0, n;
        0, 0, 0, 1, k; 0, 0, 0, 0, 1]
    have hM : M.map (Int.castRingHom ℝ) = uQ m n k := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, uQ]
    obtain ⟨ho, hd, -⟩ := uQprops m n k
    refine ⟨M, ?_, ?_, hM⟩
    · apply Matrix.map_injective (f := Int.castRingHom ℝ) (Int.cast_injective)
      beta_reduce
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hM]
      exact ho
    · have := RingHom.map_det (Int.castRingHom ℝ) M
      rw [RingHom.mapMatrix_apply, hM, hd, eq_intCast] at this
      exact_mod_cast this

lemma uQne : uQ 1 0 0 ≠ 1 := by
  intro h
  have := congrFun (congrFun h 1) 4
  simp [uQ] at this

end OMA.P_mo_442621

theorem OMA.solution : type_of% @OMA.S_mo_442621.main := by
  refine ⟨OMA.P_mo_442621.part1, ⟨Pi.single 0 1, ?_, ?_⟩, OMA.P_mo_442621.part3,
    OMA.P_mo_442621.uQprops, OMA.P_mo_442621.uQmul, OMA.P_mo_442621.uQint,
    OMA.P_mo_442621.uQne, OMA.P_mo_442621.part4, OMA.P_mo_442621.part5⟩
  · intro h
    have := congrFun h 0
    simp at this
  · rw [OMA.P_mo_442621.hBQ]
    simp [OMA.P_mo_442621.BfQ]
