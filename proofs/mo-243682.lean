import OMAStatements.S_mo_243682

open Set FirstOrder FirstOrder.Language OMA.S_mo_243682

namespace OMA.P_mo_243682

universe u v

def det (u v : Lattice) : ℤ := u.1 * v.2 - u.2 * v.1

lemma det_comm (u v : Lattice) : det v u = - det u v := by
  dsimp [det]
  ring

lemma basisPair_iff_det (u v : Lattice) : BasisPair u v ↔ det u v = 1 ∨ det u v = -1 := by
  constructor
  · intro h
    obtain ⟨q1, hq1, _⟩ := h (1, 0)
    obtain ⟨q2, hq2, _⟩ := h (0, 1)
    have h1 : 1 = q1.1 * u.1 + q1.2 * v.1 := by
      have := congrArg Prod.fst hq1
      simpa using this
    have h2 : 0 = q1.1 * u.2 + q1.2 * v.2 := by
      have := congrArg Prod.snd hq1
      simpa using this
    have h3 : 0 = q2.1 * u.1 + q2.2 * v.1 := by
      have := congrArg Prod.fst hq2
      simpa using this
    have h4 : 1 = q2.1 * u.2 + q2.2 * v.2 := by
      have := congrArg Prod.snd hq2
      simpa using this
    have hmul : det u v * (q1.1 * q2.2 - q1.2 * q2.1) = 1 := by
      calc det u v * (q1.1 * q2.2 - q1.2 * q2.1)
          = (q1.1 * u.1 + q1.2 * v.1) * (q2.1 * u.2 + q2.2 * v.2) -
            (q2.1 * u.1 + q2.2 * v.1) * (q1.1 * u.2 + q1.2 * v.2) := by dsimp [det]; ring
        _ = 1 * 1 - 0 * 0 := by rw [← h1, ← h2, ← h3, ← h4]
        _ = 1 := by norm_num
    exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul |>.imp And.left And.left
  · intro hd p
    refine ⟨(det u v * (p.1 * v.2 - p.2 * v.1), det u v * (u.1 * p.2 - u.2 * p.1)), ?_, ?_⟩
    · rcases hd with hd | hd
      · ext <;> dsimp [det] at hd ⊢ <;> rw [hd]
        · linear_combination -p.1 * hd
        · linear_combination -p.2 * hd
      · ext <;> dsimp [det] at hd ⊢ <;> rw [hd]
        · linear_combination p.1 * hd
        · linear_combination p.2 * hd
    · intro q hq
      have h1 : p.1 = q.1 * u.1 + q.2 * v.1 := by
        have := congrArg Prod.fst hq
        simpa using this
      have h2 : p.2 = q.1 * u.2 + q.2 * v.2 := by
        have := congrArg Prod.snd hq
        simpa using this
      rcases hd with hd | hd
      · ext <;> dsimp [det] at hd ⊢ <;> rw [hd, h1, h2]
        · linear_combination -q.1 * hd
        · linear_combination -q.2 * hd
      · ext <;> dsimp [det] at hd ⊢ <;> rw [hd, h1, h2]
        · linear_combination q.1 * hd
        · linear_combination q.2 * hd

lemma basisPair_symm {u v : Lattice} (h : BasisPair u v) : BasisPair v u := by
  rw [basisPair_iff_det] at h ⊢
  rw [det_comm]
  omega

lemma spanTwo_comm (u v : Lattice) : spanTwo u v = spanTwo v u := by
  ext p
  simp only [spanTwo, mem_setOf_eq]
  constructor <;> rintro ⟨s, t, hs, ht, rfl⟩ <;> exact ⟨t, s, ht, hs, add_comm _ _⟩

lemma rationalPoint_mem_spanTwo_left (u v : Lattice) : rationalPoint u ∈ spanTwo u v :=
  ⟨1, 0, by norm_num, by norm_num, by simp⟩

lemma rationalPoint_mem_spanTwo_right (u v : Lattice) : rationalPoint v ∈ spanTwo u v :=
  ⟨0, 1, by norm_num, by norm_num, by simp⟩

lemma rationalPoint_mem_spanRay (u : Lattice) : rationalPoint u ∈ spanRay u :=
  ⟨1, by norm_num, by simp⟩

lemma zero_mem_spanRay (u : Lattice) : (0 : Point) ∈ spanRay u :=
  ⟨0, by norm_num, by simp⟩

lemma zero_mem_spanTwo (u v : Lattice) : (0 : Point) ∈ spanTwo u v :=
  ⟨0, 0, by norm_num, by norm_num, by simp⟩

lemma mem_wideCone_iff {n : ℕ} (hn : 1 ≤ n) (p : Point) :
    p ∈ wideCone n ↔ 0 ≤ p.2 ∧ p.2 ≤ (n : ℚ) * p.1 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_one, mul_zero,
      zero_add, Int.cast_one, Int.cast_zero, Int.cast_natCast]
    constructor <;> nlinarith
  · rintro ⟨hp2, hp1⟩
    refine ⟨p.1 - p.2 / (n : ℚ), p.2 / (n : ℚ), ?_, div_nonneg hp2 hn_pos.le, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hn_pos]
      linarith
    · ext <;> simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_one,
        mul_zero, zero_add, Int.cast_one, Int.cast_zero, Int.cast_natCast]
      · ring
      · field_simp [hn_pos.ne']

lemma singularCone_eq_wideCone_two : singularCone = wideCone 2 := rfl

lemma wideCone_ne_spanTwo_aux {n : ℕ} (hn : 2 ≤ n) {u v : Lattice}
    (hbp : BasisPair u v) (h : wideCone n = spanTwo u v) (hu2 : u.2 = 0) : False := by
  have hn1 : 1 ≤ n := by omega
  have hu_mem : rationalPoint u ∈ wideCone n := h ▸ rationalPoint_mem_spanTwo_left u v
  have hv_mem : rationalPoint v ∈ wideCone n := h ▸ rationalPoint_mem_spanTwo_right u v
  rw [mem_wideCone_iff hn1] at hu_mem hv_mem
  have hu1_nonneg : 0 ≤ u.1 := by
    have : (0 : ℚ) ≤ (n : ℚ) * (u.1 : ℚ) := by
      dsimp [rationalPoint] at hu_mem
      linarith
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℚ) ≤ (u.1 : ℚ) := nonneg_of_mul_nonneg_right this hn_pos
    exact_mod_cast this
  have hv2_nonneg : 0 ≤ v.2 := by
    dsimp [rationalPoint] at hv_mem
    exact_mod_cast hv_mem.1
  have hv_bound : v.2 ≤ (n : ℤ) * v.1 := by
    dsimp [rationalPoint] at hv_mem
    exact_mod_cast hv_mem.2
  have hdet := (basisPair_iff_det u v).mp hbp
  dsimp [det] at hdet
  rw [hu2, zero_mul, sub_zero] at hdet
  have hu1_eq : u.1 = 1 ∧ v.2 = 1 := by
    rcases hdet with h1 | h1
    · have : u.1 = 1 ∧ v.2 = 1 ∨ u.1 = -1 ∧ v.2 = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1
      omega
    · nlinarith
  have hv1_pos : 1 ≤ v.1 := by nlinarith
  have h1n_mem : ((1 : ℚ), (n : ℚ)) ∈ spanTwo u v := by
    rw [← h, mem_wideCone_iff hn1]
    exact ⟨Nat.cast_nonneg n, by linarith⟩
  rcases h1n_mem with ⟨s, t, hs, ht, hst⟩
  have hfst : (1 : ℚ) = s * (u.1 : ℚ) + t * (v.1 : ℚ) := by
    have := congrArg Prod.fst hst
    simpa [rationalPoint] using this
  have hsnd : (n : ℚ) = s * (u.2 : ℚ) + t * (v.2 : ℚ) := by
    have := congrArg Prod.snd hst
    simpa [rationalPoint] using this
  rw [hu1_eq.1] at hfst
  rw [hu1_eq.2, hu2] at hsnd
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_add] at hfst hsnd
  have hv1_q : (1 : ℚ) ≤ (v.1 : ℚ) := by exact_mod_cast hv1_pos
  have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  nlinarith

lemma not_smoothCone_wideCone {n : ℕ} (hn : 2 ≤ n) : ¬ SmoothCone (wideCone n) := by
  have hn1 : 1 ≤ n := by omega
  rintro (h | ⟨u, v, _, h⟩ | ⟨u, v, hbp, h⟩)
  · have h10 : ((1 : ℚ), (0 : ℚ)) ∈ origin := by
      rw [← h, mem_wideCone_iff hn1]
      simp
    simp [origin] at h10
  · have h10 : ((1 : ℚ), (0 : ℚ)) ∈ spanRay u := by
      rw [← h, mem_wideCone_iff hn1]
      simp
    have h1n : ((1 : ℚ), (n : ℚ)) ∈ spanRay u := by
      rw [← h, mem_wideCone_iff hn1]
      exact ⟨Nat.cast_nonneg n, by linarith⟩
    rcases h10 with ⟨s, hs, hst⟩
    rcases h1n with ⟨t, ht, htt⟩
    have h1 : (1 : ℚ) = s * (u.1 : ℚ) := by simpa [rationalPoint] using congrArg Prod.fst hst
    have h2 : (0 : ℚ) = s * (u.2 : ℚ) := by simpa [rationalPoint] using congrArg Prod.snd hst
    have h3 : (n : ℚ) = t * (u.2 : ℚ) := by simpa [rationalPoint] using congrArg Prod.snd htt
    have hs_ne : s ≠ 0 := by intro hs0; rw [hs0, zero_mul] at h1; norm_num at h1
    have hu2 : (u.2 : ℚ) = 0 := by
      rcases mul_eq_zero.mp h2.symm with h0 | h0
      · exact absurd h0 hs_ne
      · exact h0
    rw [hu2, mul_zero] at h3
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    linarith
  · have hu_mem : rationalPoint u ∈ wideCone n := h ▸ rationalPoint_mem_spanTwo_left u v
    have hv_mem : rationalPoint v ∈ wideCone n := h ▸ rationalPoint_mem_spanTwo_right u v
    rw [mem_wideCone_iff hn1] at hu_mem hv_mem
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ spanTwo u v := by
      rw [← h, mem_wideCone_iff hn1]
      simp
    rcases h10 with ⟨s, t, hs, ht, hst⟩
    have h1 : (1 : ℚ) = s * (u.1 : ℚ) + t * (v.1 : ℚ) := by
      simpa [rationalPoint] using congrArg Prod.fst hst
    have h2 : (0 : ℚ) = s * (u.2 : ℚ) + t * (v.2 : ℚ) := by
      simpa [rationalPoint] using congrArg Prod.snd hst
    have hu2_nn : (0 : ℚ) ≤ (u.2 : ℚ) := hu_mem.1
    have hv2_nn : (0 : ℚ) ≤ (v.2 : ℚ) := hv_mem.1
    have hsu : s * (u.2 : ℚ) = 0 := by nlinarith
    have htv : t * (v.2 : ℚ) = 0 := by nlinarith
    by_cases hs0 : s = 0
    · have ht0 : t ≠ 0 := by intro ht0; rw [hs0, ht0] at h1; norm_num at h1
      have hv2 : (v.2 : ℚ) = 0 := (mul_eq_zero.mp htv).resolve_left ht0
      have hv2_z : v.2 = 0 := by exact_mod_cast hv2
      exact wideCone_ne_spanTwo_aux hn (basisPair_symm hbp) (h.trans (spanTwo_comm u v)) hv2_z
    · have hu2 : (u.2 : ℚ) = 0 := (mul_eq_zero.mp hsu).resolve_left hs0
      have hu2_z : u.2 = 0 := by exact_mod_cast hu2
      exact wideCone_ne_spanTwo_aux hn hbp h hu2_z

lemma exposedFace_self (C : Set Point) : ExposedFace C C :=
  ⟨0, 0, fun _ _ => by norm_num, by ext p; simp⟩

lemma exposedFace_origin_of_fst_pos {C : Set Point} (h0 : (0 : Point) ∈ C)
    (hC : ∀ p ∈ C, 0 ≤ p.1 ∧ (p.1 = 0 → p = 0)) : ExposedFace origin C := by
  refine ⟨1, 0, fun p hp => ?_, ?_⟩
  · simpa using (hC p hp).1
  · ext p
    simp only [origin, mem_singleton_iff, mem_setOf_eq, one_mul, zero_mul, add_zero]
    constructor
    · rintro rfl; exact ⟨h0, rfl⟩
    · rintro ⟨hp, hp1⟩; exact (hC p hp).2 hp1

lemma exposedFace_spanRay_left {u v : Lattice} (hbp : BasisPair u v) :
    ExposedFace (spanRay u) (spanTwo u v) := by
  have hd := (basisPair_iff_det u v).mp hbp
  let d : ℤ := det u v
  have hd2 : (d : ℚ) * ((u.1 : ℚ) * (v.2 : ℚ) - (u.2 : ℚ) * (v.1 : ℚ)) = 1 := by
    have : d * det u v = 1 := by
      dsimp only [d]
      rcases hd with h | h <;> rw [h] <;> norm_num
    dsimp [det] at this
    exact_mod_cast this
  refine ⟨-((d : ℚ) * (u.2 : ℚ)), (d : ℚ) * (u.1 : ℚ), ?_, ?_⟩
  · rintro p ⟨s, t, hs, ht, rfl⟩
    have hcalc : -((d : ℚ) * (u.2 : ℚ)) * (s * (u.1 : ℚ) + t * (v.1 : ℚ)) +
        (d : ℚ) * (u.1 : ℚ) * (s * (u.2 : ℚ) + t * (v.2 : ℚ)) = t := by
      linear_combination t * hd2
    simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    linarith
  · ext p
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, 0, hs, le_rfl, by simp⟩, ?_⟩
      simp only [rationalPoint, Prod.smul_mk, smul_eq_mul]
      ring
    · rintro ⟨⟨s, t, hs, ht, rfl⟩, hzero⟩
      have hcalc : -((d : ℚ) * (u.2 : ℚ)) * (s * (u.1 : ℚ) + t * (v.1 : ℚ)) +
          (d : ℚ) * (u.1 : ℚ) * (s * (u.2 : ℚ) + t * (v.2 : ℚ)) = t := by
        linear_combination t * hd2
      have ht0 : t = 0 := by
        simpa [rationalPoint] using hcalc.symm.trans hzero
      exact ⟨s, hs, by simp [ht0]⟩

lemma exposedFace_spanRay_right {u v : Lattice} (hbp : BasisPair u v) :
    ExposedFace (spanRay v) (spanTwo u v) := by
  rw [spanTwo_comm]
  exact exposedFace_spanRay_left (basisPair_symm hbp)

lemma wideCone_lattice_fst_pos {n : ℕ} (hn : 1 ≤ n) {u : Lattice}
    (hu : rationalPoint u ∈ wideCone n) (hne : u ≠ 0) : 1 ≤ u.1 := by
  rw [mem_wideCone_iff hn] at hu
  dsimp [rationalPoint] at hu
  have hu2 : 0 ≤ u.2 := by exact_mod_cast hu.1
  have hub : u.2 ≤ (n : ℤ) * u.1 := by exact_mod_cast hu.2
  by_contra hlt
  push_neg at hlt
  have hu1 : u.1 = 0 := by nlinarith
  have hu2_0 : u.2 = 0 := by nlinarith
  exact hne (Prod.ext hu1 hu2_0)

lemma basisPair_fst_ne_zero {u v : Lattice} (hbp : BasisPair u v) : u ≠ 0 ∧ v ≠ 0 := by
  have hd := (basisPair_iff_det u v).mp hbp
  constructor <;> intro h <;> rw [h] at hd <;> simp [det] at hd

lemma unique_rat_coords_of_basisPair {u v : Lattice} (hbp : BasisPair u v)
    {a b : ℤ} {s t : ℚ}
    (h1 : (a : ℚ) * (u.1 : ℚ) + (b : ℚ) * (v.1 : ℚ) = s * (u.1 : ℚ) + t * (v.1 : ℚ))
    (h2 : (a : ℚ) * (u.2 : ℚ) + (b : ℚ) * (v.2 : ℚ) = s * (u.2 : ℚ) + t * (v.2 : ℚ)) :
    s = a ∧ t = b := by
  have hd := (basisPair_iff_det u v).mp hbp
  have hdet_q : ((u.1 : ℚ) * (v.2 : ℚ) - (u.2 : ℚ) * (v.1 : ℚ)) = 1 ∨
      ((u.1 : ℚ) * (v.2 : ℚ) - (u.2 : ℚ) * (v.1 : ℚ)) = -1 := by
    rcases hd with h | h
    · left; dsimp [det] at h; exact_mod_cast h
    · right; dsimp [det] at h; exact_mod_cast h
  rcases hdet_q with hdq | hdq
  · constructor
    · linear_combination -(v.2 : ℚ) * h1 + (v.1 : ℚ) * h2 - (s - a) * hdq
    · linear_combination (u.2 : ℚ) * h1 - (u.1 : ℚ) * h2 - (t - b) * hdq
  · constructor
    · linear_combination (v.2 : ℚ) * h1 - (v.1 : ℚ) * h2 + (s - a) * hdq
    · linear_combination -(u.2 : ℚ) * h1 + (u.1 : ℚ) * h2 + (t - b) * hdq

lemma spanRay_mem_of_subdivision_wideCone {n : ℕ} (hn : 1 ≤ n) {F : Set (Set Point)}
    (hF : Subdivision F (wideCone n)) (i : Fin (n + 1)) :
    spanRay (1, (i : ℤ)) ∈ F := by
  have hi_mem : rationalPoint (1, (i : ℤ)) ∈ ⋃₀ F := by
    rw [hF.2.2.2.2, mem_wideCone_iff hn]
    simp only [rationalPoint, Int.cast_one, Int.cast_natCast, mul_one]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  rcases hi_mem with ⟨K, hKF, hiK⟩
  have hKsub : K ⊆ wideCone n := by
    rw [← hF.2.2.2.2]
    exact subset_sUnion_of_mem hKF
  rcases hF.2.1 K hKF with rfl | ⟨u, v, hbp, rfl⟩ | ⟨u, v, hbp, rfl⟩
  · simp [origin, rationalPoint] at hiK
  · have hu1 : 1 ≤ u.1 :=
      wideCone_lattice_fst_pos hn (hKsub (rationalPoint_mem_spanRay u)) (basisPair_fst_ne_zero hbp).1
    obtain ⟨⟨a, b⟩, hab, _⟩ := hbp (1, (i : ℤ))
    rcases hiK with ⟨s, hs, hst⟩
    have h1 : (a : ℚ) * (u.1 : ℚ) + (b : ℚ) * (v.1 : ℚ) = s * (u.1 : ℚ) + 0 * (v.1 : ℚ) := by
      have ha1 : (1 : ℤ) = a * u.1 + b * v.1 := by simpa using congrArg Prod.fst hab
      have hs1 : (1 : ℚ) = s * (u.1 : ℚ) := by simpa [rationalPoint] using congrArg Prod.fst hst
      have ha1q : (1 : ℚ) = (a : ℚ) * (u.1 : ℚ) + (b : ℚ) * (v.1 : ℚ) := by exact_mod_cast ha1
      linarith
    have h2 : (a : ℚ) * (u.2 : ℚ) + (b : ℚ) * (v.2 : ℚ) = s * (u.2 : ℚ) + 0 * (v.2 : ℚ) := by
      have ha2 : (i : ℤ) = a * u.2 + b * v.2 := by simpa using congrArg Prod.snd hab
      have hs2 : (i : ℚ) = s * (u.2 : ℚ) := by simpa [rationalPoint] using congrArg Prod.snd hst
      have ha2q : (i : ℚ) = (a : ℚ) * (u.2 : ℚ) + (b : ℚ) * (v.2 : ℚ) := by exact_mod_cast ha2
      linarith
    have ⟨hsa, h0b⟩ := unique_rat_coords_of_basisPair hbp h1 h2
    have ha_nn : 0 ≤ a := by
      have : (0 : ℚ) ≤ (a : ℚ) := hsa ▸ hs
      exact_mod_cast this
    have hb0 : b = 0 := by exact_mod_cast h0b.symm
    have ha1 : (1 : ℤ) = a * u.1 + b * v.1 := by simpa using congrArg Prod.fst hab
    rw [hb0, zero_mul, add_zero] at ha1
    have ha_eq : a = 1 := by nlinarith
    have hu_eq : (1, (i : ℤ)) = u := by
      simpa [ha_eq, hb0] using hab
    rwa [hu_eq]
  · have hu1 : 1 ≤ u.1 :=
      wideCone_lattice_fst_pos hn (hKsub (rationalPoint_mem_spanTwo_left u v))
        (basisPair_fst_ne_zero hbp).1
    have hv1 : 1 ≤ v.1 :=
      wideCone_lattice_fst_pos hn (hKsub (rationalPoint_mem_spanTwo_right u v))
        (basisPair_fst_ne_zero hbp).2
    obtain ⟨⟨a, b⟩, hab, _⟩ := hbp (1, (i : ℤ))
    rcases hiK with ⟨s, t, hs, ht, hst⟩
    have h1 : (a : ℚ) * (u.1 : ℚ) + (b : ℚ) * (v.1 : ℚ) = s * (u.1 : ℚ) + t * (v.1 : ℚ) := by
      have ha1 : (1 : ℤ) = a * u.1 + b * v.1 := by simpa using congrArg Prod.fst hab
      have hs1 : (1 : ℚ) = s * (u.1 : ℚ) + t * (v.1 : ℚ) := by
        simpa [rationalPoint] using congrArg Prod.fst hst
      have ha1q : (1 : ℚ) = (a : ℚ) * (u.1 : ℚ) + (b : ℚ) * (v.1 : ℚ) := by exact_mod_cast ha1
      linarith
    have h2 : (a : ℚ) * (u.2 : ℚ) + (b : ℚ) * (v.2 : ℚ) = s * (u.2 : ℚ) + t * (v.2 : ℚ) := by
      have ha2 : (i : ℤ) = a * u.2 + b * v.2 := by simpa using congrArg Prod.snd hab
      have hs2 : (i : ℚ) = s * (u.2 : ℚ) + t * (v.2 : ℚ) := by
        simpa [rationalPoint] using congrArg Prod.snd hst
      have ha2q : (i : ℚ) = (a : ℚ) * (u.2 : ℚ) + (b : ℚ) * (v.2 : ℚ) := by exact_mod_cast ha2
      linarith
    have ⟨hsa, htb⟩ := unique_rat_coords_of_basisPair hbp h1 h2
    have ha_nn : 0 ≤ a := by
      have : (0 : ℚ) ≤ (a : ℚ) := hsa ▸ hs
      exact_mod_cast this
    have hb_nn : 0 ≤ b := by
      have : (0 : ℚ) ≤ (b : ℚ) := htb ▸ ht
      exact_mod_cast this
    have ha1 : (1 : ℤ) = a * u.1 + b * v.1 := by simpa using congrArg Prod.fst hab
    have ha_le : a ≤ a * u.1 := by nlinarith
    have hb_le : b ≤ b * v.1 := by nlinarith
    have hab_ne : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; simp at ha1
    have hab_cases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hu_eq : (1, (i : ℤ)) = u := by simpa using hab
      rw [hu_eq]
      exact hF.2.2.1 _ hKF _ (exposedFace_spanRay_left hbp)
    · have hv_eq : (1, (i : ℤ)) = v := by simpa using hab
      rw [hv_eq]
      exact hF.2.2.1 _ hKF _ (exposedFace_spanRay_right hbp)

lemma wideCone_subdivision_embed {n : ℕ} (hn : 2 ≤ n) {F : Set (Set Point)}
    (hF : Subdivision F (wideCone n)) : Nonempty (Fin (n + 1) ↪ ↥F) := by
  refine ⟨⟨fun i => ⟨spanRay (1, (i : ℤ)), spanRay_mem_of_subdivision_wideCone (by omega) hF i⟩, ?_⟩⟩
  intro i j hij
  have heq : spanRay (1, (i : ℤ)) = spanRay (1, (j : ℤ)) := congrArg Subtype.val hij
  have hi : rationalPoint (1, (i : ℤ)) ∈ spanRay (1, (j : ℤ)) := heq ▸ rationalPoint_mem_spanRay _
  rcases hi with ⟨s, hs, hst⟩
  have h1 : (1 : ℚ) = s * 1 := by simpa [rationalPoint] using congrArg Prod.fst hst
  have h2 : (i : ℚ) = s * (j : ℚ) := by simpa [rationalPoint] using congrArg Prod.snd hst
  have hs1 : s = 1 := by linarith
  rw [hs1, one_mul] at h2
  exact Fin.ext (Nat.cast_injective h2)

def rayVec (m k : ℕ) : Lattice :=
  if k = 0 then (1, 0)
  else if k ≤ m then (((m + 1 - k : ℕ) : ℤ), 1)
  else (1, 2)

lemma rayVec_fst_pos {m : ℕ} (k : ℕ) : 0 < (rayVec m k).1 := by
  unfold rayVec
  split_ifs with h0 hm
  · norm_num
  · omega
  · norm_num

lemma rayVec_mem_singularCone {m : ℕ} (k : ℕ) : rationalPoint (rayVec m k) ∈ singularCone := by
  rw [singularCone_eq_wideCone_two, mem_wideCone_iff (by omega)]
  unfold rayVec
  split_ifs with h0 hm
  · simp [rationalPoint]
  · simp only [rationalPoint, Int.cast_natCast, Int.cast_one, Nat.cast_ofNat]
    have : (1 : ℚ) ≤ ((m + 1 - k : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ m + 1 - k by omega)
    constructor <;> linarith
  · simp [rationalPoint]

lemma rayVec_det_succ {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ m) :
    det (rayVec m k) (rayVec m (k + 1)) = 1 := by
  unfold det rayVec
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, hm,
      Nat.add_sub_cancel]
    ring
  · by_cases hkm : k = m
    · subst hkm
      have h1 : ¬ k + 1 = 0 := by omega
      have h2 : ¬ k + 1 ≤ k := by omega
      simp only [h0, ↓reduceIte, le_refl, h1, h2, Nat.add_sub_cancel_left, Nat.cast_one]
      ring
    · have h1 : k ≤ m := hk
      have h2 : k + 1 ≤ m := by omega
      have h3 : ¬ k + 1 = 0 := by omega
      simp only [h0, ↓reduceIte, h1, h3, h2]
      omega

def raySlope (m k : ℕ) : ℚ := ((rayVec m k).2 : ℚ) / ((rayVec m k).1 : ℚ)

lemma raySlope_lt_succ {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ m) :
    raySlope m k < raySlope m (k + 1) := by
  unfold raySlope
  have h1 : (0 : ℚ) < ((rayVec m k).1 : ℚ) := by exact_mod_cast rayVec_fst_pos (m := m) k
  have h2 : (0 : ℚ) < ((rayVec m (k + 1)).1 : ℚ) := by exact_mod_cast rayVec_fst_pos (m := m) (k + 1)
  rw [div_lt_div_iff₀ h1 h2]
  have hd : det (rayVec m k) (rayVec m (k + 1)) = 1 := rayVec_det_succ hm hk
  dsimp [det] at hd
  have hdq : ((rayVec m k).1 : ℚ) * ((rayVec m (k + 1)).2 : ℚ) -
      ((rayVec m k).2 : ℚ) * ((rayVec m (k + 1)).1 : ℚ) = 1 := by exact_mod_cast hd
  linarith

lemma raySlope_lt_of_lt {m : ℕ} (hm : 1 ≤ m) {i j : ℕ} (hij : i < j) (hj : j ≤ m + 1) :
    raySlope m i < raySlope m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h
      exact raySlope_lt_succ hm (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (raySlope_lt_succ hm (by omega))

lemma mem_spanRay_iff {u : Lattice} (hu : 0 < u.1) (p : Point) :
    p ∈ spanRay u ↔ p = 0 ∨ (0 < p.1 ∧ p.2 / p.1 = (u.2 : ℚ) / (u.1 : ℚ)) := by
  have huq : (0 : ℚ) < (u.1 : ℚ) := by exact_mod_cast hu
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hs0 : s = 0
    · left; simp [hs0]
    · right
      have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      refine ⟨by simpa [rationalPoint] using mul_pos hspos huq, ?_⟩
      simp only [rationalPoint, Prod.smul_mk, smul_eq_mul]
      field_simp [hspos.ne', huq.ne']
  · rintro (rfl | ⟨hp1, hslope⟩)
    · exact zero_mem_spanRay u
    · refine ⟨p.1 / (u.1 : ℚ), div_nonneg hp1.le huq.le, ?_⟩
      ext <;> simp only [rationalPoint, Prod.smul_mk, smul_eq_mul]
      · field_simp [huq.ne']
      · rw [div_eq_div_iff hp1.ne' huq.ne'] at hslope
        field_simp [huq.ne']
        linarith

lemma mem_spanTwo_iff {u v : Lattice} (hu : 0 < u.1) (hv : 0 < v.1) (hd : det u v = 1)
    (p : Point) :
    p ∈ spanTwo u v ↔
      p = 0 ∨ (0 < p.1 ∧ (u.2 : ℚ) / (u.1 : ℚ) ≤ p.2 / p.1 ∧ p.2 / p.1 ≤ (v.2 : ℚ) / (v.1 : ℚ)) := by
  have huq : (0 : ℚ) < (u.1 : ℚ) := by exact_mod_cast hu
  have hvq : (0 : ℚ) < (v.1 : ℚ) := by exact_mod_cast hv
  have hdq : (u.1 : ℚ) * (v.2 : ℚ) - (u.2 : ℚ) * (v.1 : ℚ) = 1 := by
    dsimp [det] at hd; exact_mod_cast hd
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    by_cases hst : s = 0 ∧ t = 0
    · left; simp [hst.1, hst.2]
    · right
      have hp1 : 0 < s * (u.1 : ℚ) + t * (v.1 : ℚ) := by
        by_cases hs0 : s = 0
        · have ht0 : 0 < t := lt_of_le_of_ne ht (Ne.symm fun h => hst ⟨hs0, h⟩)
          nlinarith
        · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
          nlinarith
      refine ⟨by simpa [rationalPoint] using hp1, ?_, ?_⟩
      · simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
        rw [div_le_div_iff₀ huq hp1]
        nlinarith
      · simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
        rw [div_le_div_iff₀ hp1 hvq]
        nlinarith
  · rintro (rfl | ⟨hp1, hlo, hhi⟩)
    · exact zero_mem_spanTwo u v
    · rw [div_le_div_iff₀ huq hp1] at hlo
      rw [div_le_div_iff₀ hp1 hvq] at hhi
      refine ⟨(v.2 : ℚ) * p.1 - (v.1 : ℚ) * p.2, (u.1 : ℚ) * p.2 - (u.2 : ℚ) * p.1,
        by linarith, by linarith, ?_⟩
      ext <;> simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      · linear_combination -p.1 * hdq
      · linear_combination -p.2 * hdq

lemma exposedFace_origin_eq {E : Set Point} (h : ExposedFace E origin) : E = origin := by
  rcases h with ⟨a, b, _, rfl⟩
  ext p
  simp only [mem_setOf_eq, origin, mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  simp

lemma exposedFace_spanRay_cases {u : Lattice} (hu : 0 < u.1) {E : Set Point}
    (h : ExposedFace E (spanRay u)) : E = origin ∨ E = spanRay u := by
  rcases h with ⟨a, b, hnn, rfl⟩
  have hu_nn : 0 ≤ a * (u.1 : ℚ) + b * (u.2 : ℚ) := hnn _ (rationalPoint_mem_spanRay u)
  by_cases h0 : a * (u.1 : ℚ) + b * (u.2 : ℚ) = 0
  · right
    ext p
    simp only [mem_setOf_eq, and_iff_left_iff_imp]
    rintro ⟨s, hs, rfl⟩
    simp only [rationalPoint, Prod.smul_mk, smul_eq_mul]
    linear_combination s * h0
  · left
    have hpos : 0 < a * (u.1 : ℚ) + b * (u.2 : ℚ) := lt_of_le_of_ne hu_nn (Ne.symm h0)
    ext p
    simp only [mem_setOf_eq, origin, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hzero⟩
      have hmul : s * (a * (u.1 : ℚ) + b * (u.2 : ℚ)) = 0 := by
        simp only [rationalPoint, Prod.smul_mk, smul_eq_mul] at hzero
        linarith
      have hs0 : s = 0 := (mul_eq_zero.mp hmul).resolve_right hpos.ne'
      simp [hs0]
    · rintro rfl
      exact ⟨zero_mem_spanRay u, by simp⟩

lemma exposedFace_spanTwo_cases {u v : Lattice} (hbp : BasisPair u v) {E : Set Point}
    (h : ExposedFace E (spanTwo u v)) :
    E = origin ∨ E = spanRay u ∨ E = spanRay v ∨ E = spanTwo u v := by
  rcases h with ⟨a, b, hnn, rfl⟩
  have hu_nn : 0 ≤ a * (u.1 : ℚ) + b * (u.2 : ℚ) := hnn _ (rationalPoint_mem_spanTwo_left u v)
  have hv_nn : 0 ≤ a * (v.1 : ℚ) + b * (v.2 : ℚ) := hnn _ (rationalPoint_mem_spanTwo_right u v)
  by_cases hu0 : a * (u.1 : ℚ) + b * (u.2 : ℚ) = 0
  · by_cases hv0 : a * (v.1 : ℚ) + b * (v.2 : ℚ) = 0
    · right; right; right
      ext p
      simp only [mem_setOf_eq, and_iff_left_iff_imp]
      rintro ⟨s, t, hs, ht, rfl⟩
      simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      linear_combination s * hu0 + t * hv0
    · right; left
      have hvpos : 0 < a * (v.1 : ℚ) + b * (v.2 : ℚ) := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      ext p
      simp only [mem_setOf_eq]
      constructor
      · rintro ⟨⟨s, t, hs, ht, rfl⟩, hzero⟩
        have hmul : t * (a * (v.1 : ℚ) + b * (v.2 : ℚ)) = 0 := by
          simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hzero
          linear_combination hzero - s * hu0
        have ht0 : t = 0 := (mul_eq_zero.mp hmul).resolve_right hvpos.ne'
        exact ⟨s, hs, by simp [ht0]⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨⟨s, 0, hs, le_rfl, by simp⟩, ?_⟩
        simp only [rationalPoint, Prod.smul_mk, smul_eq_mul]
        linear_combination s * hu0
  · by_cases hv0 : a * (v.1 : ℚ) + b * (v.2 : ℚ) = 0
    · right; right; left
      have hupos : 0 < a * (u.1 : ℚ) + b * (u.2 : ℚ) := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      ext p
      simp only [mem_setOf_eq]
      constructor
      · rintro ⟨⟨s, t, hs, ht, rfl⟩, hzero⟩
        have hmul : s * (a * (u.1 : ℚ) + b * (u.2 : ℚ)) = 0 := by
          simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hzero
          linear_combination hzero - t * hv0
        have hs0 : s = 0 := (mul_eq_zero.mp hmul).resolve_right hupos.ne'
        exact ⟨t, ht, by simp [hs0]⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨0, t, le_rfl, ht, by simp⟩, ?_⟩
        simp only [rationalPoint, Prod.smul_mk, smul_eq_mul]
        linear_combination t * hv0
    · left
      have hupos : 0 < a * (u.1 : ℚ) + b * (u.2 : ℚ) := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hvpos : 0 < a * (v.1 : ℚ) + b * (v.2 : ℚ) := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      ext p
      simp only [mem_setOf_eq, origin, mem_singleton_iff]
      constructor
      · rintro ⟨⟨s, t, hs, ht, rfl⟩, hzero⟩
        have hsum : s * (a * (u.1 : ℚ) + b * (u.2 : ℚ)) + t * (a * (v.1 : ℚ) + b * (v.2 : ℚ)) = 0 := by
          simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hzero
          linarith
        have hs0 : s = 0 := by nlinarith
        have ht0 : t = 0 := by nlinarith
        simp [hs0, ht0]
      · rintro rfl
        exact ⟨zero_mem_spanTwo u v, by simp⟩

def fan (m : ℕ) : Set (Set Point) :=
  {origin} ∪
  (fun k : Fin (m + 2) => spanRay (rayVec m k)) '' Set.univ ∪
  (fun k : Fin (m + 1) => spanTwo (rayVec m k) (rayVec m (k + 1))) '' Set.univ

lemma exists_interval_of_bounds (f : ℕ → ℚ) (m : ℕ) (x : ℚ)
    (h0 : f 0 ≤ x) (hm : x ≤ f (m + 1)) : ∃ k ≤ m, f k ≤ x ∧ x ≤ f (k + 1) := by
  induction m with
  | zero => exact ⟨0, le_rfl, h0, hm⟩
  | succ m ih =>
    by_cases hx : x ≤ f (m + 1)
    · obtain ⟨k, hk, h1, h2⟩ := ih hx
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m + 1, le_rfl, le_of_not_ge hx, hm⟩

lemma zero_mem_of_mem_fan {m : ℕ} {K : Set Point} (hK : K ∈ fan m) : (0 : Point) ∈ K := by
  rcases hK with (rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
  · exact mem_singleton 0
  · exact zero_mem_spanRay _
  · exact zero_mem_spanTwo _ _

lemma fst_pos_of_mem_fan {m : ℕ} (hm : 1 ≤ m) {K : Set Point} (hK : K ∈ fan m) :
    ∀ p ∈ K, 0 ≤ p.1 ∧ (p.1 = 0 → p = 0) := by
  rcases hK with (rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
  · intro p hp
    rw [origin, mem_singleton_iff] at hp
    subst hp
    exact ⟨le_rfl, fun _ => rfl⟩
  · intro p hp
    rw [mem_spanRay_iff (rayVec_fst_pos k)] at hp
    rcases hp with rfl | ⟨hp1, _⟩
    · exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨hp1.le, fun h => absurd h hp1.ne'⟩
  · intro p hp
    rw [mem_spanTwo_iff (rayVec_fst_pos k) (rayVec_fst_pos (k + 1))
      (rayVec_det_succ hm (Nat.lt_succ_iff.mp k.isLt))] at hp
    rcases hp with rfl | ⟨hp1, _, _⟩
    · exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨hp1.le, fun h => absurd h hp1.ne'⟩

lemma fan_inter_exposedFace {m : ℕ} (hm : 1 ≤ m) {K K' : Set Point}
    (hK : K ∈ fan m) (hK' : K' ∈ fan m) : ExposedFace (K ∩ K') K := by
  have h0K : (0 : Point) ∈ K := zero_mem_of_mem_fan hK
  have h0K' : (0 : Point) ∈ K' := zero_mem_of_mem_fan hK'
  have hfstK := fst_pos_of_mem_fan hm hK
  rcases hK with (rfl | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · have : origin ∩ K' = origin := by
      ext p; simp only [mem_inter_iff, origin, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl; exact h0K'
    rw [this]; exact exposedFace_self origin
  · rcases hK' with (rfl | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · have : spanRay (rayVec m i) ∩ origin = origin := by
        ext p; simp only [mem_inter_iff, origin, mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl; exact h0K
      rw [this]; exact exposedFace_origin_of_fst_pos h0K hfstK
    · by_cases hij : (i : ℕ) = j
      · have : i = j := Fin.ext hij
        subst this
        rw [inter_self]; exact exposedFace_self _
      · have hne : raySlope m i ≠ raySlope m j := by
          rcases lt_or_gt_of_ne hij with h | h
          · exact (raySlope_lt_of_lt hm h (by omega)).ne
          · exact (raySlope_lt_of_lt hm h (by omega)).ne'
        have hinter : spanRay (rayVec m i) ∩ spanRay (rayVec m j) = origin := by
          ext p
          rw [mem_inter_iff, mem_spanRay_iff (rayVec_fst_pos i), mem_spanRay_iff (rayVec_fst_pos j),
            origin, mem_singleton_iff]
          constructor
          · rintro ⟨hp | ⟨_, h1⟩, hp' | ⟨_, h2⟩⟩
            · exact hp
            · exact hp
            · exact hp'
            · exact absurd (h1.symm.trans h2) hne
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hinter]; exact exposedFace_origin_of_fst_pos h0K hfstK
    · have hdj : det (rayVec m j) (rayVec m (j + 1)) = 1 :=
        rayVec_det_succ hm (Nat.lt_succ_iff.mp j.isLt)
      by_cases hij : (i : ℕ) = j ∨ (i : ℕ) = j + 1
      · have hsub : spanRay (rayVec m i) ⊆ spanTwo (rayVec m j) (rayVec m (j + 1)) := by
          rcases hij with h | h
          · rw [h]; rintro p ⟨s, hs, rfl⟩; exact ⟨s, 0, hs, le_rfl, by simp⟩
          · rw [h]; rintro p ⟨t, ht, rfl⟩; exact ⟨0, t, le_rfl, ht, by simp⟩
        rw [inter_eq_left.mpr hsub]; exact exposedFace_self _
      · have hinter : spanRay (rayVec m i) ∩ spanTwo (rayVec m j) (rayVec m (j + 1)) = origin := by
          ext p
          rw [mem_inter_iff, mem_spanRay_iff (rayVec_fst_pos i),
            mem_spanTwo_iff (rayVec_fst_pos j) (rayVec_fst_pos (j + 1)) hdj, origin,
            mem_singleton_iff]
          constructor
          · rintro ⟨hp | ⟨_, h1⟩, hp' | ⟨_, hlo, hhi⟩⟩
            · exact hp
            · exact hp
            · exact hp'
            · exfalso
              have hcases : (i : ℕ) < j ∨ (j : ℕ) + 1 < i := by omega
              rcases hcases with hlt | hgt
              · have := raySlope_lt_of_lt hm hlt (by omega)
                dsimp [raySlope] at this; linarith
              · have := raySlope_lt_of_lt hm hgt (by omega)
                dsimp [raySlope] at this; linarith
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hinter]; exact exposedFace_origin_of_fst_pos h0K hfstK
  · have hdi : det (rayVec m i) (rayVec m (i + 1)) = 1 :=
      rayVec_det_succ hm (Nat.lt_succ_iff.mp i.isLt)
    have hbpi : BasisPair (rayVec m i) (rayVec m (i + 1)) :=
      (basisPair_iff_det _ _).mpr (Or.inl hdi)
    rcases hK' with (rfl | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · have : spanTwo (rayVec m i) (rayVec m (i + 1)) ∩ origin = origin := by
        ext p; simp only [mem_inter_iff, origin, mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl; exact h0K
      rw [this]; exact exposedFace_origin_of_fst_pos h0K hfstK
    · by_cases hji : (j : ℕ) = i
      · have hsub : spanRay (rayVec m j) ⊆ spanTwo (rayVec m i) (rayVec m (i + 1)) := by
          rw [hji]; rintro p ⟨s, hs, rfl⟩; exact ⟨s, 0, hs, le_rfl, by simp⟩
        rw [inter_eq_right.mpr hsub, hji]
        exact exposedFace_spanRay_left hbpi
      · by_cases hji1 : (j : ℕ) = i + 1
        · have hsub : spanRay (rayVec m j) ⊆ spanTwo (rayVec m i) (rayVec m (i + 1)) := by
            rw [hji1]; rintro p ⟨t, ht, rfl⟩; exact ⟨0, t, le_rfl, ht, by simp⟩
          rw [inter_eq_right.mpr hsub, hji1]
          exact exposedFace_spanRay_right hbpi
        · have hinter : spanTwo (rayVec m i) (rayVec m (i + 1)) ∩ spanRay (rayVec m j) = origin := by
            ext p
            rw [mem_inter_iff, mem_spanTwo_iff (rayVec_fst_pos i) (rayVec_fst_pos (i + 1)) hdi,
              mem_spanRay_iff (rayVec_fst_pos j), origin, mem_singleton_iff]
            constructor
            · rintro ⟨hp | ⟨_, hlo, hhi⟩, hp' | ⟨_, h1⟩⟩
              · exact hp
              · exact hp
              · exact hp'
              · exfalso
                have hcases : (j : ℕ) < i ∨ (i : ℕ) + 1 < j := by omega
                rcases hcases with hlt | hgt
                · have := raySlope_lt_of_lt hm hlt (by omega)
                  dsimp [raySlope] at this; linarith
                · have := raySlope_lt_of_lt hm hgt (by omega)
                  dsimp [raySlope] at this; linarith
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
          rw [hinter]; exact exposedFace_origin_of_fst_pos h0K hfstK
    · have hdj : det (rayVec m j) (rayVec m (j + 1)) = 1 :=
        rayVec_det_succ hm (Nat.lt_succ_iff.mp j.isLt)
      by_cases hij : (i : ℕ) = j
      · have : i = j := Fin.ext hij
        subst this
        rw [inter_self]; exact exposedFace_self _
      · by_cases hj1i : (j : ℕ) + 1 = i
        · have hinter : spanTwo (rayVec m i) (rayVec m (i + 1)) ∩
              spanTwo (rayVec m j) (rayVec m (j + 1)) = spanRay (rayVec m i) := by
            ext p
            rw [mem_inter_iff, mem_spanTwo_iff (rayVec_fst_pos i) (rayVec_fst_pos (i + 1)) hdi,
              mem_spanTwo_iff (rayVec_fst_pos j) (rayVec_fst_pos (j + 1)) hdj,
              mem_spanRay_iff (rayVec_fst_pos i)]
            constructor
            · rintro ⟨hp | ⟨hp1, hlo1, _⟩, hp' | ⟨_, _, hhi2⟩⟩
              · exact Or.inl hp
              · exact Or.inl hp
              · exact Or.inl hp'
              · right; refine ⟨hp1, ?_⟩
                rw [hj1i] at hhi2
                linarith
            · rintro (rfl | ⟨hp1, heq⟩)
              · exact ⟨Or.inl rfl, Or.inl rfl⟩
              · have h1 := raySlope_lt_succ hm (Nat.lt_succ_iff.mp i.isLt)
                have h2 := raySlope_lt_succ hm (Nat.lt_succ_iff.mp j.isLt)
                dsimp [raySlope] at h1 h2
                rw [hj1i] at h2
                exact ⟨Or.inr ⟨hp1, by linarith, by linarith⟩,
                  Or.inr ⟨hp1, by linarith, by rw [hj1i]; linarith⟩⟩
          rw [hinter]; exact exposedFace_spanRay_left hbpi
        · by_cases hi1j : (i : ℕ) + 1 = j
          · have hinter : spanTwo (rayVec m i) (rayVec m (i + 1)) ∩
                spanTwo (rayVec m j) (rayVec m (j + 1)) = spanRay (rayVec m (i + 1)) := by
              ext p
              rw [mem_inter_iff, mem_spanTwo_iff (rayVec_fst_pos i) (rayVec_fst_pos (i + 1)) hdi,
                mem_spanTwo_iff (rayVec_fst_pos j) (rayVec_fst_pos (j + 1)) hdj,
                mem_spanRay_iff (rayVec_fst_pos (i + 1))]
              constructor
              · rintro ⟨hp | ⟨hp1, _, hhi1⟩, hp' | ⟨_, hlo2, _⟩⟩
                · exact Or.inl hp
                · exact Or.inl hp
                · exact Or.inl hp'
                · right; refine ⟨hp1, ?_⟩
                  rw [← hi1j] at hlo2
                  linarith
              · rintro (rfl | ⟨hp1, heq⟩)
                · exact ⟨Or.inl rfl, Or.inl rfl⟩
                · have h1 := raySlope_lt_succ hm (Nat.lt_succ_iff.mp i.isLt)
                  have h2 := raySlope_lt_succ hm (Nat.lt_succ_iff.mp j.isLt)
                  dsimp [raySlope] at h1 h2
                  rw [← hi1j] at h2
                  exact ⟨Or.inr ⟨hp1, by linarith, by linarith⟩,
                    Or.inr ⟨hp1, by rw [← hi1j]; linarith, by rw [← hi1j]; linarith⟩⟩
            rw [hinter]; exact exposedFace_spanRay_right hbpi
          · have hinter : spanTwo (rayVec m i) (rayVec m (i + 1)) ∩
                spanTwo (rayVec m j) (rayVec m (j + 1)) = origin := by
              ext p
              rw [mem_inter_iff, mem_spanTwo_iff (rayVec_fst_pos i) (rayVec_fst_pos (i + 1)) hdi,
                mem_spanTwo_iff (rayVec_fst_pos j) (rayVec_fst_pos (j + 1)) hdj,
                origin, mem_singleton_iff]
              constructor
              · rintro ⟨hp | ⟨_, hlo1, hhi1⟩, hp' | ⟨_, hlo2, hhi2⟩⟩
                · exact hp
                · exact hp
                · exact hp'
                · exfalso
                  have hcases : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
                  rcases hcases with hlt | hgt
                  · have := raySlope_lt_of_lt hm hlt (by omega)
                    dsimp [raySlope] at this; linarith
                  · have := raySlope_lt_of_lt hm hgt (by omega)
                    dsimp [raySlope] at this; linarith
              · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
            rw [hinter]; exact exposedFace_origin_of_fst_pos h0K hfstK

lemma fan_subdivision {m : ℕ} (hm : 1 ≤ m) : Subdivision (fan m) singularCone := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((Set.finite_singleton origin).union (Set.finite_univ.image _)).union
      (Set.finite_univ.image _)
  · intro K hK
    rcases hK with (rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
    · exact Or.inl rfl
    · right; left
      by_cases hkm : (k : ℕ) ≤ m
      · exact ⟨rayVec m k, rayVec m (k + 1),
          (basisPair_iff_det _ _).mpr (Or.inl (rayVec_det_succ hm hkm)), rfl⟩
      · have hk_eq : (k : ℕ) = m + 1 := by omega
        dsimp only
        rw [hk_eq]
        exact ⟨rayVec m (m + 1), rayVec m m,
          basisPair_symm ((basisPair_iff_det _ _).mpr (Or.inl (rayVec_det_succ hm le_rfl))), rfl⟩
    · right; right
      exact ⟨rayVec m k, rayVec m (k + 1),
        (basisPair_iff_det _ _).mpr (Or.inl (rayVec_det_succ hm (Nat.lt_succ_iff.mp k.isLt))), rfl⟩
  · intro K hK E hE
    rcases hK with (rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
    · rw [exposedFace_origin_eq hE]
      exact Or.inl (Or.inl rfl)
    · rcases exposedFace_spanRay_cases (rayVec_fst_pos k) hE with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨k, trivial, rfl⟩)
    · have hbp : BasisPair (rayVec m k) (rayVec m (k + 1)) :=
        (basisPair_iff_det _ _).mpr (Or.inl (rayVec_det_succ hm (Nat.lt_succ_iff.mp k.isLt)))
      rcases exposedFace_spanTwo_cases hbp hE with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨⟨k, by omega⟩, trivial, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨k + 1, by omega⟩, trivial, rfl⟩)
      · exact Or.inr ⟨k, trivial, rfl⟩
  · intro K hK K' hK'
    exact ⟨fan_inter_exposedFace hm hK hK', by rw [inter_comm]; exact fan_inter_exposedFace hm hK' hK⟩
  · ext p
    constructor
    · rintro ⟨K, hK, hp⟩
      rcases hK with (rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
      · rw [origin, mem_singleton_iff] at hp
        subst hp; exact zero_mem_spanTwo _ _
      · rcases hp with ⟨s, hs, rfl⟩
        have hk := rayVec_mem_singularCone (m := m) k
        rw [singularCone_eq_wideCone_two, mem_wideCone_iff (by omega)] at hk ⊢
        simp only [rationalPoint, Prod.smul_mk, smul_eq_mul] at hk ⊢
        constructor <;> nlinarith
      · rcases hp with ⟨s, t, hs, ht, rfl⟩
        have hk1 := rayVec_mem_singularCone (m := m) k
        have hk2 := rayVec_mem_singularCone (m := m) (k + 1)
        rw [singularCone_eq_wideCone_two, mem_wideCone_iff (by omega)] at hk1 hk2 ⊢
        simp only [rationalPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hk1 hk2 ⊢
        constructor <;> nlinarith
    · intro hp
      by_cases hp0 : p = 0
      · subst hp0
        exact ⟨origin, Or.inl (Or.inl rfl), mem_singleton 0⟩
      · rw [singularCone_eq_wideCone_two, mem_wideCone_iff (by omega)] at hp
        norm_num at hp
        have hp1 : 0 < p.1 := by
          by_contra hle
          push_neg at hle
          have h1 : p.1 = 0 := by linarith
          have h2 : p.2 = 0 := by linarith
          exact hp0 (Prod.ext h1 h2)
        have hslope0 : raySlope m 0 ≤ p.2 / p.1 := by
          unfold raySlope rayVec
          simp only [↓reduceIte, Int.cast_zero, Int.cast_one, zero_div]
          exact div_nonneg hp.1 hp1.le
        have hslopem : p.2 / p.1 ≤ raySlope m (m + 1) := by
          unfold raySlope rayVec
          have h1 : ¬ m + 1 = 0 := by omega
          have h2 : ¬ m + 1 ≤ m := by omega
          simp only [h1, ↓reduceIte, h2, Int.cast_ofNat, Int.cast_one, div_one]
          rw [div_le_iff₀ hp1]
          linarith
        obtain ⟨k, hk, hlo, hhi⟩ := exists_interval_of_bounds (raySlope m) m (p.2 / p.1) hslope0 hslopem
        refine ⟨spanTwo (rayVec m k) (rayVec m (k + 1)),
          Or.inr ⟨⟨k, by omega⟩, trivial, rfl⟩, ?_⟩
        rw [mem_spanTwo_iff (rayVec_fst_pos k) (rayVec_fst_pos (k + 1)) (rayVec_det_succ hm hk)]
        exact Or.inr ⟨hp1, hlo, hhi⟩

lemma fan_embed {m : ℕ} (hm : 1 ≤ m) : Nonempty (Fin (m + 2) ↪ ↥(fan m)) := by
  refine ⟨⟨fun k => ⟨spanRay (rayVec m k), Or.inl (Or.inr ⟨k, trivial, rfl⟩)⟩, ?_⟩⟩
  intro i j hij
  have heq : spanRay (rayVec m i) = spanRay (rayVec m j) := congrArg Subtype.val hij
  have hi : rationalPoint (rayVec m i) ∈ spanRay (rayVec m j) := heq ▸ rationalPoint_mem_spanRay _
  rw [mem_spanRay_iff (rayVec_fst_pos j)] at hi
  rcases hi with h0 | ⟨_, hslope⟩
  · have hpos : (0 : ℚ) < ((rayVec m i).1 : ℚ) := by exact_mod_cast rayVec_fst_pos (m := m) i
    have : ((rayVec m i).1 : ℚ) = 0 := by simpa [rationalPoint] using congrArg Prod.fst h0
    linarith
  · by_contra hne
    have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := raySlope_lt_of_lt hm hlt (by omega)
      dsimp [raySlope, rationalPoint] at this hslope
      linarith
    · have := raySlope_lt_of_lt hm hgt (by omega)
      dsimp [raySlope, rationalPoint] at this hslope
      linarith

lemma singularCone_arbitrary_subdivision (n : ℕ) :
    ∃ F : Set (Set Point), Subdivision F singularCone ∧ Nonempty (Fin n ↪ ↥F) := by
  let m := max 1 n
  have hm : 1 ≤ m := le_max_left 1 n
  obtain ⟨e⟩ := fan_embed hm
  refine ⟨fan m, fan_subdivision hm, ⟨(Fin.castLEEmb (by omega)).trans e⟩⟩

lemma not_compact_obstruction {L : FirstOrder.Language.{u, v}} (T : L.Theory)
    (count : ℕ → L.Sentence)
    (hfin : ∀ M : Theory.ModelType.{u, v, max u v} T, ∃ n, ¬ (M ⊨ count n))
    (hbound : ∀ N : ℕ, ∃ M : Theory.ModelType.{u, v, max u v} T, ∀ k ≤ N, M ⊨ count k) :
    False := by
  let Tseq : ℕ → L.Theory := fun N => T ∪ (count '' {k : ℕ | k ≤ N})
  have hmono : Monotone Tseq := by
    intro a b hab
    exact union_subset_union_right T (image_mono fun k hk => le_trans hk hab)
  have hsat : ∀ N, (Tseq N).IsSatisfiable := by
    intro N
    obtain ⟨M, hM⟩ := hbound N
    have hmodel : M ⊨ Tseq N := by
      refine ⟨fun φ hφ => ?_⟩
      rcases hφ with hφT | ⟨k, hk, rfl⟩
      · exact M.is_model.realize_of_mem φ hφT
      · exact hM k hk
    exact ⟨Theory.ModelType.of (Tseq N) M⟩
  have hunion : Theory.IsSatisfiable (⋃ N, Tseq N) :=
    (Theory.isSatisfiable_directed_union_iff hmono.directed_le).mpr hsat
  obtain ⟨M⟩ := hunion
  have hMT : M ⊨ T :=
    M.is_model.mono (subset_trans subset_union_left (subset_iUnion Tseq 0))
  obtain ⟨n, hn⟩ := hfin (Theory.ModelType.of T M)
  have hmem : count n ∈ ⋃ N, Tseq N :=
    mem_iUnion.mpr ⟨n, Or.inr ⟨n, show n ≤ n from le_rfl, rfl⟩⟩
  exact hn (M.is_model.realize_of_mem (count n) hmem)

lemma not_finiteResolutionTheory {L : FirstOrder.Language.{u, v}} (T : L.Theory)
    (count : ℕ → L.Sentence) : ¬ FiniteResolutionTheory T count := by
  rintro ⟨hfin, hsub⟩
  refine not_compact_obstruction T count hfin fun N => ?_
  obtain ⟨F, hF, ⟨e⟩⟩ := singularCone_arbitrary_subdivision (N + 1)
  obtain ⟨M, hM⟩ := hsub F hF
  exact ⟨M, fun k hk => hM k ⟨(Fin.castLEEmb (by omega)).trans e⟩⟩

lemma not_resolvesWideConeFamily {L : FirstOrder.Language.{u, v}} (T : L.Theory)
    (count : ℕ → L.Sentence) : ¬ ResolvesWideConeFamily T count := by
  rintro ⟨hfin, hwide⟩
  refine not_compact_obstruction T count hfin fun N => ?_
  let n := max 2 N
  obtain ⟨F, hF, M, hM⟩ := hwide n (le_max_left 2 N)
  obtain ⟨e⟩ := wideCone_subdivision_embed (le_max_left 2 N) hF
  exact ⟨M, fun k hk => hM k ⟨(Fin.castLEEmb (by omega)).trans e⟩⟩

lemma not_coneUniverseResolutionTheory {L : FirstOrder.Language.{u, v}} (T : L.Theory) :
    ¬ ConeUniverseResolutionTheory T := by
  rintro ⟨hfin, hsub⟩
  refine not_finiteResolutionTheory T (Sentence.cardGe L) ⟨?_, ?_⟩
  · intro M
    haveI : Finite M := hfin M
    haveI : Fintype M := Fintype.ofFinite M
    refine ⟨Fintype.card M + 1, ?_⟩
    rw [Sentence.realize_cardGe, Cardinal.mk_fintype]
    exact_mod_cast Nat.not_succ_le_self (Fintype.card M)
  · intro F hF
    obtain ⟨M, ⟨e⟩⟩ := hsub F hF
    refine ⟨M, fun n ⟨f⟩ => ?_⟩
    rw [Sentence.realize_cardGe]
    have hcard : Cardinal.lift.{max u v} (Cardinal.mk (Fin n)) ≤ Cardinal.lift.{0} (Cardinal.mk M) :=
      Cardinal.lift_mk_le'.mpr ⟨f.trans e.symm.toEmbedding⟩
    simpa using hcard

end OMA.P_mo_243682

theorem OMA.solution : type_of% @OMA.S_mo_243682.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_243682.not_smoothCone_wideCone (n := 2) le_rfl
  · exact OMA.P_mo_243682.singularCone_arbitrary_subdivision
  · intro n hn
    exact ⟨OMA.P_mo_243682.not_smoothCone_wideCone hn,
      fun F hF => OMA.P_mo_243682.wideCone_subdivision_embed hn hF⟩
  · intro L T count
    exact OMA.P_mo_243682.not_finiteResolutionTheory T count
  · intro L T count
    exact OMA.P_mo_243682.not_resolvesWideConeFamily T count
  · intro L T
    exact OMA.P_mo_243682.not_coneUniverseResolutionTheory T
