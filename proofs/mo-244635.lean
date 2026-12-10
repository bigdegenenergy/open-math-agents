import OMAStatements.S_mo_244635

open OMA.S_mo_244635
open Set

namespace OMA.P_mo_244635

def verts : Finset (ℤ × ℤ) := {(-4, -6), (-2, -6), (2, -4), (4, -2), (6, 2), (6, 4), (4, 6), (2, 6), (-2, 4), (-4, 2), (-6, -2), (-6, -4)}
def P : Set (ℝ × ℝ) := convexHull ℝ (lat '' (verts : Set (ℤ × ℤ)))
def Q : Set (ℝ × ℝ) := {z | -6 ≤ (0) * z.1 + (1) * z.2 ∧
    -10 ≤ (-1) * z.1 + (2) * z.2 ∧
    -6 ≤ (-1) * z.1 + (1) * z.2 ∧
    -10 ≤ (-2) * z.1 + (1) * z.2 ∧
    -6 ≤ (-1) * z.1 + (0) * z.2 ∧
    -10 ≤ (-1) * z.1 + (-1) * z.2 ∧
    -6 ≤ (0) * z.1 + (-1) * z.2 ∧
    -10 ≤ (1) * z.1 + (-2) * z.2 ∧
    -6 ≤ (1) * z.1 + (-1) * z.2 ∧
    -10 ≤ (2) * z.1 + (-1) * z.2 ∧
    -6 ≤ (1) * z.1 + (0) * z.2 ∧
    -10 ≤ (1) * z.1 + (1) * z.2}
def U : Set (ℝ × ℝ) := {z | -6 < (0) * z.1 + (1) * z.2 ∧
    -10 < (-1) * z.1 + (2) * z.2 ∧
    -6 < (-1) * z.1 + (1) * z.2 ∧
    -10 < (-2) * z.1 + (1) * z.2 ∧
    -6 < (-1) * z.1 + (0) * z.2 ∧
    -10 < (-1) * z.1 + (-1) * z.2 ∧
    -6 < (0) * z.1 + (-1) * z.2 ∧
    -10 < (1) * z.1 + (-2) * z.2 ∧
    -6 < (1) * z.1 + (-1) * z.2 ∧
    -10 < (2) * z.1 + (-1) * z.2 ∧
    -6 < (1) * z.1 + (0) * z.2 ∧
    -10 < (1) * z.1 + (1) * z.2}

lemma vm (v : ℤ × ℤ) (h : v ∈ verts) : lat v ∈ P :=
  subset_convexHull ℝ _ ⟨v, h, rfl⟩

lemma zmem : (0 : ℝ × ℝ) ∈ P := by
  have h := (convex_convexHull ℝ (lat '' (verts : Set (ℤ × ℤ))))
    (vm (-4,-6) (by decide)) (vm (4,6) (by decide))
    (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have he : (1/2 : ℝ) • lat (-4,-6) + (1/2 : ℝ) • lat (4,6) = (0 : ℝ × ℝ) := by
    apply Prod.ext <;> norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]
  rw [he] at h
  exact h

lemma tri (v w : ℤ × ℤ) (hv : v ∈ verts) (hw : w ∈ verts)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1) :
    s • lat v + t • lat w ∈ P := by
  have hc := convex_convexHull ℝ (lat '' (verts : Set (ℤ × ℤ)))
  by_cases hz : s+t = 0
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simpa [hs0, ht0] using zmem
  have hp : 0 < s+t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hz)
  have hh := hc (vm v hv) (vm w hw) (a := s/(s+t)) (b := t/(s+t))
    (div_nonneg hs hp.le) (div_nonneg ht hp.le) (by field_simp)
  have hh' := hc hh zmem (a := s+t) (b := 1-(s+t)) hp.le (by linarith) (by ring)
  simpa [P, smul_add, smul_smul, mul_div_cancel₀ _ (ne_of_gt hp)] using hh'

lemma pq : P ⊆ Q := by
  apply convexHull_min
  · rintro _ ⟨v, hv, rfl⟩
    simp [verts] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Q, lat]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hy a b ha hb hab
    simp only [Q, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
    rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩
    rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11⟩
    repeat' apply And.intro
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx0), mul_nonneg hb (sub_nonneg.mpr hy0)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx1), mul_nonneg hb (sub_nonneg.mpr hy1)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx2), mul_nonneg hb (sub_nonneg.mpr hy2)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx3), mul_nonneg hb (sub_nonneg.mpr hy3)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx4), mul_nonneg hb (sub_nonneg.mpr hy4)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx5), mul_nonneg hb (sub_nonneg.mpr hy5)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx6), mul_nonneg hb (sub_nonneg.mpr hy6)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx7), mul_nonneg hb (sub_nonneg.mpr hy7)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx8), mul_nonneg hb (sub_nonneg.mpr hy8)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx9), mul_nonneg hb (sub_nonneg.mpr hy9)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx10), mul_nonneg hb (sub_nonneg.mpr hy10)]
    · nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr hx11), mul_nonneg hb (sub_nonneg.mpr hy11)]

set_option maxHeartbeats 3000000 in
lemma qp : Q ⊆ P := by
  rintro ⟨x,y⟩ h
  simp only [Q, mem_ofPred_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  by_cases hc : 0 ≤ (6) * x + (-4) * y
  · by_cases hc0 : (6) * x + (-2) * y ≤ 0
    · have hh := tri (-4, -6) (-2, -6) (by decide) (by decide) (((-6) * x + (2) * y) / 12) (((6) * x + (-4) * y) / 12)
        (by linarith) (by linarith) (by linarith)
      convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
    · by_cases hc1 : (4) * x + (2) * y ≤ 0
      · have hh := tri (-2, -6) (2, -4) (by decide) (by decide) (((-4) * x + (-2) * y) / 20) (((6) * x + (-2) * y) / 20)
          (by linarith) (by linarith) (by linarith)
        convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
      · by_cases hc2 : (2) * x + (4) * y ≤ 0
        · have hh := tri (2, -4) (4, -2) (by decide) (by decide) (((-2) * x + (-4) * y) / 12) (((4) * x + (2) * y) / 12)
            (by linarith) (by linarith) (by linarith)
          convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
        · by_cases hc3 : (-2) * x + (6) * y ≤ 0
          · have hh := tri (4, -2) (6, 2) (by decide) (by decide) (((2) * x + (-6) * y) / 20) (((2) * x + (4) * y) / 20)
              (by linarith) (by linarith) (by linarith)
            convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
          · by_cases hc4 : (-4) * x + (6) * y ≤ 0
            · have hh := tri (6, 2) (6, 4) (by decide) (by decide) (((4) * x + (-6) * y) / 12) (((-2) * x + (6) * y) / 12)
                (by linarith) (by linarith) (by linarith)
              convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
            · have hh := tri (6, 4) (4, 6) (by decide) (by decide) (((6) * x + (-4) * y) / 20) (((-4) * x + (6) * y) / 20)
                (by linarith) (by linarith) (by linarith)
              convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
  · by_cases hc6 : (-6) * x + (2) * y ≤ 0
    · have hh := tri (4, 6) (2, 6) (by decide) (by decide) (((6) * x + (-2) * y) / 12) (((-6) * x + (4) * y) / 12)
        (by linarith) (by linarith) (by linarith)
      convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
    · by_cases hc7 : (-4) * x + (-2) * y ≤ 0
      · have hh := tri (2, 6) (-2, 4) (by decide) (by decide) (((4) * x + (2) * y) / 20) (((-6) * x + (2) * y) / 20)
          (by linarith) (by linarith) (by linarith)
        convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
      · by_cases hc8 : (-2) * x + (-4) * y ≤ 0
        · have hh := tri (-2, 4) (-4, 2) (by decide) (by decide) (((2) * x + (4) * y) / 12) (((-4) * x + (-2) * y) / 12)
            (by linarith) (by linarith) (by linarith)
          convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
        · by_cases hc9 : (2) * x + (-6) * y ≤ 0
          · have hh := tri (-4, 2) (-6, -2) (by decide) (by decide) (((-2) * x + (6) * y) / 20) (((-2) * x + (-4) * y) / 20)
              (by linarith) (by linarith) (by linarith)
            convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
          · by_cases hc10 : (4) * x + (-6) * y ≤ 0
            · have hh := tri (-6, -2) (-6, -4) (by decide) (by decide) (((-4) * x + (6) * y) / 12) (((2) * x + (-6) * y) / 12)
                (by linarith) (by linarith) (by linarith)
              convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring
            · have hh := tri (-6, -4) (-4, -6) (by decide) (by decide) (((-6) * x + (4) * y) / 20) (((4) * x + (-6) * y) / 20)
                (by linarith) (by linarith) (by linarith)
              convert hh using 1; apply Prod.ext <;> simp [lat, Prod.smul_mk, Prod.mk_add_mk] <;> try ring

lemma peq : P = Q := Subset.antisymm pq qp

lemma uopen : IsOpen U := by
  unfold U
  repeat' apply IsOpen.inter
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-6 : ℝ)) (g := fun z => (0) * z.1 + (1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-10 : ℝ)) (g := fun z => (-1) * z.1 + (2) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-6 : ℝ)) (g := fun z => (-1) * z.1 + (1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-10 : ℝ)) (g := fun z => (-2) * z.1 + (1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-6 : ℝ)) (g := fun z => (-1) * z.1 + (0) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-10 : ℝ)) (g := fun z => (-1) * z.1 + (-1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-6 : ℝ)) (g := fun z => (0) * z.1 + (-1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-10 : ℝ)) (g := fun z => (1) * z.1 + (-2) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-6 : ℝ)) (g := fun z => (1) * z.1 + (-1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-10 : ℝ)) (g := fun z => (2) * z.1 + (-1) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-6 : ℝ)) (g := fun z => (1) * z.1 + (0) * z.2) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ : ℝ × ℝ => (-10 : ℝ)) (g := fun z => (1) * z.1 + (1) * z.2) continuous_const (by fun_prop)

lemma uq : U ⊆ Q := by
  intro z h
  simp only [U, Q, mem_ofPred_eq] at *
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  exact ⟨h0.le,h1.le,h2.le,h3.le,h4.le,h5.le,h6.le,h7.le,h8.le,h9.le,h10.le,h11.le⟩

lemma ui : U ⊆ interior P := by
  rw [peq]
  exact interior_maximal uq uopen

set_option maxHeartbeats 3000000 in
lemma smooth : IsSmoothLatticePolygon P := by
  refine ⟨⟨verts, rfl⟩, ⟨lat (0,0), ui (by norm_num [U,lat])⟩, ?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := extremePoints_convexHull_subset hv
  simp [verts] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl 
  · refine ⟨(1, 0), (-1, 1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((1) * (x - (-4)) - (-1) * (y - (-6))), ((1) * (y - (-6)) - (0) * (x - (-4))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(2, 1), (-1, 0), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((0) * (x - (-2)) - (-1) * (y - (-6))), ((2) * (y - (-6)) - (1) * (x - (-2))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(1, 1), (-2, -1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((-1) * (x - (2)) - (-2) * (y - (-4))), ((1) * (y - (-4)) - (1) * (x - (2))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(1, 2), (-1, -1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((-1) * (x - (4)) - (-1) * (y - (-2))), ((1) * (y - (-2)) - (2) * (x - (4))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(0, 1), (-1, -2), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((-2) * (x - (6)) - (-1) * (y - (2))), ((0) * (y - (2)) - (1) * (x - (6))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(-1, 1), (0, -1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((-1) * (x - (6)) - (0) * (y - (4))), ((-1) * (y - (4)) - (1) * (x - (6))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(-1, 0), (1, -1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((-1) * (x - (4)) - (1) * (y - (6))), ((-1) * (y - (6)) - (0) * (x - (4))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(-2, -1), (1, 0), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((0) * (x - (2)) - (1) * (y - (6))), ((-2) * (y - (6)) - (-1) * (x - (2))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(-1, -1), (2, 1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((1) * (x - (-2)) - (2) * (y - (4))), ((-1) * (y - (4)) - (-1) * (x - (-2))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(-1, -2), (1, 1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((1) * (x - (-4)) - (1) * (y - (2))), ((-1) * (y - (2)) - (-2) * (x - (-4))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(0, -1), (1, 2), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((2) * (x - (-6)) - (1) * (y - (-2))), ((0) * (y - (-2)) - (-1) * (x - (-6))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
  · refine ⟨(1, -1), (0, 1), by norm_num, ?_, 1, by norm_num, ?_, ?_⟩
    · rintro ⟨x,y⟩ hx
      have h := pq hx
      simp only [Q, mem_ofPred_eq] at h
      rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨((1) * (x - (-6)) - (0) * (y - (-4))), ((1) * (y - (-4)) - (-1) * (x - (-6))), by linarith, by linarith, ?_⟩
      apply Prod.ext <;> (norm_num [lat, Prod.smul_mk, Prod.mk_add_mk]; try ring)
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]
    · rw [peq]; norm_num [Q,lat,Prod.smul_mk,Prod.mk_add_mk]

set_option maxHeartbeats 3000000 in
lemma checkB (i j : ℤ) (h : -6 ≤ (0) * i + (1) * j ∧ -10 ≤ (-1) * i + (2) * j ∧ -6 ≤ (-1) * i + (1) * j ∧ -10 ≤ (-2) * i + (1) * j ∧ -6 ≤ (-1) * i + (0) * j ∧ -10 ≤ (-1) * i + (-1) * j ∧ -6 ≤ (0) * i + (-1) * j ∧ -10 ≤ (1) * i + (-2) * j ∧ -6 ≤ (1) * i + (-1) * j ∧ -10 ≤ (2) * i + (-1) * j ∧ -6 ≤ (1) * i + (0) * j ∧ -10 ≤ (1) * i + (1) * j)
    (hn : ¬ (-6 < (0) * i + (1) * j ∧ -10 < (-1) * i + (2) * j ∧ -6 < (-1) * i + (1) * j ∧ -10 < (-2) * i + (1) * j ∧ -6 < (-1) * i + (0) * j ∧ -10 < (-1) * i + (-1) * j ∧ -6 < (0) * i + (-1) * j ∧ -10 < (1) * i + (-2) * j ∧ -6 < (1) * i + (-1) * j ∧ -10 < (2) * i + (-1) * j ∧ -6 < (1) * i + (0) * j ∧ -10 < (1) * i + (1) * j)) : Int.gcd i j ≠ 1 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hi : -6 ≤ i := by omega
  have hi' : i ≤ 6 := by omega
  have hj : -6 ≤ j := by omega
  have hj' : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> norm_num at *

end OMA.P_mo_244635
open OMA.P_mo_244635

theorem OMA.solution : type_of% @OMA.S_mo_244635.main := by
  refine ⟨P, smooth, (0,0), ui (by norm_num [U,lat]), ?_⟩
  rintro ⟨i,j⟩ hb
  have hc : IsClosed P := (Set.Finite.image _ (Finset.finite_toSet verts)).isClosed_convexHull ℝ
  rw [frontier, hc.closure_eq] at hb
  have h := pq hb.1
  have hn : lat (i,j) ∉ U := fun hu => hb.2 (ui hu)
  simp only [Q, U, mem_ofPred_eq, lat] at h hn
  norm_cast at h hn
  simpa using checkB i j h hn
