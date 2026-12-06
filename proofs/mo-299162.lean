import OMAStatements.S_mo_299162

open OMA.S_mo_299162 Matrix

namespace OMA.P_mo_299162

noncomputable def ext {N : ℕ} (u : Fin N → ℝ) (z : ℤ) : ℝ :=
  if h : 0 ≤ z ∧ z < N then u ⟨z.toNat, by omega⟩ else 0

lemma ext_fin {N : ℕ} (u : Fin N → ℝ) (k : Fin N) : ext u ((k : ℕ) : ℤ) = u k := by
  have := k.isLt
  unfold ext
  rw [dif_pos (by omega)]
  congr 1

lemma ext_ne {N : ℕ} (u : Fin N → ℝ) (z : ℤ) (h : ext u z ≠ 0) :
    ∃ zf : Fin N, ((zf : ℕ) : ℤ) = z ∧ ext u z = u zf := by
  by_cases hz : 0 ≤ z ∧ z < N
  · refine ⟨⟨z.toNat, by omega⟩, by simp only [Fin.val_mk]; omega, ?_⟩
    unfold ext; rw [dif_pos hz]
  · unfold ext at h; rw [dif_neg hz] at h; exact absurd rfl h

lemma sum_ite_ext {N : ℕ} (u : Fin N → ℝ) (z : ℤ) :
    ∑ k : Fin N, (if ((k : ℕ) : ℤ) = z then u k else 0) = ext u z := by
  by_cases hz : 0 ≤ z ∧ z < N
  · rw [Finset.sum_eq_single ⟨z.toNat, by omega⟩]
    · rw [if_pos (by simp only [Fin.val_mk]; omega)]
      unfold ext; rw [dif_pos hz]
    · intro b _ hb
      rw [if_neg]
      intro hbz; apply hb; ext; simp only [Fin.val_mk]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold ext; rw [dif_neg hz]
    apply Finset.sum_eq_zero
    intro k _
    have := k.isLt
    rw [if_neg]; omega

lemma mulVec_eq (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (N : ℕ) (u : Fin N → ℝ) (j : Fin N) :
    (schrodingerMat v θ ω E a N *ᵥ u) j =
      ext u (((j : ℕ) : ℤ) - 1) + ext u (((j : ℕ) : ℤ) + 1) +
      (v (θ + ((a + ((j : ℕ) : ℤ) : ℤ) : ℝ) * ω) - E) * u j := by
  have h1 : ∀ k : Fin N, schrodingerMat v θ ω E a N j k * u k =
      (if ((k : ℕ) : ℤ) = ((j : ℕ) : ℤ) - 1 then u k else 0) +
      (if ((k : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1 then u k else 0) +
      (if ((k : ℕ) : ℤ) = ((j : ℕ) : ℤ) then
        (fun k' : Fin N => (v (θ + ((a + ((j : ℕ) : ℤ) : ℤ) : ℝ) * ω) - E) * u k') k else 0) := by
    intro k
    have e : (j = k) ↔ ((k : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by rw [Fin.ext_iff]; omega
    unfold schrodingerMat
    simp only [e]
    split_ifs <;> first | omega | ring
  simp only [Matrix.mulVec, dotProduct, h1, Finset.sum_add_distrib, sum_ite_ext, ext_fin]

lemma ext_sub {N n s : ℕ} (hs : s + n ≤ N) (u : Fin N → ℝ) (z : ℤ) :
    ext (fun k : Fin n => u ⟨s + k, by have := k.isLt; omega⟩) z =
      if 0 ≤ z ∧ z < n then ext u ((s : ℤ) + z) else 0 := by
  by_cases h : 0 ≤ z ∧ z < n
  · rw [if_pos h]
    unfold ext
    rw [dif_pos h, dif_pos (by omega)]
    beta_reduce
    apply congrArg u; apply Fin.ext; simp only [Fin.val_mk]; omega
  · rw [if_neg h]; unfold ext; rw [dif_neg h]

lemma block_eq (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (N n s : ℕ) (hs : s + n ≤ N)
    (u : Fin N → ℝ) (i : Fin n) :
    (schrodingerMat v θ ω E (a + (s : ℤ)) n *ᵥ
        (fun k : Fin n => u ⟨s + k, by have := k.isLt; omega⟩)) i =
      (schrodingerMat v θ ω E a N *ᵥ u) ⟨s + i, by have := i.isLt; omega⟩
      - (if (i : ℕ) = 0 then ext u (((s + (i : ℕ) : ℕ) : ℤ) - 1) else 0)
      - (if (i : ℕ) = n - 1 then ext u (((s + (i : ℕ) : ℕ) : ℤ) + 1) else 0) := by
  have hi := i.isLt
  rw [mulVec_eq, mulVec_eq, ext_sub hs, ext_sub hs]
  simp only [Fin.val_mk]
  have hv : v (θ + (((a + (s : ℤ)) + ((i : ℕ) : ℤ) : ℤ) : ℝ) * ω) =
      v (θ + ((a + ((s + (i : ℕ) : ℕ) : ℤ) : ℤ) : ℝ) * ω) := by
    congr 2; push_cast; ring
  have e1 : ((s : ℤ) + (((i : ℕ) : ℤ) - 1)) = (((s + (i : ℕ) : ℕ) : ℤ) - 1) := by push_cast; ring
  have e2 : ((s : ℤ) + (((i : ℕ) : ℤ) + 1)) = (((s + (i : ℕ) : ℕ) : ℤ) + 1) := by push_cast; ring
  rw [hv, e1, e2]
  split_ifs <;> first | omega | ring

lemma sum_single {n : ℕ} (h : Fin n → ℝ) (i0 : Fin n) (k : ℕ) (hk : (i0 : ℕ) = k) :
    ∑ i : Fin n, (if (i : ℕ) = k then h i else 0) = h i0 := by
  rw [Finset.sum_eq_single i0]
  · rw [if_pos hk]
  · intro b _ hb; rw [if_neg]; intro hbk; apply hb; ext; omega
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma ident (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (N n s : ℕ) (hs : s + n ≤ N)
    (G' : Matrix (Fin n) (Fin n) ℝ)
    (hG : G' * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1) (u : Fin N → ℝ)
    (m i0 i1 : Fin n) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = n - 1) :
    u ⟨s + m, by have := m.isLt; omega⟩ =
      ∑ i : Fin n, G' m i * (schrodingerMat v θ ω E a N *ᵥ u) ⟨s + i, by have := i.isLt; omega⟩
      - G' m i0 * ext u (((s + (i0 : ℕ) : ℕ) : ℤ) - 1)
      - G' m i1 * ext u (((s + (i1 : ℕ) : ℕ) : ℤ) + 1) := by
  have e : (fun i : Fin n => (schrodingerMat v θ ω E a N *ᵥ u) ⟨s + i, by have := i.isLt; omega⟩
      - (if (i : ℕ) = 0 then ext u (((s + (i : ℕ) : ℕ) : ℤ) - 1) else 0)
      - (if (i : ℕ) = n - 1 then ext u (((s + (i : ℕ) : ℕ) : ℤ) + 1) else 0)) =
      schrodingerMat v θ ω E (a + (s : ℤ)) n *ᵥ
        (fun k : Fin n => u ⟨s + k, by have := k.isLt; omega⟩) :=
    funext (fun i => (block_eq v θ ω E a N n s hs u i).symm)
  have key : (fun k : Fin n => u ⟨s + k, by have := k.isLt; omega⟩) =
      G' *ᵥ (fun i : Fin n => (schrodingerMat v θ ω E a N *ᵥ u) ⟨s + i, by have := i.isLt; omega⟩
      - (if (i : ℕ) = 0 then ext u (((s + (i : ℕ) : ℕ) : ℤ) - 1) else 0)
      - (if (i : ℕ) = n - 1 then ext u (((s + (i : ℕ) : ℕ) : ℤ) + 1) else 0)) := by
    rw [e, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
  have k2 := congrFun key m
  rw [k2]
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [sum_single _ i0 0 h0, sum_single _ i1 (n - 1) h1]

lemma exp_neg3 : 2 * Real.exp (-3) ≤ 1 / 2 := by
  have h1 := Real.add_one_le_exp 3
  have h2 : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-3)]

lemma ME (c e : ℝ) (hc : 0 < c) (n N s : ℕ) (hkey : e + c - c * n / 20 ≤ -3)
    (hs : s + n ≤ N) (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (G' : Matrix (Fin n) (Fin n) ℝ)
    (hG : G' * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1)
    (x : Fin N) (m : Fin n) (hm : s + (m : ℕ) = x)
    (hcov : ∀ y : Fin N, |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| < (n : ℝ) / 10 →
      s ≤ (y : ℕ) ∧ (y : ℕ) < s + n)
    (hbd : ∀ i j : Fin n, |G' i j| < Real.exp (-c * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + e))
    (u : Fin N → ℝ) (y : ℝ) (B : ℝ)
    (hB : ∀ z : ℤ, |ext u z| * Real.exp (c / 2 * |(z : ℝ) - y|) ≤ B) :
    |u x| * Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|) ≤
      |∑ i : Fin n, G' m i * (schrodingerMat v θ ω E a N *ᵥ u) ⟨s + i, by have := i.isLt; omega⟩|
        * Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|) + 2 * Real.exp (-3) * B := by
  have hmn := m.isLt
  have hn : 0 < n := by omega
  have hid := ident v θ ω E a N n s hs G' hG u m ⟨0, hn⟩ ⟨n - 1, by omega⟩ rfl rfl
  have hx : u x = u ⟨s + m, by omega⟩ := by congr 1; ext; simp only [Fin.val_mk]; omega
  rw [hx, hid]
  have hxr : ((x : ℕ) : ℝ) = (s : ℝ) + ((m : ℕ) : ℝ) := by rw [← hm]; push_cast; ring
  have hBnn : 0 ≤ B := le_trans (by positivity) (hB 0)
  have hzgen : ∀ z : ℤ, (z < s ∨ (s : ℤ) + n ≤ z) → ext u z ≠ 0 →
      (n : ℝ) / 10 ≤ |((x : ℕ) : ℝ) - (z : ℝ)| := by
    intro z hz hne
    obtain ⟨zf, hzf, _⟩ := ext_ne u z hne
    by_contra hlt
    push Not at hlt
    have hzr : ((zf : ℕ) : ℝ) = (z : ℝ) := by rw [← hzf]; norm_cast
    rw [← hzr] at hlt
    have := hcov zf hlt
    omega
  have bnd : ∀ (i : Fin n) (z : ℤ), |((m : ℕ) : ℝ) - ((i : ℕ) : ℝ)| + 1 = |((x : ℕ) : ℝ) - (z : ℝ)| →
      (z < s ∨ (s : ℤ) + n ≤ z) →
      |G' m i * ext u z| * Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|) ≤ Real.exp (-3) * B := by
    intro i z hd hz
    by_cases h0 : ext u z = 0
    · rw [h0, mul_zero, abs_zero, zero_mul]; positivity
    · have hD := hzgen z hz h0
      have hg := hbd m i
      have hb := hB z
      have hW : Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|) ≤
          Real.exp (c / 2 * |((x : ℕ) : ℝ) - (z : ℝ)|) * Real.exp (c / 2 * |(z : ℝ) - y|) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have := abs_sub_le ((x : ℕ) : ℝ) (z : ℝ) y
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ c / 2)
        linarith
      have h3 := mul_le_mul_of_nonneg_left hD hc.le
      have h4 : |((m : ℕ) : ℝ) - ((i : ℕ) : ℝ)| = |((x : ℕ) : ℝ) - (z : ℝ)| - 1 := by linarith
      rw [h4] at hg
      calc |G' m i * ext u z| * Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|)
          = |G' m i| * |ext u z| * Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|) := by rw [abs_mul]
        _ ≤ Real.exp (-c * (|((x : ℕ) : ℝ) - (z : ℝ)| - 1) + e) * |ext u z| *
            (Real.exp (c / 2 * |((x : ℕ) : ℝ) - (z : ℝ)|) * Real.exp (c / 2 * |(z : ℝ) - y|)) := by
          gcongr
        _ = Real.exp (-c * (|((x : ℕ) : ℝ) - (z : ℝ)| - 1) + e + c / 2 * |((x : ℕ) : ℝ) - (z : ℝ)|) *
            (|ext u z| * Real.exp (c / 2 * |(z : ℝ) - y|)) := by simp only [Real.exp_add]; ring
        _ ≤ Real.exp (-3) * B := by
          apply mul_le_mul (Real.exp_le_exp.mpr ?_) hb (by positivity) (Real.exp_pos _).le
          linarith
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmr : ((m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have b0 := bnd ⟨0, hn⟩ (((s + ((⟨0, hn⟩ : Fin n) : ℕ) : ℕ) : ℤ) - 1) (by
    simp only [Fin.val_mk]; push_cast; rw [hxr, sub_zero]
    rw [show (s : ℝ) + ((m : ℕ) : ℝ) - ((s : ℝ) + 0 - 1) = ((m : ℕ) : ℝ) + 1 by ring]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]) (by
    left; simp only [Fin.val_mk]; omega)
  have b1 := bnd ⟨n - 1, by omega⟩ (((s + ((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℕ) : ℤ) + 1) (by
    simp only [Fin.val_mk]; push_cast; rw [hxr, hn1]
    rw [show (s : ℝ) + ((m : ℕ) : ℝ) - ((s : ℝ) + ((n : ℝ) - 1) + 1) = ((m : ℕ) : ℝ) - n by ring]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring) (by
    right; simp only [Fin.val_mk]; omega)
  set S := ∑ i : Fin n, G' m i * (schrodingerMat v θ ω E a N *ᵥ u) ⟨s + i, by have := i.isLt; omega⟩
  set W := Real.exp (c / 2 * |((x : ℕ) : ℝ) - y|)
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have tri : |S - G' m ⟨0, hn⟩ * ext u (((s + ((⟨0, hn⟩ : Fin n) : ℕ) : ℕ) : ℤ) - 1)
      - G' m ⟨n - 1, by omega⟩ * ext u (((s + ((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℕ) : ℤ) + 1)| ≤
      |S| + |G' m ⟨0, hn⟩ * ext u (((s + ((⟨0, hn⟩ : Fin n) : ℕ) : ℕ) : ℤ) - 1)|
      + |G' m ⟨n - 1, by omega⟩ * ext u (((s + ((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℕ) : ℤ) + 1)| := by
    have := abs_sub (S - G' m ⟨0, hn⟩ * ext u (((s + ((⟨0, hn⟩ : Fin n) : ℕ) : ℕ) : ℤ) - 1))
      (G' m ⟨n - 1, by omega⟩ * ext u (((s + ((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℕ) : ℤ) + 1))
    have := abs_sub S (G' m ⟨0, hn⟩ * ext u (((s + ((⟨0, hn⟩ : Fin n) : ℕ) : ℕ) : ℤ) - 1))
    linarith
  have := mul_le_mul_of_nonneg_right tri hW
  nlinarith

lemma Sbound (c e : ℝ) (hc : 0 < c) (n N s : ℕ) (hs : s + n ≤ N)
    (G' : Matrix (Fin n) (Fin n) ℝ)
    (hbd : ∀ i j : Fin n, |G' i j| < Real.exp (-c * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + e))
    (x : Fin N) (m : Fin n) (hm : s + (m : ℕ) = x) (j : Fin N) :
    |∑ i : Fin n, G' m i * (if (⟨s + i, by have := i.isLt; omega⟩ : Fin N) = j then (1 : ℝ) else 0)|
      * Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) ≤ Real.exp e := by
  by_cases hj : s ≤ (j : ℕ) ∧ (j : ℕ) < s + n
  · set i0 : Fin n := ⟨(j : ℕ) - s, by omega⟩ with hi0
    rw [Finset.sum_eq_single i0]
    · rw [if_pos (by ext; simp only [hi0, Fin.val_mk]; omega), mul_one]
      have hg := hbd m i0
      have hD : |((m : ℕ) : ℝ) - ((i0 : ℕ) : ℝ)| = |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        have h1 : ((x : ℕ) : ℝ) = s + ((m : ℕ) : ℝ) := by rw [← hm]; push_cast; ring
        have h2 : ((j : ℕ) : ℝ) = s + ((i0 : ℕ) : ℝ) := by
          simp only [hi0, Fin.val_mk]; rw [Nat.cast_sub hj.1]; ring
        rw [h1, h2]; ring_nf
      rw [hD] at hg
      calc |G' m i0| * Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)
          ≤ Real.exp (-c * |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + e) *
            Real.exp (c / 2 * |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by gcongr
        _ = Real.exp (e - c / 2 * |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
          rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp e := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ c / 2 * |((x : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by positivity
          linarith
    · intro b _ hb; rw [if_neg, mul_zero]; intro h; apply hb
      have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      ext; simp only [hi0, Fin.val_mk]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · rw [abs_zero, zero_mul]; positivity
    · intro i _; rw [if_neg, mul_zero]; intro h; apply hj
      have := congrArg Fin.val h; simp only [Fin.val_mk] at this
      have := i.isLt; omega

lemma hB_of {N : ℕ} (u : Fin N → ℝ) (c y B : ℝ) (hB0 : 0 ≤ B)
    (h : ∀ z : Fin N, |u z| * Real.exp (c / 2 * |((z : ℕ) : ℝ) - y|) ≤ B) :
    ∀ z : ℤ, |ext u z| * Real.exp (c / 2 * |(z : ℝ) - y|) ≤ B := by
  intro z
  by_cases h0 : ext u z = 0
  · rw [h0, abs_zero, zero_mul]; exact hB0
  · obtain ⟨zf, hzf, he⟩ := ext_ne u z h0
    have hzr : ((zf : ℕ) : ℝ) = (z : ℝ) := by rw [← hzf]; norm_cast
    rw [he, ← hzr]; exact h zf

end OMA.P_mo_299162

open OMA.P_mo_299162

theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  intro c hc η hη
  have hev : ∀ᶠ n : ℕ in Filter.atTop, η n / (n : ℝ) < c / 40 :=
    hη.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨fun n => η n + 1, max (max n1 1) ⌈40 + 120 / c⌉₊, ?_, ?_⟩
  · have := hη.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr (fun n => ?_)
    rw [add_div]
  intro n N hn hnN a v θ ω E hcov
  have hn1' : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnpos : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnc : ⌈40 + 120 / c⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (40 + 120 / c : ℝ) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hnc)
  have hnr1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hη1 : η n < c / 40 * n := by
    have := hn1 n hn1'; rwa [div_lt_iff₀ (by positivity)] at this
  have hkey : η n + c - c * n / 20 ≤ -3 := by
    have h := mul_le_mul_of_nonneg_left hnr hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h
    nlinarith
  choose s hs G' hG1 hG2 hcv hbd using hcov
  have hmem : ∀ x : Fin N, s x ≤ (x : ℕ) ∧ (x : ℕ) < s x + n := fun x =>
    hcv x x (by rw [sub_self, abs_zero]; linarith)
  have hmx : ∀ x : Fin N, ∃ m : Fin n, s x + (m : ℕ) = x := fun x =>
    ⟨⟨x - s x, by have := hmem x; omega⟩, by simp only [Fin.val_mk]; have := hmem x; omega⟩
  choose mm hmm using hmx
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h3 := exp_neg3
  have hinj : ∀ u : Fin N → ℝ, schrodingerMat v θ ω E a N *ᵥ u = 0 → u = 0 := by
    intro u hu
    obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image Finset.univ
      (fun z : Fin N => |u z| * Real.exp (c / 2 * |((z : ℕ) : ℝ) - 0|)) hne
    have hB0 : 0 ≤ |u xm| * Real.exp (c / 2 * |((xm : ℕ) : ℝ) - 0|) := by positivity
    have hB := hB_of u c 0 _ hB0 (fun z => hxm z (Finset.mem_univ _))
    have hme := ME c (η n) hc n N (s xm) hkey (hs xm) v θ ω E a (G' xm) (hG2 xm) xm (mm xm)
      (hmm xm) (hcv xm) (hbd xm) u 0 _ hB
    rw [hu] at hme
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero, zero_mul, zero_add] at hme
    have hBle : |u xm| * Real.exp (c / 2 * |((xm : ℕ) : ℝ) - 0|) ≤ 0 := by nlinarith
    funext z
    have hz := hxm z (Finset.mem_univ _)
    have hpos := Real.exp_pos (c / 2 * |((z : ℕ) : ℝ) - 0|)
    have : |u z| * Real.exp (c / 2 * |((z : ℕ) : ℝ) - 0|) ≤ 0 := le_trans hz hBle
    have : |u z| ≤ 0 := by nlinarith [abs_nonneg (u z)]
    simpa using abs_nonpos_iff.mp this
  have hdet : IsUnit (schrodingerMat v θ ω E a N).det := by
    rw [isUnit_iff_ne_zero]; intro hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hu0 (hinj u hu)
  refine ⟨(schrodingerMat v θ ω E a N)⁻¹, Matrix.mul_nonsing_inv _ hdet,
    Matrix.nonsing_inv_mul _ hdet, ?_⟩
  intro i j
  set G := (schrodingerMat v θ ω E a N)⁻¹ with hGdef
  have hcol : schrodingerMat v θ ω E a N *ᵥ (fun z => G z j) =
      fun z => if z = j then (1 : ℝ) else 0 := by
    funext z
    rw [show (schrodingerMat v θ ω E a N *ᵥ fun z => G z j) z =
      (schrodingerMat v θ ω E a N * G) z j from rfl, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_apply]
  obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin N => |G z j| * Real.exp (c / 2 * |((z : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) hne
  set B := |G xm j| * Real.exp (c / 2 * |((xm : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB := hB_of (fun z => G z j) c ((j : ℕ) : ℝ) B hB0 (fun z => hxm z (Finset.mem_univ _))
  have hme := ME c (η n) hc n N (s xm) hkey (hs xm) v θ ω E a (G' xm) (hG2 xm) xm (mm xm)
    (hmm xm) (hcv xm) (hbd xm) (fun z => G z j) ((j : ℕ) : ℝ) B hB
  rw [hcol] at hme
  have hS := Sbound c (η n) hc n N (s xm) (hs xm) (G' xm) (hbd xm) xm (mm xm) (hmm xm) j
  have hBle : B ≤ 2 * Real.exp (η n) := by
    have : B ≤ Real.exp (η n) + 2 * Real.exp (-3) * B := le_trans hme (by gcongr)
    nlinarith
  have hi := hxm i (Finset.mem_univ _)
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero); linarith
  have hE := Real.exp_pos (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)
  have hEe := Real.exp_pos (η n)
  have hsplit : |G i j| = |G i j| * Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) *
      Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
  show |G i j| < Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + (η n + 1))
  rw [hsplit, Real.exp_add, Real.exp_add]
  calc |G i j| * Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) *
        Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)
      ≤ (2 * Real.exp (η n)) * Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
        have hi' : |G i j| * Real.exp (c / 2 * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) ≤ B := hi
        exact mul_le_mul_of_nonneg_right (le_trans hi' hBle) hE.le
    _ < Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) * (Real.exp (η n) * Real.exp 1) := by
        nlinarith [mul_pos hE hEe]
