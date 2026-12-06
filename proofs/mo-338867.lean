import OMAStatements.S_mo_338867

open OMA.S_mo_338867

namespace OMA.P_mo_338867

lemma rep_valid : ∀ g : Form, representative g → valid g := by
  intro g hg
  rcases hg with rfl | rfl | rfl <;>
    simp [valid, P, Q, Qrev]

lemma properEq_refl (f : Form) : properEq f f := by
  refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
  intro x y
  simp [Form.eval]

lemma properEq_symm {f g : Form} (h : properEq f g) : properEq g f := by
  rcases h with ⟨p, q, r, s, hdet, heval⟩
  refine ⟨s, -q, -r, p, by linarith, ?_⟩
  intro x y
  have hx : p * (s * x + -q * y) + q * (-r * x + p * y) = x := by
    linear_combination x * hdet
  have hy : r * (s * x + -q * y) + s * (-r * x + p * y) = y := by
    linear_combination y * hdet
  have h1 := heval (s * x + -q * y) (-r * x + p * y)
  rw [hx, hy] at h1
  exact h1.symm

lemma properEq_trans {f g h : Form} (h1 : properEq f g) (h2 : properEq g h) : properEq f h := by
  rcases h1 with ⟨p1, q1, r1, s1, hdet1, he1⟩
  rcases h2 with ⟨p2, q2, r2, s2, hdet2, he2⟩
  refine ⟨p1 * p2 + q1 * r2, p1 * q2 + q1 * s2, r1 * p2 + s1 * r2, r1 * q2 + s1 * s2, ?_, ?_⟩
  · linear_combination (p2 * s2 - q2 * r2) * hdet1 + hdet2
  · intro x y
    have hx : (p1 * p2 + q1 * r2) * x + (p1 * q2 + q1 * s2) * y =
        p1 * (p2 * x + q2 * y) + q1 * (r2 * x + s2 * y) := by ring
    have hy : (r1 * p2 + s1 * r2) * x + (r1 * q2 + s1 * s2) * y =
        r1 * (p2 * x + q2 * y) + s1 * (r2 * x + s2 * y) := by ring
    rw [hx, hy, he1, he2]

lemma properEq_represents {f g : Form} (h : properEq f g) {n : ℕ} :
    represents f n ↔ represents g n := by
  constructor
  · intro ⟨x, y, hxy⟩
    rcases properEq_symm h with ⟨p, q, r, s, _, heval⟩
    exact ⟨p * x + q * y, r * x + s * y, by rw [heval, hxy]⟩
  · intro ⟨x, y, hxy⟩
    rcases h with ⟨p, q, r, s, _, heval⟩
    exact ⟨p * x + q * y, r * x + s * y, by rw [heval, hxy]⟩

lemma valid_c_pos {f : Form} (hf : valid f) : 0 < f.c := by
  rcases hf with ⟨ha, hdisc⟩
  nlinarith

lemma shift_properEq (f : Form) (k : ℤ) :
    properEq f ⟨f.a, f.b + 2 * f.a * k, f.a * k ^ 2 + f.b * k + f.c⟩ := by
  refine ⟨1, k, 0, 1, by norm_num, ?_⟩
  intro x y
  simp only [Form.eval]
  ring

lemma shift_valid {f : Form} (hf : valid f) (k : ℤ) :
    valid ⟨f.a, f.b + 2 * f.a * k, f.a * k ^ 2 + f.b * k + f.c⟩ := by
  rcases hf with ⟨ha, hdisc⟩
  refine ⟨ha, ?_⟩
  linear_combination hdisc

lemma swap_properEq (f : Form) : properEq f ⟨f.c, -f.b, f.a⟩ := by
  refine ⟨0, -1, 1, 0, by norm_num, ?_⟩
  intro x y
  simp only [Form.eval]
  ring

lemma swap_valid {f : Form} (hf : valid f) : valid ⟨f.c, -f.b, f.a⟩ := by
  have hc := valid_c_pos hf
  rcases hf with ⟨_, hdisc⟩
  refine ⟨hc, ?_⟩
  linear_combination hdisc

lemma exists_shift_reduced {a b : ℤ} (ha : 0 < a) :
    ∃ k : ℤ, -a < b + 2 * a * k ∧ b + 2 * a * k ≤ a := by
  have h2a : 0 < 2 * a := by omega
  let r := (b + a - 1) % (2 * a)
  let q := (b + a - 1) / (2 * a)
  refine ⟨-q, ?_, ?_⟩
  · have hmod : 0 ≤ r := Int.emod_nonneg (b + a - 1) (by omega)
    have hdiv : 2 * a * q + r = b + a - 1 := Int.mul_ediv_add_emod (b + a - 1) (2 * a)
    linarith
  · have hmod : r < 2 * a := Int.emod_lt_of_pos (b + a - 1) h2a
    have hdiv : 2 * a * q + r = b + a - 1 := Int.mul_ediv_add_emod (b + a - 1) (2 * a)
    linarith

lemma reduced_is_rep {f : Form} (hf : valid f)
    (hb1 : -f.a < f.b) (hb2 : f.b ≤ f.a) (hac : f.a ≤ f.c) :
    representative f := by
  rcases hf with ⟨ha, hdisc⟩
  have h3a2 : 3 * f.a ^ 2 ≤ 23 := by nlinarith
  have ha_le : f.a ≤ 2 := by nlinarith
  have ha_cases : f.a = 1 ∨ f.a = 2 := by omega
  rcases f with ⟨a, b, c⟩
  simp only at ha hdisc hb1 hb2 hac ha_cases
  rcases ha_cases with rfl | rfl
  · have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl
    · omega
    · have hc : c = 6 := by omega
      subst hc
      left; rfl
  · have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl
    · have hc : c = 3 := by omega
      subst hc
      right; right; rfl
    · omega
    · have hc : c = 3 := by omega
      subst hc
      right; left; rfl
    · omega

lemma exists_rep_aux : ∀ (m : ℕ) (f : Form), valid f → f.a.toNat ≤ m →
    ∃ g : Form, representative g ∧ properEq f g := by
  intro m
  induction m with
  | zero =>
    intro f hf hle
    have ha : 0 < f.a := hf.1
    omega
  | succ m ih =>
    intro f hf hle
    rcases exists_shift_reduced (b := f.b) hf.1 with ⟨k, hb1, hb2⟩
    let f1 : Form := ⟨f.a, f.b + 2 * f.a * k, f.a * k ^ 2 + f.b * k + f.c⟩
    have hf1_val : valid f1 := shift_valid hf k
    have hf1_eq : properEq f f1 := shift_properEq f k
    by_cases hca : f1.c < f1.a
    · let f2 : Form := ⟨f1.c, -f1.b, f1.a⟩
      have hf2_val : valid f2 := swap_valid hf1_val
      have hf2_eq : properEq f1 f2 := swap_properEq f1
      have hf2_le : f2.a.toNat ≤ m := by
        have h1 : f2.a = f1.c := rfl
        have h2 : f1.a = f.a := rfl
        have h3 : 0 < f1.c := valid_c_pos hf1_val
        omega
      rcases ih f2 hf2_val hf2_le with ⟨g, hgrep, hgeq⟩
      exact ⟨g, hgrep, properEq_trans (properEq_trans hf1_eq hf2_eq) hgeq⟩
    · have hac : f1.a ≤ f1.c := le_of_not_gt hca
      exact ⟨f1, reduced_is_rep hf1_val hb1 hb2 hac, hf1_eq⟩

lemma not_represents_Q_one : ¬ represents Q 1 := by
  rintro ⟨x, y, hxy⟩
  simp only [Form.eval, Q, Nat.cast_one] at hxy
  have h8 : (4 * x + y) ^ 2 + 23 * y ^ 2 = 8 := by linarith
  have hy0 : y = 0 := by nlinarith
  subst hy0
  have hx : x = 0 ∨ 1 ≤ x ∨ x ≤ -1 := by omega
  rcases hx with rfl | hx | hx <;> nlinarith

lemma not_represents_Qrev_one : ¬ represents Qrev 1 := by
  rintro ⟨x, y, hxy⟩
  simp only [Form.eval, Qrev, Nat.cast_one] at hxy
  have h8 : (4 * x - y) ^ 2 + 23 * y ^ 2 = 8 := by linarith
  have hy0 : y = 0 := by nlinarith
  subst hy0
  have hx : x = 0 ∨ 1 ≤ x ∨ x ≤ -1 := by omega
  rcases hx with rfl | hx | hx <;> nlinarith

lemma represents_P_one : represents P 1 := by
  refine ⟨1, 0, ?_⟩
  simp [Form.eval, P]

lemma not_properEq_P_Q : ¬ properEq P Q := by
  intro h
  exact not_represents_Q_one ((properEq_represents h).mp represents_P_one)

lemma not_properEq_P_Qrev : ¬ properEq P Qrev := by
  intro h
  exact not_represents_Qrev_one ((properEq_represents h).mp represents_P_one)

lemma not_properEq_Q_Qrev : ¬ properEq Q Qrev := by
  rintro ⟨p, q, r, s, hdet, heval⟩
  have h10 := heval 1 0
  simp only [Form.eval, Q, Qrev, mul_one, mul_zero, add_zero] at h10
  have h8 : (4 * p + r) ^ 2 + 23 * r ^ 2 = 16 := by linarith
  have hr0 : r = 0 := by nlinarith
  subst hr0
  have hp2 : p ^ 2 = 1 := by nlinarith
  have hp_cases : p = 1 ∨ p = -1 := sq_eq_one_iff.mp hp2
  have hps : p * s = 1 := by linarith
  have h01 := heval 0 1
  have h11 := heval 1 1
  simp only [Form.eval, Q, Qrev, mul_zero, zero_add, mul_one, add_zero] at h01 h11
  rcases hp_cases with rfl | rfl
  · have hs : s = 1 := by linarith
    subst hs
    have hqp : q * (2 * q + 1) = 0 := by linarith
    have hq0 : q = 0 := by
      rcases mul_eq_zero.mp hqp with hq | h2qp
      · exact hq
      · omega
    subst hq0
    linarith
  · have hs : s = -1 := by linarith
    subst hs
    have hqp : q * (2 * q - 1) = 0 := by linarith
    have hq0 : q = 0 := by
      rcases mul_eq_zero.mp hqp with hq | h2qp
      · exact hq
      · omega
    subst hq0
    linarith

lemma rep_unique {f g1 g2 : Form} (hg1 : representative g1) (hg2 : representative g2)
    (heq1 : properEq f g1) (heq2 : properEq f g2) : g1 = g2 := by
  have h12 : properEq g1 g2 := properEq_trans (properEq_symm heq1) heq2
  rcases hg1 with rfl | rfl | rfl <;> rcases hg2 with rfl | rfl | rfl
  · rfl
  · exact absurd h12 not_properEq_P_Q
  · exact absurd h12 not_properEq_P_Qrev
  · exact absurd (properEq_symm h12) not_properEq_P_Q
  · rfl
  · exact absurd h12 not_properEq_Q_Qrev
  · exact absurd (properEq_symm h12) not_properEq_P_Qrev
  · exact absurd (properEq_symm h12) not_properEq_Q_Qrev
  · rfl

lemma existsUnique_rep (f : Form) (hf : valid f) :
    ∃! g : Form, representative g ∧ properEq f g := by
  rcases exists_rep_aux f.a.toNat f hf le_rfl with ⟨g, hgrep, hgeq⟩
  exact ⟨g, ⟨hgrep, hgeq⟩, fun g' ⟨hg'rep, hg'eq⟩ => rep_unique hg'rep hgrep hg'eq hgeq⟩

lemma represents_Qrev_iff_Q (n : ℕ) : represents Qrev n ↔ represents Q n := by
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, -y, ?_⟩
    simp only [Form.eval, Q, Qrev] at hxy ⊢
    linarith
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, -y, ?_⟩
    simp only [Form.eval, Q, Qrev] at hxy ⊢
    linarith

lemma represented_iff (n : ℕ) : represented n ↔ represents P n ∨ represents Q n := by
  constructor
  · rintro ⟨f, hf, hfn⟩
    rcases (existsUnique_rep f hf).exists with ⟨g, hgrep, hgeq⟩
    have hgn : represents g n := (properEq_represents hgeq).mp hfn
    rcases hgrep with rfl | rfl | rfl
    · exact Or.inl hgn
    · exact Or.inr hgn
    · exact Or.inr ((represents_Qrev_iff_Q n).mp hgn)
  · rintro (hP | hQ)
    · exact ⟨P, rep_valid P (Or.inl rfl), hP⟩
    · exact ⟨Q, rep_valid Q (Or.inr (Or.inl rfl)), hQ⟩

lemma mul_two_Q_to_P {m : ℕ} (h : represents Q m) : represents P (2 * m) := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨2 * x, y, ?_⟩
  simp only [Form.eval, P, Q] at hxy ⊢
  push_cast
  linarith

lemma mul_four_Q_to_P {m : ℕ} (h : represents Q m) : represents P (4 * m) := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨-2 * x + 2 * y, x + y, ?_⟩
  simp only [Form.eval, P, Q] at hxy ⊢
  push_cast
  linarith

lemma mul_four_P_to_P {m : ℕ} (h : represents P m) : represents P (4 * m) := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨2 * x, 2 * y, ?_⟩
  simp only [Form.eval, P] at hxy ⊢
  push_cast
  linarith

lemma mul_pow_two_Q_to_P : ∀ (d : ℕ), 1 ≤ d → ∀ {m : ℕ}, represents Q m →
    represents P (2 ^ d * m) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd m hm
    rcases d with _ | _ | d'
    · omega
    · simpa using mul_two_Q_to_P hm
    · rcases d' with _ | d''
      · simpa using mul_four_Q_to_P hm
      · have hprev : represents P (2 ^ (d'' + 1) * m) :=
          ih (d'' + 1) (by omega) (by omega) hm
        have h4 := mul_four_P_to_P hprev
        have heq : 4 * (2 ^ (d'' + 1) * m) = 2 ^ (d'' + 3) * m := by ring
        rw [heq] at h4
        exact h4

lemma even_Q_not_P_half_P {t : ℕ} (hQ : represents Q (2 * t)) (hnotP : ¬ represents P (2 * t)) :
    represents P t := by
  rcases hQ with ⟨x, y, hxy⟩
  simp only [Form.eval, Q] at hxy
  push_cast at hxy
  rcases Int.even_or_odd y with ⟨y', hy⟩ | ⟨y', hy⟩
  · subst hy
    refine ⟨x, y', ?_⟩
    simp only [Form.eval, P]
    linarith
  · exfalso
    have hxy_even : Even (x + y) := by
      have h2 : (2 : ℤ) ∣ x * y + 3 * y ^ 2 := by
        refine ⟨(t : ℤ) - x ^ 2, ?_⟩
        linarith
      rcases h2 with ⟨w, hw⟩
      subst hy
      refine ⟨w - x * y' - 6 * y' ^ 2 - 5 * y' - 1, ?_⟩
      linarith
    rcases hxy_even with ⟨u, hu⟩
    apply hnotP
    refine ⟨2 * y - 2 * u, u, ?_⟩
    simp only [Form.eval, P]
    push_cast
    have h1 : 1 * (2 * y - 2 * u) ^ 2 + 1 * (2 * y - 2 * u) * u + 6 * u ^ 2 =
        2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 := by
      rw [show x = 2 * u - y by linarith]
      ring
    linarith

lemma even_P_half_Q {s : ℕ} (hP : represents P (2 * s)) : represents Q s := by
  rcases hP with ⟨x, y, hxy⟩
  simp only [Form.eval, P] at hxy
  push_cast at hxy
  rcases Int.even_or_odd x with ⟨x', hx⟩ | ⟨x', hx⟩
  · subst hx
    refine ⟨x', y, ?_⟩
    simp only [Form.eval, Q]
    linarith
  · have hxy_even : Even (x + y) := by
      have h2 : (2 : ℤ) ∣ x ^ 2 + x * y := by
        refine ⟨(s : ℤ) - 3 * y ^ 2, ?_⟩
        linarith
      rcases h2 with ⟨w, hw⟩
      subst hx
      refine ⟨w - 2 * x' ^ 2 - x' - x' * y, ?_⟩
      linarith
    rcases hxy_even with ⟨u, hu⟩
    refine ⟨u, -y, ?_⟩
    simp only [Form.eval, Q]
    have h2 : 2 * (2 * u ^ 2 + 1 * u * -y + 3 * (-y) ^ 2) = 1 * x ^ 2 + 1 * x * y + 6 * y ^ 2 := by
      rw [show x = 2 * u - y by linarith]
      ring
    linarith

lemma even_Q_not_P_half_odd {t : ℕ} (hQ : represents Q (2 * t)) (hnotP : ¬ represents P (2 * t)) :
    ¬ 2 ∣ t := by
  rintro ⟨s, rfl⟩
  have hPt : represents P (2 * s) := even_Q_not_P_half_P hQ hnotP
  have hQs : represents Q s := even_P_half_Q hPt
  have hP4s : represents P (4 * s) := mul_four_Q_to_P hQs
  have heq : 2 * (2 * s) = 4 * s := by ring
  rw [heq] at hnotP
  exact hnotP hP4s

noncomputable def PevenSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun m => represents P m ∧ 2 ∣ m)

noncomputable def PoddSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun m => represents P m ∧ ¬ 2 ∣ m)

noncomputable def AoddSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun m => represents Q m ∧ ¬ represents P m ∧ ¬ 2 ∣ m)

noncomputable def AevenSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun m => represents Q m ∧ ¬ represents P m ∧ 2 ∣ m)

lemma count_P_split (n : ℕ) :
    count (represents P) n = (PevenSet n).card + (PoddSet n).card := by
  classical
  unfold count windowCount PevenSet PoddSet
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter] at hm1 hm2
    exact hm2.2.2 hm1.2.2

lemma count_rep_split (n : ℕ) :
    count represented n =
      count (represents P) n + (AoddSet n).card + (AevenSet n).card := by
  classical
  unfold count windowCount AoddSet AevenSet
  have hdisj1 : Disjoint ((Finset.Icc 1 n).filter (represents P))
      ((Finset.Icc 1 n).filter (fun m => represents Q m ∧ ¬ represents P m ∧ ¬ 2 ∣ m)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter] at hm1 hm2
    exact hm2.2.2.1 hm1.2
  have hdisj2 : Disjoint (((Finset.Icc 1 n).filter (represents P)) ∪
      ((Finset.Icc 1 n).filter (fun m => represents Q m ∧ ¬ represents P m ∧ ¬ 2 ∣ m)))
      ((Finset.Icc 1 n).filter (fun m => represents Q m ∧ ¬ represents P m ∧ 2 ∣ m)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_union, Finset.mem_filter] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact hm2.2.2.1 h1.2
    · exact h1.2.2.2 hm2.2.2.2
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_union, represented_iff]
  tauto

lemma Aeven_le_Podd_half (k : ℕ) (hk : 1 ≤ k) :
    (AevenSet (2 ^ k)).card ≤ (PoddSet (2 ^ (k - 1))).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun m => m / 2) ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, AevenSet, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmk⟩, hQ, hnotP, ⟨t, rfl⟩⟩
    simp only [Finset.mem_coe, PoddSet, Finset.mem_filter, Finset.mem_Icc]
    have hdiv : 2 * t / 2 = t := Nat.mul_div_cancel_left t (by omega)
    rw [hdiv]
    refine ⟨⟨by omega, ?_⟩, even_Q_not_P_half_P hQ hnotP, even_Q_not_P_half_odd hQ hnotP⟩
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ, mul_comm]
    omega
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_coe, AevenSet, Finset.mem_filter] at hm1 hm2
    rcases hm1.2.2.2 with ⟨t1, rfl⟩
    rcases hm2.2.2.2 with ⟨t2, rfl⟩
    have h1 : 2 * t1 / 2 = t1 := Nat.mul_div_cancel_left t1 (by omega)
    have h2 : 2 * t2 / 2 = t2 := Nat.mul_div_cancel_left t2 (by omega)
    dsimp only at heq
    rw [h1, h2] at heq
    rw [heq]

lemma sum_Aodd_le_Peven (K0 M : ℕ) :
    ∑ k ∈ Finset.Ico K0 M, (AoddSet (2 ^ k)).card ≤ (PevenSet (2 ^ M)).card := by
  classical
  let B : ℕ → Finset ℕ := fun k => (AoddSet (2 ^ k)).image (fun m => 2 ^ (M - k) * m)
  have hcard : ∀ k ∈ Finset.Ico K0 M, (B k).card = (AoddSet (2 ^ k)).card := by
    intro k _
    apply Finset.card_image_of_injective
    intro x y hxy
    exact mul_left_cancel₀ (by positivity) hxy
  have hdisj : Set.PairwiseDisjoint (Finset.Ico K0 M : Set ℕ) B := by
    intro k1 hk1 k2 hk2 hne
    change Disjoint (B k1) (B k2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B, Finset.mem_image, AoddSet, Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨m1, ⟨_, _, _, hodd1⟩, rfl⟩
    rcases hx2 with ⟨m2, ⟨_, _, _, hodd2⟩, heq⟩
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk1 hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : 2 ^ (M - k1) = 2 ^ (M - k2) * 2 ^ (k2 - k1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp, mul_assoc] at heq
      have hcancel := mul_left_cancel₀ (a := 2 ^ (M - k2)) (by positivity) heq
      have h2div : 2 ∣ 2 ^ (k2 - k1) := dvd_pow_self 2 (by omega)
      exact hodd2 (hcancel ▸ dvd_mul_of_dvd_left h2div m1)
    · have hexp : 2 ^ (M - k2) = 2 ^ (M - k1) * 2 ^ (k1 - k2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp, mul_assoc] at heq
      have hcancel := mul_left_cancel₀ (a := 2 ^ (M - k1)) (by positivity) heq
      have h2div : 2 ∣ 2 ^ (k1 - k2) := dvd_pow_self 2 (by omega)
      exact hodd1 (hcancel.symm ▸ dvd_mul_of_dvd_left h2div m2)
  have hsub : (Finset.Ico K0 M).biUnion B ⊆ PevenSet (2 ^ M) := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_Ico, B, Finset.mem_image, AoddSet,
      Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨k, ⟨_, hkM⟩, m, ⟨⟨hm1, hmk⟩, hQ, _, _⟩, rfl⟩
    simp only [PevenSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, mul_pow_two_Q_to_P (M - k) (by omega) hQ, ?_⟩
    · have hp : 1 ≤ 2 ^ (M - k) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · calc 2 ^ (M - k) * m ≤ 2 ^ (M - k) * 2 ^ k := Nat.mul_le_mul_left _ hmk
        _ = 2 ^ M := by rw [← pow_add]; congr 1; omega
    · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
  calc ∑ k ∈ Finset.Ico K0 M, (AoddSet (2 ^ k)).card
      = ∑ k ∈ Finset.Ico K0 M, (B k).card := (Finset.sum_congr rfl (fun k hk => (hcard k hk).symm))
    _ = ((Finset.Ico K0 M).biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (PevenSet (2 ^ M)).card := Finset.card_le_card hsub

lemma Peven_pos_of_ge_two {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (PevenSet (2 ^ k)).card := by
  classical
  have h4mem : 4 ∈ PevenSet (2 ^ k) := by
    simp only [PevenSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ⟨2, 0, by simp [Form.eval, P]⟩, ⟨2, by ring⟩⟩
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  exact Finset.card_pos.mpr ⟨4, h4mem⟩

lemma Peven_le_pow (k : ℕ) : (PevenSet (2 ^ k)).card ≤ 2 ^ k := by
  classical
  calc (PevenSet (2 ^ k)).card
      ≤ (Finset.Icc 1 (2 ^ k)).card := Finset.card_filter_le _ _
    _ = 2 ^ k := by simp

lemma clause4 :
    ∀ cutoff : ℕ, ∃ n ≥ cutoff, 2 * count represented n < 5 * count (represents P) n := by
  intro cutoff
  by_contra h
  push_neg at h
  let K0 : ℕ := max 2 cutoff
  have hK0_ge2 : 2 ≤ K0 := le_max_left 2 cutoff
  have hK0_pow : cutoff ≤ 2 ^ K0 := by
    calc cutoff ≤ K0 := le_max_right 2 cutoff
      _ ≤ 2 ^ K0 := le_of_lt (Nat.lt_two_pow_self)
  let E : ℕ → ℕ := fun k => (PevenSet (2 ^ k)).card
  let O : ℕ → ℕ := fun k => (PoddSet (2 ^ k)).card
  let S : ℕ → ℕ := fun M => ∑ k ∈ Finset.Ico K0 M, E k
  let C : ℕ := O (K0 - 1)
  have hstep_k : ∀ k, K0 ≤ k → 3 * E k + 3 * O k ≤ 2 * (AoddSet (2 ^ k)).card + 2 * O (k - 1) := by
    intro k hk
    have hk_pow : cutoff ≤ 2 ^ k :=
      le_trans hK0_pow (Nat.pow_le_pow_right (by omega) hk)
    have hmain := h (2 ^ k) hk_pow
    rw [count_rep_split, count_P_split] at hmain
    have hAeven : (AevenSet (2 ^ k)).card ≤ O (k - 1) := Aeven_le_Podd_half k (by omega)
    dsimp only [E, O] at hAeven ⊢
    omega
  have hS_rec : ∀ M, K0 ≤ M → 5 * S M ≤ 2 * S (M + 1) + 2 * C := by
    intro M hM
    have hsum_le :
        ∑ k ∈ Finset.Ico K0 M, (3 * E k + 3 * O k) ≤
          ∑ k ∈ Finset.Ico K0 M, (2 * (AoddSet (2 ^ k)).card + 2 * O (k - 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hstep_k k (Finset.mem_Ico.mp hk).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hA_le : ∑ k ∈ Finset.Ico K0 M, (AoddSet (2 ^ k)).card ≤ E M :=
      sum_Aodd_le_Peven K0 M
    have hO_shift : ∑ k ∈ Finset.Ico K0 M, O (k - 1) ≤ C + ∑ k ∈ Finset.Ico K0 M, O k := by
      rcases eq_or_lt_of_le hM with rfl | hlt
      · simp
      · have hIco : ∑ k ∈ Finset.Ico K0 M, O (k - 1) = ∑ k ∈ Finset.Ico (K0 - 1) (M - 1), O k := by
          apply Finset.sum_bij (fun k _ => k - 1)
          · intro k hk
            simp only [Finset.mem_Ico] at hk ⊢
            omega
          · intro k1 hk1 k2 hk2 heq
            simp only [Finset.mem_Ico] at hk1 hk2
            omega
          · intro b hb
            simp only [Finset.mem_Ico] at hb
            exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k _; rfl
        rw [hIco]
        have hsplit : Finset.Ico (K0 - 1) (M - 1) =
            insert (K0 - 1) (Finset.Ico K0 (M - 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp; omega)]
        have hsub : Finset.Ico K0 (M - 1) ⊆ Finset.Ico K0 M :=
          Finset.Ico_subset_Ico_right (by omega)
        have hle_sum : ∑ k ∈ Finset.Ico K0 (M - 1), O k ≤ ∑ k ∈ Finset.Ico K0 M, O k :=
          Finset.sum_le_sum_of_subset hsub
        dsimp only [C]
        omega
    have hS_succ : S (M + 1) = S M + E M := by
      dsimp only [S]
      rw [Finset.sum_Ico_succ_top hM]
    dsimp only [S] at hS_succ ⊢
    omega
  let M0 : ℕ := K0 + 4 * C + 1
  have hM0_ge : K0 ≤ M0 := by omega
  have hS_M0 : 4 * C + 1 ≤ S M0 := by
    have h1 : ∑ _k ∈ Finset.Ico K0 M0, 1 ≤ S M0 := by
      apply Finset.sum_le_sum
      intro k hk
      exact Peven_pos_of_ge_two (le_trans hK0_ge2 (Finset.mem_Ico.mp hk).1)
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h1
    omega
  have hS_mono : ∀ j, 4 * C + 1 ≤ S (M0 + j) := by
    intro j
    induction j with
    | zero => simpa using hS_M0
    | succ j ih =>
      have hsucc : S (M0 + (j + 1)) = S (M0 + j) + E (M0 + j) := by
        dsimp only [S]
        rw [show M0 + (j + 1) = (M0 + j) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      omega
  have hgrowth : ∀ j, 9 ^ j * S M0 ≤ 4 ^ j * S (M0 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hrec := hS_rec (M0 + j) (by omega)
      have hge := hS_mono j
      have h94 : 9 * S (M0 + j) ≤ 4 * S (M0 + j + 1) := by omega
      calc 9 ^ (j + 1) * S M0
          = 9 * (9 ^ j * S M0) := by ring
        _ ≤ 9 * (4 ^ j * S (M0 + j)) := Nat.mul_le_mul_left 9 ih
        _ = 4 ^ j * (9 * S (M0 + j)) := by ring
        _ ≤ 4 ^ j * (4 * S (M0 + j + 1)) := Nat.mul_le_mul_left (4 ^ j) h94
        _ = 4 ^ (j + 1) * S (M0 + (j + 1)) := by ring
  have hupper : ∀ M, S M ≤ 2 ^ M := by
    intro M
    calc S M ≤ ∑ k ∈ Finset.range M, E k :=
          Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      _ ≤ ∑ k ∈ Finset.range M, 2 ^ k := Finset.sum_le_sum (fun k _ => Peven_le_pow k)
      _ ≤ 2 ^ M := by
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
  let j : ℕ := 6 * (M0 + 1)
  have hlow : 9 ^ j ≤ 4 ^ j * 2 ^ (M0 + j) := by
    calc 9 ^ j ≤ 9 ^ j * S M0 := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 4 ^ j * S (M0 + j) := hgrowth j
      _ ≤ 4 ^ j * 2 ^ (M0 + j) := Nat.mul_le_mul_left _ (hupper (M0 + j))
  have hrhs : 4 ^ j * 2 ^ (M0 + j) = 8 ^ j * 2 ^ M0 := by
    rw [pow_add]
    calc 4 ^ j * (2 ^ M0 * 2 ^ j) = (4 ^ j * 2 ^ j) * 2 ^ M0 := by ring
      _ = (4 * 2) ^ j * 2 ^ M0 := by rw [mul_pow]
      _ = 8 ^ j * 2 ^ M0 := by norm_num
  rw [hrhs] at hlow
  have h96 : 2 * 8 ^ 6 < 9 ^ 6 := by norm_num
  have hpow : (2 * 8 ^ 6) ^ (M0 + 1) < (9 ^ 6) ^ (M0 + 1) :=
    Nat.pow_lt_pow_left h96 (by omega)
  have hlhs_eq : (9 ^ 6) ^ (M0 + 1) = 9 ^ j := by
    rw [← pow_mul]
  have hrhs_eq : (2 * 8 ^ 6) ^ (M0 + 1) = 2 ^ (M0 + 1) * 8 ^ j := by
    rw [mul_pow, ← pow_mul]
  rw [hlhs_eq, hrhs_eq] at hpow
  have h2pow : 8 ^ j * 2 ^ M0 ≤ 2 ^ (M0 + 1) * 8 ^ j := by
    calc 8 ^ j * 2 ^ M0 ≤ 2 * (8 ^ j * 2 ^ M0) := by omega
      _ = 2 ^ (M0 + 1) * 8 ^ j := by rw [pow_succ]; ring
  omega

lemma clause5 : ¬ Filter.Tendsto proportion Filter.atTop (nhds (1 / 3 : ℝ)) := by
  intro htend
  rw [Metric.tendsto_atTop] at htend
  rcases htend (1 / 15 : ℝ) (by norm_num) with ⟨N, hN⟩
  rcases clause4 (max N 1) with ⟨n, hn, hineq⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hdist := hN n hnN
  rw [Real.dist_eq] at hdist
  have hrep_pos : 0 < count represented n := by
    classical
    unfold count windowCount
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, ?_⟩⟩
    exact (represented_iff 1).mpr (Or.inl represents_P_one)
  have hrep_real_pos : (0 : ℝ) < (count represented n : ℝ) := Nat.cast_pos.mpr hrep_pos
  have hineq_real : (2 : ℝ) * (count represented n : ℝ) < 5 * (count (represents P) n : ℝ) := by
    exact_mod_cast hineq
  have hprop_gt : (2 / 5 : ℝ) < proportion n := by
    unfold proportion
    rw [lt_div_iff₀ hrep_real_pos]
    linarith
  have habs := lt_of_lt_of_le (by linarith : (1 / 15 : ℝ) < proportion n - 1 / 3) (le_abs_self _)
  linarith

lemma clause6 :
    ∀ cutoff : ℕ, ∃ a ≥ cutoff, 0 < a ∧
      3 ≤ windowCount (represents P) a (a + 4) ∧
      windowCount (represents P) a (a + 4) ≤ windowCount represented a (a + 4) ∧
      3 * windowCount represented a (a + 4) ≤ 5 * windowCount (represents P) a (a + 4) := by
  intro cutoff
  let t : ℕ := cutoff + 1
  let a : ℕ := 23 * t ^ 2
  have ha_ge : cutoff ≤ a := by
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ t ^ 2 := by nlinarith
    dsimp only [a, t] at ht2 ⊢
    omega
  have ha_pos : 0 < a := by positivity
  have hP0 : represents P a := by
    refine ⟨(t : ℤ), -2 * (t : ℤ), ?_⟩
    simp only [Form.eval, P, a]
    push_cast
    ring
  have hP1 : represents P (a + 1) := by
    refine ⟨1 - (t : ℤ), 2 * (t : ℤ), ?_⟩
    simp only [Form.eval, P, a]
    push_cast
    ring
  have hP4 : represents P (a + 4) := by
    refine ⟨2 - (t : ℤ), 2 * (t : ℤ), ?_⟩
    simp only [Form.eval, P, a]
    push_cast
    ring
  have hge3 : 3 ≤ windowCount (represents P) a (a + 4) := by
    classical
    unfold windowCount
    have hsub : ({a, a + 1, a + 4} : Finset ℕ) ⊆ (Finset.Icc a (a + 4)).filter (represents P) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases hx with rfl | rfl | rfl
      · exact ⟨⟨le_rfl, by omega⟩, hP0⟩
      · exact ⟨⟨by omega, by omega⟩, hP1⟩
      · exact ⟨⟨by omega, le_rfl⟩, hP4⟩
    have hcard3 : ({a, a + 1, a + 4} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · simp
    calc 3 = ({a, a + 1, a + 4} : Finset ℕ).card := hcard3.symm
      _ ≤ ((Finset.Icc a (a + 4)).filter (represents P)).card := Finset.card_le_card hsub
  have hle_rep : windowCount (represents P) a (a + 4) ≤ windowCount represented a (a + 4) := by
    classical
    unfold windowCount
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (represented_iff x).mpr (Or.inl hx.2)⟩
  have hrep_le5 : windowCount represented a (a + 4) ≤ 5 := by
    classical
    unfold windowCount
    calc ((Finset.Icc a (a + 4)).filter represented).card
        ≤ (Finset.Icc a (a + 4)).card := Finset.card_filter_le _ _
      _ = 5 := by
        rw [Nat.card_Icc]
        omega
  exact ⟨a, ha_ge, ha_pos, hge3, hle_rep, by omega⟩

end OMA.P_mo_338867

theorem OMA.solution : type_of% @OMA.S_mo_338867.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_338867.rep_valid
  · exact OMA.P_mo_338867.existsUnique_rep
  · exact OMA.P_mo_338867.clause4
  · exact OMA.P_mo_338867.clause5
  · exact OMA.P_mo_338867.clause6
