import OMAStatements.S_mo_417600
import Mathlib

open OMA.S_mo_417600

namespace OMA.P_mo_417600

noncomputable def dot (a b : Pose) : ℝ := a.u * b.u + a.v * b.v
noncomputable def turn (a b : Pose) : ℝ := -(a.u * b.v) + a.v * b.u

def rot (b : Pose) : Pose :=
  ⟨b.x, b.y, -b.v, b.u, by nlinarith [b.unit]⟩

lemma bar {t x : ℝ} (ht : 0 < t) (ht' : t < 1) (hx : |x| < 6) :
    pent t x 0 := by
  refine ⟨by linarith, Or.inl ?_⟩
  nlinarith [mul_pos ht (sub_pos.mpr hx), sq_pos_of_pos ht]

lemma stem {t y : ℝ} (ht : 0 < t) (ht' : t < 1) (hy : 0 ≤ y) (hy' : y < 6) :
    pent t 0 y := by
  refine ⟨by linarith, Or.inr ?_⟩
  simp only [abs_zero, mul_zero, zero_add]
  nlinarith [mul_pos ht (sub_pos.mpr (show y + t / 4 < 8 by linarith))]

lemma projections (a : Pose) {X Y : ℝ} (hx : |X - a.x| < 2) (hy : |Y - a.y| < 2) :
    |a.ax X Y| < 3 ∧ |a.tr X Y| < 3 := by
  have h : a.ax X Y ^ 2 + a.tr X Y ^ 2 = (X - a.x) ^ 2 + (Y - a.y) ^ 2 := by
    unfold Pose.ax Pose.tr
    linear_combination ((X - a.x) ^ 2 + (Y - a.y) ^ 2) * a.unit
  have hx2 : (X - a.x) ^ 2 < (2 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hx)
  have hy2 : (Y - a.y) ^ 2 < (2 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using hy)
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (a.tr X Y)]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (a.ax X Y)]) (by norm_num)⟩

lemma transform (a b : Pose) :
    -b.ax a.x a.y = dot a b * a.ax b.x b.y - turn a b * a.tr b.x b.y := by
  unfold dot turn Pose.ax Pose.tr
  linear_combination
    (-(b.u * (b.x - a.x) + b.v * (b.y - a.y))) * a.unit

lemma hit (a b : Pose) (hc : dot a b ≠ 0)
    (hp : |a.ax b.x b.y| < 6 * |dot a b|) (hr : |b.tr a.x a.y| < 6 * |dot a b|) :
    ∃ X Y, a.ax X Y = 0 ∧ |a.tr X Y| < 6 ∧
      b.tr X Y = 0 ∧ b.ax X Y = -a.ax b.x b.y / dot a b ∧ |b.ax X Y| < 6 := by
  let k := -a.ax b.x b.y / dot a b
  let X := b.x + k * b.u
  let Y := b.y + k * b.v
  have hk : k * dot a b = -a.ax b.x b.y := div_mul_cancel₀ _ hc
  have ha : a.ax X Y = 0 := by
    dsimp [X, Y]
    unfold Pose.ax dot at *
    linear_combination hk
  have hb : b.ax X Y = k := by
    unfold Pose.ax
    dsimp [X, Y]
    linear_combination k * b.unit
  have ht : b.tr X Y = 0 := by unfold Pose.tr; dsimp [X, Y]; ring
  have ht' : dot a b * a.tr X Y = -b.tr a.x a.y := by
    have h : turn a b * a.ax X Y + dot a b * a.tr X Y = b.tr X Y - b.tr a.x a.y := by
      unfold dot turn Pose.ax Pose.tr
      linear_combination
        (b.u * (Y - a.y) - b.v * (X - a.x)) * a.unit
    rw [ha, ht, mul_zero, zero_add, zero_sub] at h
    exact h
  have ha' : |a.tr X Y| < 6 := by
    have h := congrArg abs ht'
    rw [abs_mul, abs_neg] at h
    calc
      |a.tr X Y| = (|dot a b| * |a.tr X Y|) / |dot a b| := by
        rw [mul_comm, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hc)]
      _ < 6 := by rw [h]; exact (div_lt_iff₀ (abs_pos.mpr hc)).mpr hr
  have hb' : |k| < 6 := by
    dsimp [k]
    rw [abs_div, abs_neg]
    exact (div_lt_iff₀ (abs_pos.mpr hc)).mpr hp
  exact ⟨X, Y, ha, ha', ht, hb, hb ▸ hb'⟩

lemma close (a b : Pose) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : |b.x - a.x| < 2) (hy : |b.y - a.y| < 2) (hd : 0 ≤ dot a b) :
    ∃ X Y, covers (pent t) a X Y ∧ covers (pent t) b X Y := by
  have ⟨ap, ar⟩ := projections a hx hy
  have ⟨bp, br⟩ := projections b (abs_sub_comm b.x a.x ▸ hx) (abs_sub_comm b.y a.y ▸ hy)
  have coverBar (p : Pose) {X Y : ℝ} (h : p.ax X Y = 0) (h' : |p.tr X Y| < 6) :
      covers (pent t) p X Y := by
    unfold covers
    rw [h]
    exact bar ht ht' h'
  have bothBars (hq : turn a b ≠ 0) (ha : |a.ax b.x b.y| < 6 * |turn a b|)
      (hb : |b.ax a.x a.y| < 6 * |turn a b|) :
      ∃ X Y, covers (pent t) a X Y ∧ covers (pent t) b X Y := by
    have hc : dot a (rot b) = turn a b := by unfold dot turn rot; dsimp; ring
    have hr (X Y : ℝ) : (rot b).tr X Y = -b.ax X Y := by
      unfold Pose.tr Pose.ax rot; dsimp; ring
    have hs (X Y : ℝ) : (rot b).ax X Y = b.tr X Y := by
      unfold Pose.ax Pose.tr rot; dsimp; ring
    obtain ⟨X, Y, h1, h2, h3, _, h4⟩ := hit a (rot b) (hc ▸ hq)
      (by rw [hc]; exact ha) (by simpa [hc, hr] using hb)
    rw [hr, neg_eq_zero] at h3
    rw [hs] at h4
    exact ⟨X, Y, coverBar a h1 h2, coverBar b h3 h4⟩
  by_cases hc : (1 / 2 : ℝ) ≤ dot a b
  · have oneStem (p q : Pose) (h : (1 / 2 : ℝ) ≤ dot p q) (hp : p.ax q.x q.y ≤ 0)
        (h1 : |p.ax q.x q.y| < 3) (h2 : |q.tr p.x p.y| < 3) :
        ∃ X Y, covers (pent t) p X Y ∧ covers (pent t) q X Y := by
      have hd' : 0 < dot p q := by linarith
      rw [← abs_of_pos hd'] at h
      obtain ⟨X, Y, h3, h4, h5, h6, h7⟩ := hit p q hd'.ne' (by linarith) (by linarith)
      refine ⟨X, Y, coverBar p h3 h4, ?_⟩
      unfold covers
      rw [h5]
      exact stem ht ht' (h6 ▸ div_nonneg (by linarith) hd'.le) ((abs_lt.mp h7).2)
    by_cases hp : a.ax b.x b.y ≤ 0
    · exact oneStem a b hc hp ap br
    by_cases hq : b.ax a.x a.y ≤ 0
    · have he : dot b a = dot a b := by unfold dot; ring
      obtain ⟨X, Y, h1, h2⟩ := oneStem b a (he ▸ hc) hq bp ar
      exact ⟨X, Y, h2, h1⟩
    have h1 := transform a b
    have h2 := transform b a
    have hdot : dot b a = dot a b := by unfold dot; ring
    have hturn : turn b a = -turn a b := by unfold turn; ring
    rw [hdot, hturn] at h2
    have bound {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : |r| < 3)
        (he : -q = dot a b * p - s * r) : |p| < 6 * |s| := by
      have hh := mul_le_mul_of_nonneg_right hc hp.le
      have hsr : 0 < |s| := by
        apply abs_pos.mpr
        intro hz
        rw [hz, zero_mul, sub_zero] at he
        linarith
      have hh' := mul_lt_mul_of_pos_left hr hsr
      rw [← abs_mul] at hh'
      rw [abs_of_pos hp]
      linarith [le_abs_self (s * r)]
    have ha := bound (lt_of_not_ge hp) (lt_of_not_ge hq) ar h1
    have hb := bound (lt_of_not_ge hq) (lt_of_not_ge hp) br h2
    rw [abs_neg] at hb
    exact bothBars (by intro hz; rw [hz, abs_zero, mul_zero] at ha; exact (abs_nonneg _).not_gt ha) ha hb
  · have h : dot a b ^ 2 + turn a b ^ 2 = 1 := by
      unfold dot turn
      linear_combination (b.u ^ 2 + b.v ^ 2) * a.unit + b.unit
    have hc' : dot a b ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith) (lt_of_not_ge hc)
    have hq : (1 / 2 : ℝ) < |turn a b| := by
      apply sq_lt_sq₀ (by norm_num) (abs_nonneg _ ) |>.mp
      rw [sq_abs]
      nlinarith
    exact bothBars (abs_pos.mp (by linarith)) (by linarith) (by linarith)

lemma center (a : Pose) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    covers (pent t) a a.x a.y := by
  simpa [covers, Pose.ax, Pose.tr] using bar ht ht' (by norm_num : |(0 : ℝ)| < 6)

lemma large (a : Pose) {n : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hf : ∀ X Y, covers (pent t) a X Y → 0 ≤ X ∧ X < n ∧ 0 ≤ Y ∧ Y < n) :
    2 ≤ n := by
  have h (k : ℝ) (hk : |k| < 6) : covers (pent t) a (a.x - k * a.v) (a.y + k * a.u) := by
    unfold covers
    have h1 : a.ax (a.x - k * a.v) (a.y + k * a.u) = 0 := by unfold Pose.ax; ring
    have h2 : a.tr (a.x - k * a.v) (a.y + k * a.u) = k := by
      unfold Pose.tr
      linear_combination k * a.unit
    rw [h1, h2]
    exact bar ht ht' hk
  have h1 := hf _ _ (h 5 (by norm_num))
  have h2 := hf _ _ (h (-5) (by norm_num))
  by_contra hn
  have hn' : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  have hu : a.u ^ 2 < (1 / 10 : ℝ) ^ 2 := sq_lt_sq' (by linarith [h1.2.2.1, h2.2.2.2])
    (by linarith [h2.2.2.1, h1.2.2.2])
  have hv : a.v ^ 2 < (1 / 10 : ℝ) ^ 2 := sq_lt_sq' (by linarith [h2.1, h1.2.1])
    (by linarith [h1.1, h2.2.1])
  nlinarith [a.unit]

lemma count {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (I : Type) [Fintype I] (f : I → Pose) (n : ℕ) (hf : fits (pent t) n f) :
    Fintype.card I ≤ 2 * n ^ 2 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hi => simp
  | inr hi =>
    let m := (n + 1) / 2
    have hn : 2 ≤ n := large (f hi.some) ht ht' (hf.1 hi.some)
    have hm : n ≤ 2 * m := by dsimp [m]; omega
    have bounds (i : I) := hf.1 i _ _ (center (f i) ht ht')
    let label (z : ℝ) (h0 : 0 ≤ z) (hl : z < n) : Fin m :=
      ⟨⌊z / 2⌋₊, (Nat.floor_lt (by positivity)).mpr (by
        have hh : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm
        linarith)⟩
    let F (i : I) : (Bool × Bool) × Fin m × Fin m :=
      ((decide (0 ≤ (f i).u), decide (0 ≤ (f i).v)),
        label (f i).x (bounds i).1 (bounds i).2.1,
        label (f i).y (bounds i).2.2.1 (bounds i).2.2.2)
    have near {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ⌊x / 2⌋₊ = ⌊y / 2⌋₊) :
        |y - x| < 2 := by
      have h1 := Nat.floor_le (show 0 ≤ x / 2 by positivity)
      have h2 := Nat.floor_le (show 0 ≤ y / 2 by positivity)
      have h3 := Nat.lt_floor_add_one (x / 2)
      have h4 := Nat.lt_floor_add_one (y / 2)
      rw [he] at h1 h3
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have mulSign {x y : ℝ} (h : decide (0 ≤ x) = decide (0 ≤ y)) : 0 ≤ x * y := by
      by_cases hx : 0 ≤ x
      · exact mul_nonneg hx (by simpa [hx, eq_comm] using h)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by
          have hy : ¬ 0 ≤ y := by simpa [hx, eq_comm] using h
          linarith)
    have inj : Function.Injective F := by
      intro i j h
      by_contra hij
      have hx := near (bounds i).1 (bounds j).1 (by simpa [F, label] using congrArg (fun p => p.2.1.val) h)
      have hy := near (bounds i).2.2.1 (bounds j).2.2.1 (by simpa [F, label] using congrArg (fun p => p.2.2.val) h)
      have hu := mulSign (congrArg (fun p => p.1.1) h)
      have hv := mulSign (congrArg (fun p => p.1.2) h)
      obtain ⟨X, Y, h1, h2⟩ := close (f i) (f j) ht ht' hx hy (add_nonneg hu hv)
      exact hf.2 i j hij X Y h1 h2
    have h := Fintype.card_le_of_injective F inj
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
    have he : 2 * m ≤ n ∨ 2 * m = n + 1 := by dsimp [m]; omega
    have hm' : 2 * m ≤ n + 1 := by omega
    have hmul : (2 * m) * (2 * m) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hm' hm'
    have hn' : 3 ≤ n ∨ n = 2 := by omega
    rcases hn' with hn' | rfl
    · nlinarith [Nat.mul_le_mul_right n (show 3 ≤ n by omega)]
    · norm_num [m] at h ⊢
      omega

lemma grid {P : ℝ → ℝ → Prop} {B : ℕ} (hB : 0 < B)
    (hP : ∀ x y, P x y → |x| < B ∧ |y| < B) (A : ℝ) :
    rate P A (A / (2 * (B : ℝ)) ^ 2) := by
  intro M
  let k := M + 1
  let n := 2 * B * k
  let c (i : Fin k) : ℝ := 2 * (B : ℝ) * (i.val : ℝ) + B
  let f (i : Fin k × Fin k) : Pose := ⟨c i.1, c i.2, 0, 1, by norm_num⟩
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hc {i : Fin k} {x : ℝ} (hx : |x - c i| < (B : ℝ)) : 0 ≤ x ∧ x < n := by
    have h0 : 0 ≤ (i.val : ℝ) := by positivity
    have h1 : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show i.val + 1 ≤ k from i.isLt)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (B : ℝ) by positivity)
    have h3 : 0 ≤ 2 * (B : ℝ) * (i.val : ℝ) := by positivity
    rcases abs_lt.mp hx with ⟨hl, hr⟩
    dsimp [c] at hl hr
    constructor
    · linarith
    · push_cast [n]
      linarith
  have distinct {i j : Fin k} {x : ℝ} (hi : |x - c i| < (B : ℝ))
      (hj : |x - c j| < (B : ℝ)) : i = j := by
    have aux (p q : Fin k) (hp : |x - c p| < (B : ℝ)) (hq : |x - c q| < (B : ℝ)) :
        ¬ p.val < q.val := by
      intro h
      have he : (p.val : ℝ) + 1 ≤ (q.val : ℝ) := by exact_mod_cast (show p.val + 1 ≤ q.val from h)
      have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (B : ℝ) by positivity)
      have hp' := (abs_lt.mp hp).2
      have hq' := (abs_lt.mp hq).1
      dsimp [c] at hp' hq'
      linarith
    exact Fin.ext (le_antisymm (le_of_not_gt (aux j i hj hi)) (le_of_not_gt (aux i j hi hj)))
  have offsets (i : Fin k × Fin k) (X Y : ℝ) (h : covers P (f i) X Y) :
      |X - c i.1| < (B : ℝ) ∧ |Y - c i.2| < (B : ℝ) := by
    have ⟨h1, h2⟩ := hP _ _ h
    exact ⟨by simpa [f, Pose.tr, abs_sub_comm X (c i.1)] using h1,
      by simpa [f, Pose.ax] using h2⟩
  refine ⟨n, ?_, Fin k × Fin k, inferInstance, f, ⟨?_, ?_⟩, ?_⟩
  · have h : k ≤ n := by
      dsimp [n]
      simpa using Nat.mul_le_mul_right k (show 1 ≤ 2 * B by omega)
    have h' : M < k := Nat.lt_succ_self M
    omega
  · intro i X Y h
    have ⟨hx, hy⟩ := offsets i X Y h
    exact ⟨(hc hx).1, (hc hx).2, (hc hy).1, (hc hy).2⟩
  · intro i j hij X Y hi hj
    have ⟨h1, h2⟩ := offsets i X Y hi
    have ⟨h3, h4⟩ := offsets j X Y hj
    exact hij (Prod.ext (distinct h1 h3) (distinct h2 h4))
  · simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast [n]
    have hh : (2 * (B : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring_nf
    rfl

lemma bounded {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x y : ℝ) (h : pent t x y) :
    |x| < (8 : ℝ) ∧ |y| < (8 : ℝ) := by
  have h1 := h.1
  have hx : 0 ≤ |x| := abs_nonneg x
  have h2 := mul_nonneg (show 0 ≤ 8 - 2 * t by linarith) hx
  have h3 := mul_nonneg (show 0 ≤ 8 - 2 * t by linarith) h1.le
  have h4 : t * |x| < 8 * t ∧ t * (y + t / 4) < 8 * t := by
    rcases h.2 with H | H <;>
      constructor <;> nlinarith [mul_nonneg ht.le hx, mul_nonneg ht.le h1.le]
  have hx' := (mul_lt_mul_iff_right₀ ht).mp (by linarith [h4.1] : t * |x| < t * 8)
  have hy' := (mul_lt_mul_iff_right₀ ht).mp (by linarith [h4.2] : t * (y + t / 4) < t * 8)
  exact ⟨hx', abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma upper {t d : ℝ} (ht : 0 < t) (ht' : t < 1) (h : rate (pent t) (16 * t) d) :
    d ≤ 32 * t := by
  obtain ⟨n, hn, I, hi, f, hf, hd⟩ := h 0
  have hc : (Fintype.card I : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast count ht ht' I f n hf
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ 16 * t by positivity)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn'' : 0 < (n : ℝ) ^ 2 := by positivity
  exact (mul_le_mul_iff_left₀ hn'').mp (by linarith [hd, hh])

end OMA.P_mo_417600

open OMA.P_mo_417600

theorem OMA.solution : type_of% @OMA.S_mo_417600.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht ht'
    refine ⟨count ht ht', ?_, fun d => upper ht ht'⟩
    have h := grid (B := 16) (by decide) (fun x y hp => by
      have ⟨hx, hy⟩ := bounded ht ht' x y hp
      norm_num
      exact ⟨by linarith, by linarith⟩) (16 * t)
    have he : 16 * t / (2 * (16 : ℝ)) ^ 2 = t / 64 := by ring
    simpa only [Nat.cast_ofNat, he] using h
  · intro ε he
    let t := min (1 / 2) (ε / 64)
    have ht : 0 < t := lt_min (by norm_num) (by positivity)
    have ht' : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨t, ht, ht', fun d h => lt_of_le_of_lt (upper ht ht' h) ?_⟩
    have h' : t ≤ ε / 64 := min_le_right _ _
    linarith
  · intro P A hA h
    obtain ⟨B, hB⟩ := h
    have hB' (x y : ℝ) (h : P x y) : |x| < ((B + 1 : ℕ) : ℝ) ∧ |y| < ((B + 1 : ℕ) : ℝ) := by
      have ⟨h1, h2⟩ := hB x y h
      push_cast
      exact ⟨by linarith, by linarith⟩
    exact ⟨_, by positivity, grid (Nat.succ_pos B) hB' A⟩
