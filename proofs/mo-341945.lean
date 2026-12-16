import OMAStatements.S_mo_341945
import Mathlib.Tactic

open OMA.S_mo_341945

namespace OMA.P_mo_341945

def num (x : LiftedRay) : Int := match x.coord with | .horiz => -1 | .slope a _ => a
def den (x : LiftedRay) : Int := match x.coord with | .horiz => 0 | .slope _ b => (b : Int) + 1

lemma valid (x : LiftedRay) : 0 < den x ∨ (den x = 0 ∧ num x = -1) := by
  rcases x with ⟨s, _ | ⟨a, b⟩⟩ <;> simp [num, den] <;> omega

lemma den_nonneg (x : LiftedRay) : 0 ≤ den x := by
  rcases valid x with h | h <;> omega

lemma rayEq_iff (x y : LiftedRay) : rayEq x y ↔ x.sheet = y.sheet ∧ num x * den y = num y * den x := by
  rcases x with ⟨s, _ | ⟨a, b⟩⟩ <;> rcases y with ⟨t, _ | ⟨c, d⟩⟩ <;> simp [rayEq, num, den] <;> omega

lemma rayLt_iff (x y : LiftedRay) : rayLt x y ↔
    x.sheet < y.sheet ∨ (x.sheet = y.sheet ∧ num x * den y < num y * den x) := by
  rcases x with ⟨s, _ | ⟨a, b⟩⟩ <;> rcases y with ⟨t, _ | ⟨c, d⟩⟩ <;> simp [rayLt, num, den] <;> omega

lemma rayLe_iff (x y : LiftedRay) : rayLe x y ↔
    x.sheet < y.sheet ∨ (x.sheet = y.sheet ∧ num x * den y ≤ num y * den x) := by
  unfold rayLe; rw [rayLt_iff, rayEq_iff]; omega

lemma tg_spec (q : Int) (x : LiftedRay) : (twistGammaPow q x).sheet = x.sheet ∧
    num (twistGammaPow q x) = num x + q * den x ∧ den (twistGammaPow q x) = den x := by
  rcases x with ⟨s, _ | ⟨a, b⟩⟩ <;> simp [twistGammaPow, num, den]

lemma tC_spec (x : LiftedRay) :
    (0 < den x - num x ∧ (twistC x).sheet = x.sheet ∧ num (twistC x) = num x ∧
      den (twistC x) = den x - num x) ∨
    (den x - num x = 0 ∧ (twistC x).sheet = x.sheet + 1 ∧ num (twistC x) = -1 ∧
      den (twistC x) = 0) ∨
    (den x - num x < 0 ∧ (twistC x).sheet = x.sheet + 1 ∧ num (twistC x) = -num x ∧
      den (twistC x) = num x - den x) := by
  rcases x with ⟨s, _ | ⟨a, b⟩⟩
  · left; simp [twistC, num, den]
  · simp only [twistC, num, den]
    split_ifs with h1 h2
    · left; simp; omega
    · right; left; simp; omega
    · right; right; simp; omega

lemma stab_spec (q : Int) (x : LiftedRay) :
    (0 < den x - (num x + q * den x) ∧ (stab q x).sheet = x.sheet ∧
      num (stab q x) = num x + q * den x ∧ den (stab q x) = den x - (num x + q * den x)) ∨
    (den x - (num x + q * den x) = 0 ∧ (stab q x).sheet = x.sheet + 1 ∧ num (stab q x) = -1 ∧
      den (stab q x) = 0) ∨
    (den x - (num x + q * den x) < 0 ∧ (stab q x).sheet = x.sheet + 1 ∧
      num (stab q x) = -(num x + q * den x) ∧ den (stab q x) = (num x + q * den x) - den x) := by
  obtain ⟨h1, h2, h3⟩ := tg_spec q x
  have e : stab q x = twistC (twistGammaPow q x) := rfl
  rw [e]
  rcases tC_spec (twistGammaPow q x) with h | h | h <;> rw [h2, h3, h1] at h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma iter_succ (f : LiftedRay → LiftedRay) (m : Nat) (x : LiftedRay) :
    iterRay f (m + 1) x = f (iterRay f m x) := rfl

lemma pot_iter (f : LiftedRay → LiftedRay) (Φ : LiftedRay → Int) (c : Int)
    (h : ∀ y, Φ (f y) = Φ y + c) : ∀ (m : Nat) x, Φ (iterRay f m x) = Φ x + (m : Int) * c := by
  intro m x
  induction m with
  | zero => simp [iterRay]
  | succ m ih => rw [iter_succ, h, ih]; push_cast; ring

def ψ1 (y : LiftedRay) : Int := if num y < -den y then 0 else if num y < 0 then 1 else 2
def ψ2 (y : LiftedRay) : Int := if num y < -den y then 0 else 1
def ψ3 (y : LiftedRay) : Int := if num y < -2 * den y then 0 else if num y < -den y then 1 else 2

lemma ψ1_step (y : LiftedRay) : 3 * (stab 1 y).sheet + ψ1 (stab 1 y) = 3 * y.sheet + ψ1 y + 1 := by
  have v := valid y
  unfold ψ1
  rcases stab_spec 1 y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> rw [s, n, d] <;>
    split_ifs <;> omega

lemma ψ2_step (y : LiftedRay) : 2 * (stab 2 y).sheet + ψ2 (stab 2 y) = 2 * y.sheet + ψ2 y + 1 := by
  have v := valid y
  unfold ψ2
  rcases stab_spec 2 y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> rw [s, n, d] <;>
    split_ifs <;> omega

lemma ψ3_step (y : LiftedRay) : 3 * (stab 3 y).sheet + ψ3 (stab 3 y) = 3 * y.sheet + ψ3 y + 2 := by
  have v := valid y
  unfold ψ3
  rcases stab_spec 3 y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> rw [s, n, d] <;>
    split_ifs <;> omega

lemma fdtc1 : HasFDTC (stab 1) 1 6 := by
  refine ⟨by norm_num, fun x m _ => ?_⟩
  have h := pot_iter (stab 1) (fun y => 3 * y.sheet + ψ1 y) 1 ψ1_step m x
  have b1 : 0 ≤ ψ1 x ∧ ψ1 x ≤ 2 := by unfold ψ1; split_ifs <;> omega
  have b2 : 0 ≤ ψ1 (iterRay (stab 1) m x) ∧ ψ1 (iterRay (stab 1) m x) ≤ 2 := by
    unfold ψ1; split_ifs <;> omega
  push_cast; omega

lemma fdtc2 : HasFDTC (stab 2) 1 4 := by
  refine ⟨by norm_num, fun x m _ => ?_⟩
  have h := pot_iter (stab 2) (fun y => 2 * y.sheet + ψ2 y) 1 ψ2_step m x
  have b1 : 0 ≤ ψ2 x ∧ ψ2 x ≤ 1 := by unfold ψ2; split_ifs <;> omega
  have b2 : 0 ≤ ψ2 (iterRay (stab 2) m x) ∧ ψ2 (iterRay (stab 2) m x) ≤ 1 := by
    unfold ψ2; split_ifs <;> omega
  push_cast; omega

lemma fdtc3 : HasFDTC (stab 3) 1 3 := by
  refine ⟨by norm_num, fun x m _ => ?_⟩
  have h := pot_iter (stab 3) (fun y => 3 * y.sheet + ψ3 y) 2 ψ3_step m x
  have b1 : 0 ≤ ψ3 x ∧ ψ3 x ≤ 2 := by unfold ψ3; split_ifs <;> omega
  have b2 : 0 ≤ ψ3 (iterRay (stab 3) m x) ∧ ψ3 (iterRay (stab 3) m x) ≤ 2 := by
    unfold ψ3; split_ifs <;> omega
  push_cast; omega

lemma fdtc_nonpos (q : Int) (hq : q ≤ 0) : HasFDTC (stab q) 0 1 := by
  have A : ∀ y, (stab q y).sheet = y.sheet ∨ ((stab q y).sheet = y.sheet + 1 ∧ num (stab q y) ≤ 0) := by
    intro y
    have v := valid y
    have ht : q * den y ≤ 0 := by nlinarith [den_nonneg y]
    rcases stab_spec q y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> omega
  have B : ∀ y, num y ≤ 0 → (stab q y).sheet = y.sheet ∧ num (stab q y) ≤ 0 := by
    intro y hy
    have v := valid y
    have ht : q * den y ≤ 0 := by nlinarith [den_nonneg y]
    rcases stab_spec q y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> omega
  have I : ∀ (m : Nat) x, (iterRay (stab q) m x).sheet = x.sheet ∨
      ((iterRay (stab q) m x).sheet = x.sheet + 1 ∧ num (iterRay (stab q) m x) ≤ 0) := by
    intro m x
    induction m with
    | zero => left; rfl
    | succ m ih =>
      rw [iter_succ]
      rcases ih with h | ⟨h1, h2⟩
      · rcases A (iterRay (stab q) m x) with h' | ⟨h', h''⟩
        · left; omega
        · right; exact ⟨by omega, h''⟩
      · obtain ⟨h', h''⟩ := B _ h2
        right; exact ⟨by omega, h''⟩
  refine ⟨by norm_num, fun x m _ => ?_⟩
  rcases I m x with h | ⟨h, _⟩ <;> omega

lemma fdtc_ge4 (q : Int) (hq : 4 ≤ q) : HasFDTC (stab q) 1 2 := by
  have A : ∀ y, (stab q y).sheet = y.sheet + 1 ∨
      ((stab q y).sheet = y.sheet ∧ -2 * den (stab q y) ≤ num (stab q y)) := by
    intro y
    have v := valid y
    have ht : 4 * den y ≤ q * den y := by nlinarith [den_nonneg y]
    rcases stab_spec q y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> omega
  have B : ∀ y, -2 * den y ≤ num y →
      (stab q y).sheet = y.sheet + 1 ∧ -2 * den (stab q y) ≤ num (stab q y) := by
    intro y hy
    have v := valid y
    have ht : 4 * den y ≤ q * den y := by nlinarith [den_nonneg y]
    rcases stab_spec q y with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;> omega
  have I : ∀ (m : Nat) x, (iterRay (stab q) m x).sheet = x.sheet + m ∨
      ((iterRay (stab q) m x).sheet = x.sheet + m - 1 ∧
        -2 * den (iterRay (stab q) m x) ≤ num (iterRay (stab q) m x)) := by
    intro m x
    induction m with
    | zero => left; simp [iterRay]
    | succ m ih =>
      rw [iter_succ]
      push_cast
      rcases ih with h | ⟨h1, h2⟩
      · rcases A (iterRay (stab q) m x) with h' | ⟨h', h''⟩
        · left; omega
        · right; exact ⟨by omega, h''⟩
      · obtain ⟨h', h''⟩ := B _ h2
        right; exact ⟨by omega, h''⟩
  refine ⟨by norm_num, fun x m _ => ?_⟩
  rcases I m x with h | ⟨h, _⟩ <;> omega

lemma fdtc_unique (f : LiftedRay → LiftedRay) (p₁ p₂ : Int) (d₁ d₂ : Nat)
    (h₁ : HasFDTC f p₁ d₁) (h₂ : HasFDTC f p₂ d₂) : p₁ * (d₂ : Int) = p₂ * (d₁ : Int) := by
  obtain ⟨hd₁, H₁⟩ := h₁
  obtain ⟨hd₂, H₂⟩ := h₂
  let x : LiftedRay := ⟨0, .horiz⟩
  let m : Nat := 4 * d₁ * d₂ + 1
  obtain ⟨a1, a2⟩ := H₁ x m (by omega)
  obtain ⟨b1, b2⟩ := H₂ x m (by omega)
  generalize (iterRay f m x).sheet - x.sheet = S at a1 a2 b1 b2
  have hm : (m : Int) = 4 * (d₁ : Int) * d₂ + 1 := by simp [m]
  rw [hm] at a1 a2 b1 b2
  have e1 : (0 : Int) < d₁ := by exact_mod_cast hd₁
  have e2 : (0 : Int) < d₂ := by exact_mod_cast hd₂
  have k1 := mul_le_mul_of_nonneg_left a2 e2.le
  have k2 := mul_le_mul_of_nonneg_left a1 e2.le
  have k3 := mul_le_mul_of_nonneg_left b2 e1.le
  have k4 := mul_le_mul_of_nonneg_left b1 e1.le
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : 1 ≤ p₂ * (d₁:Int) - p₁ * (d₂:Int) := by omega
    nlinarith [mul_pos e1 e2]
  · have : 1 ≤ p₁ * (d₂:Int) - p₂ * (d₁:Int) := by omega
    nlinarith [mul_pos e1 e2]

lemma deck (q d : Int) (x : LiftedRay) : stab q (shift1 d x) = shift1 d (stab q x) := by
  rcases x with ⟨s, _ | ⟨a, b⟩⟩
  · rfl
  · simp only [stab, twistGammaPow, twistC, shift1]
    split_ifs <;> simp <;> omega

lemma tg_mono (q : Int) (x y : LiftedRay) (h : rayLt x y) :
    rayLt (twistGammaPow q x) (twistGammaPow q y) := by
  rw [rayLt_iff] at h ⊢
  obtain ⟨a1, a2, a3⟩ := tg_spec q x
  obtain ⟨b1, b2, b3⟩ := tg_spec q y
  rw [a1, a2, a3, b1, b2, b3]
  rcases h with h | ⟨h, h'⟩
  · left; exact h
  · right; exact ⟨h, by nlinarith⟩

lemma tC_mono (x y : LiftedRay) (h : rayLt x y) : rayLt (twistC x) (twistC y) := by
  rw [rayLt_iff] at h ⊢
  rcases valid x with vx | ⟨vx1, vx2⟩ <;> rcases valid y with vy | ⟨vy1, vy2⟩ <;>
  rcases tC_spec x with ⟨c1, s1, n1, d1⟩ | ⟨c1, s1, n1, d1⟩ | ⟨c1, s1, n1, d1⟩ <;>
  rcases tC_spec y with ⟨c2, s2, n2, d2⟩ | ⟨c2, s2, n2, d2⟩ | ⟨c2, s2, n2, d2⟩ <;>
  rw [s1, s2, n1, n2, d1, d2] <;>
  rcases h with h | ⟨h, h'⟩ <;>
  rcases lt_trichotomy (x.sheet + 1) y.sheet with e | e | e <;>
  first
  | (left; omega)
  | (right; exact ⟨by omega, by nlinarith⟩)
  | (exfalso; omega)
  | (exfalso; nlinarith)

lemma stab_mono (q : Int) (x y : LiftedRay) (h : rayLt x y) : rayLt (stab q x) (stab q y) :=
  tC_mono _ _ (tg_mono q x y h)

lemma braid (x : LiftedRay) : rayEq (twistGammaPow 1 (twistC (twistGammaPow 1 x)))
    (twistC (twistGammaPow 1 (twistC x))) := by
  have v := valid x
  obtain ⟨g1s, g1n, g1d⟩ := tg_spec 1 x
  obtain ⟨g3s, g3n, g3d⟩ := tg_spec 1 (twistC (twistGammaPow 1 x))
  obtain ⟨f2s, f2n, f2d⟩ := tg_spec 1 (twistC x)
  rw [rayEq_iff]
  rcases tC_spec (twistGammaPow 1 x) with ⟨c2, c2s, c2n, c2d⟩ | ⟨c2, c2s, c2n, c2d⟩ | ⟨c2, c2s, c2n, c2d⟩ <;>
  rcases tC_spec x with ⟨e1, e1s, e1n, e1d⟩ | ⟨e1, e1s, e1n, e1d⟩ | ⟨e1, e1s, e1n, e1d⟩ <;>
  rcases tC_spec (twistGammaPow 1 (twistC x)) with ⟨e3, e3s, e3n, e3d⟩ | ⟨e3, e3s, e3n, e3d⟩ | ⟨e3, e3s, e3n, e3d⟩ <;>
  first
  | (exfalso; omega)
  | (refine ⟨by omega, ?_⟩
     simp only [g3n, g3d, c2n, c2d, g1n, g1d, e3n, e3d, f2n, f2d, e1n, e1d] <;> linarith)

lemma six (x : LiftedRay) : rayEq (iterRay (stab 1) 6 x) (shiftFull x) := by
  show rayEq (stab 1 (stab 1 (stab 1 (stab 1 (stab 1 (stab 1 x)))))) (shiftFull x)
  have v := valid x
  have hs : (shiftFull x).sheet = x.sheet + 2 := rfl
  have hn : num (shiftFull x) = num x := rfl
  have hd : den (shiftFull x) = den x := rfl
  rw [rayEq_iff, hs, hn, hd]
  rcases stab_spec 1 x with ⟨c1, s1, n1, d1⟩ | ⟨c1, s1, n1, d1⟩ | ⟨c1, s1, n1, d1⟩ <;>
  rcases stab_spec 1 (stab 1 x) with ⟨c2, s2, n2, d2⟩ | ⟨c2, s2, n2, d2⟩ | ⟨c2, s2, n2, d2⟩ <;>
  (try (exfalso; omega)) <;>
  rcases stab_spec 1 (stab 1 (stab 1 x)) with ⟨c3, s3, n3, d3⟩ | ⟨c3, s3, n3, d3⟩ | ⟨c3, s3, n3, d3⟩ <;>
  (try (exfalso; omega)) <;>
  rcases stab_spec 1 (stab 1 (stab 1 (stab 1 x))) with ⟨c4, s4, n4, d4⟩ | ⟨c4, s4, n4, d4⟩ | ⟨c4, s4, n4, d4⟩ <;>
  (try (exfalso; omega)) <;>
  rcases stab_spec 1 (stab 1 (stab 1 (stab 1 (stab 1 x)))) with ⟨c5, s5, n5, d5⟩ | ⟨c5, s5, n5, d5⟩ | ⟨c5, s5, n5, d5⟩ <;>
  (try (exfalso; omega)) <;>
  rcases stab_spec 1 (stab 1 (stab 1 (stab 1 (stab 1 (stab 1 x))))) with ⟨c6, s6, n6, d6⟩ | ⟨c6, s6, n6, d6⟩ | ⟨c6, s6, n6, d6⟩ <;>
  (try (exfalso; omega)) <;>
  refine ⟨by omega, ?_⟩ <;>
  simp only [n6, d6, n5, d5, n4, d4, n3, d3, n2, d2, n1, d1] <;> linarith

def x0 : LiftedRay := ⟨0, .slope 0 0⟩

lemma rv_iff (q : Int) : IsRightVeering (stab q) ↔ 0 ≤ q := by
  constructor
  · intro h
    by_contra hq
    have := h x0
    rw [rayLe_iff] at this
    have n0 : num x0 = 0 := rfl
    have d0 : den x0 = 1 := rfl
    rcases stab_spec q x0 with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;>
      simp only [n0, d0, s, n, d] at this c <;> omega
  · intro hq x
    rw [rayLe_iff]
    have ht : 0 ≤ q * den x := mul_nonneg hq (den_nonneg x)
    rcases stab_spec q x with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩
    · right
      rw [s, n, d]
      refine ⟨rfl, ?_⟩
      rcases valid x with v | ⟨v1, v2⟩
      · rcases le_or_gt 0 (num x + den x) with w | w
        · nlinarith [mul_nonneg ht w, sq_nonneg (num x)]
        · nlinarith [mul_pos c (neg_pos.mpr w), sq_nonneg (den x)]
      · have : q * den x = 0 := by rw [v1]; ring
        rw [v1, v2] at *; nlinarith
    · left; omega
    · left; omega

lemma srv_iff (q : Int) : IsStrictlyRightVeering (stab q) ↔ 0 < q := by
  constructor
  · intro h
    by_contra hq
    have := h x0
    rw [rayLt_iff] at this
    have n0 : num x0 = 0 := rfl
    have d0 : den x0 = 1 := rfl
    rcases stab_spec q x0 with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ <;>
      simp only [n0, d0, s, n, d] at this c <;> omega
  · intro hq x
    rw [rayLt_iff]
    rcases stab_spec q x with ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩ | ⟨c, s, n, d⟩
    · right
      rw [s, n, d]
      refine ⟨rfl, ?_⟩
      rcases valid x with v | ⟨v1, v2⟩
      · have ht : den x ≤ q * den x := by nlinarith
        rcases le_or_gt 0 (num x + den x) with w | w
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht) w, sq_nonneg (2 * num x + den x), mul_pos v v]
        · nlinarith [mul_pos c (neg_pos.mpr w), mul_pos v v]
      · have : q * den x = 0 := by rw [v1]; ring
        rw [v1, v2] at *; nlinarith
    · left; omega
    · left; omega

end OMA.P_mo_341945

open OMA.P_mo_341945

theorem OMA.solution : type_of% @OMA.S_mo_341945.main := by
  refine ⟨⟨braid, six, deck, stab_mono⟩, fdtc_unique, ⟨fdtc_nonpos, fdtc1, fdtc2, fdtc3, fdtc_ge4, ?_⟩,
    ⟨rv_iff, srv_iff⟩, ⟨fdtc_nonpos (-5) (by norm_num), by rw [rv_iff]; norm_num⟩⟩
  intro q
  rcases (show q ≤ 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ 4 ≤ q by omega) with h | h | h | h | h
  · exact ⟨0, 1, fdtc_nonpos q h, le_refl _, by norm_num⟩
  · subst h; exact ⟨1, 6, fdtc1, by norm_num, by norm_num⟩
  · subst h; exact ⟨1, 4, fdtc2, by norm_num, by norm_num⟩
  · subst h; exact ⟨1, 3, fdtc3, by norm_num, by norm_num⟩
  · exact ⟨1, 2, fdtc_ge4 q h, by norm_num, by norm_num⟩
